"""Check completed isolated records against their source and save a timing table.
Read only the snapshot present at startup. Do not schedule any Lean builds.
"""
import argparse
import json
from pathlib import Path
from clean import Clean, digest, path, IMPORT

def snapshot(top):
    if not (top/'inputs.json').exists():
        raise ValueError('not an isolated build')
    env=Clean(top)
    records={}
    for f in sorted((top/'records').glob('*.json')):
        if not f.stat().st_size:
            continue
        data=json.loads(f.read_text())
        m=f.stem
        src=path(m)
        if not src.exists():
            src=env.top/'staging'/src
        info=data['inp']
        if (info['module']!=m or info['source']!=digest(src) or info['bytes']!=src.stat().st_size
                or info['inputs']!=digest(env.meta) or data['exit'] or digest(data['log'])!=data['log_sha']):
            raise ValueError('source, environment or log changed for '+m)
        imps={n:digest(env.record(n)) for n in IMPORT.findall(src.read_text())
              if n.startswith('LeapsInBounds.')}
        if info['imports']!=imps or str(path(m).with_suffix('.olean')) not in data['outputs']:
            raise ValueError('dependency or object mismatch '+m)
        for f,h in data['outputs'].items():
            if digest(env.lib/f)!=h:
                raise ValueError('changed object '+f)
        records[m]=data
    return records

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    parser.add_argument('--table',type=Path)
    args=parser.parse_args()
    records=snapshot(args.directory)
    if not records:
        raise ValueError('empty build')
    fields=['wall_s','user_s','sys_s','max_rss_kib']
    lines=['\t'.join(['module',*fields,'bytes','source_sha256','object_sha256','record_sha256'])]
    for m,r in records.items():
        lines.append('\t'.join([m,*[str(r[k]) for k in fields],str(r['inp']['bytes']),r['inp']['source'],
                               r['outputs'][str(path(m).with_suffix('.olean'))],
                               digest(args.directory/'records'/(m+'.json'))]))
    if args.table:
        args.table.write_text('\n'.join(lines)+'\n')
    print(len(records),'clean records including the statement,',sum(r['inp']['bytes'] for r in records.values()),
          'source bytes including the statement')
    for k in fields:
        print(k,round((max if k=='max_rss_kib' else sum)(r[k] for r in records.values()),3))

if __name__=='__main__':
    main()
