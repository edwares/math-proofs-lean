"""Record completed group checks without interrupting live Lean processes."""
import argparse,json
from replay_group import Replay,Reuse,Path,read,digest
from replay_all import partition,summary

def export(out,audit,dest):
    plan=partition(Replay(out,audit),Reuse(out,audit))
    report=summary(plan)
    rows={r['key']:r for r in report['receipts']}
    files=[]
    table=['group\tcount\tbase_count\twall_s\tuser_s\tsys_s\tmax_rss_kib\treceipt_sha256\ttargets']
    for i,(client,g) in enumerate(plan):
        key=client.key(g)
        if key not in rows:
            continue
        a=rows[key]
        rec=client.out/(key+'.json')
        run=client.out/read(rec)['run']
        if digest(rec)!=a['receipt']:
            raise ValueError('changed receipt')
        client.lookup(g)
        files.append(json.dumps({str(f.relative_to(client.out)):f.read_text()
            for f in [rec,run/'timing.json',run/'stdout',run/'stderr']},sort_keys=True,separators=(',',':')))
        table.append('\t'.join(map(str,[i,a['modules'],len(g['base']),a['wall_s'],a['user_s'],
            a['sys_s'],a['max_rss_kib'],a['receipt'],','.join(g['targets'])])))
    dest.mkdir(exist_ok=True,parents=True)
    (dest/'groups.tsv').write_text('\n'.join(table)+'\n')
    (dest/'receipts.jsonl').write_text('\n'.join(files)+'\n')
    (dest/'summary.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ['out','audit','dest']:
        p.add_argument(name,type=Path)
    a=p.parse_args()
    export(a.out,a.audit,a.dest)
