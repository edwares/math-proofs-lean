"""Offline consistency checks on the private C1584 evidence. Does not run Lean."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,sys,os

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'benchmark'))
os.chdir(ROOT/'formal')
from clean import P,ST,FIXED,path,digest,IMPORT,FORBID
from verify_result import CHECKSUM,CHECKER,ROOT as ENTRY,CERTS,RESULT
from replay_group import Replay,Reuse

BASE=ROOT/'records/clean'
RUN=ROOT/'records/replay'
FINAL=RUN/'final'
SEAL='85614e57439ff30f8ae09239ded007faa46b18788bab2efc893aa1bfb2d3cdc6'

def require(value,label):
    if not value:
        raise ValueError(str(label))

def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()

def read(p):
    return json.loads(p.read_text())

def check():
    require(digest(FINAL/'completed.json')==SEAL,'completion digest')
    done=read(FINAL/'completed.json')
    for field,f in [('closure',BASE/'closure.json'),('replay',RUN/'summary.json'),
                    ('targets',FINAL/'targets.json'),('expected',ROOT/'benchmark/C1584Expected.lean'),
                    ('result',FINAL/'result.stdout'),('audit',FINAL/'result.json'),('checker',CHECKER)]:
        require(digest(f)==done[field],field)
    result=read(FINAL/'result.stdout')
    closure=read(BASE/'closure.json')
    require(closure['checker']==CHECKSUM==digest(CHECKER),'pinned checker')
    require(closure['statement']==digest(path(ST)),'statement')
    require(closure['preflight']==digest(BASE/'Audit.lean'),'preflight program')
    require(closure['spec']==digest(BASE/'check.json') and read(BASE/'check.json')==CERTS,'bound arguments')
    require(path(ENTRY).read_text()==RESULT,'result source')
    for name,h in FIXED.items():
        require(digest(path(ST) if name==ST else name)==h,name)
    for directory,stem in [(BASE,'preflight'),(FINAL,'result')]:
        t=read(directory/(stem+'.json'))
        require(t['exit']==0 and (directory/(stem+'.stderr')).read_bytes()==b'',stem)
        for ext in ['stdout','stderr']:
            require(digest(directory/(stem+'.'+ext))==t[ext],stem+' '+ext)
    target=read(FINAL/'targets.json')
    for k,f in [('audit',FINAL/'ResultAudit.lean'),('source',ROOT/'benchmark/C1584Expected.lean'),
                ('suffix',ROOT/'benchmark/ResultAudit.lean.in'),('spec',BASE/'check.json'),('checker',CHECKER)]:
        require(digest(f)==target[k],k)
    require((FINAL/'ResultAudit.lean').read_text()==CHECKER.read_text().split('def replayProofs ',1)[0]
            .rsplit('/--',1)[0]+'\n'+(ROOT/'benchmark/ResultAudit.lean.in').read_text(),'checker prefix')
    env=digest(BASE/'inputs.json')
    required=closure['build_records']
    graph={}
    for row in (RUN/'build-records.jsonl').read_text().splitlines():
        m,raw,log=json.loads(row)
        require(m not in graph and sha(raw)==required[m],m)
        r=json.loads(raw)
        i=r['inp']
        require(r['exit']==0 and sha(log)==r['log_sha'] and i['inputs']==env,m)
        require(i['source']==digest(path(m)) and i['bytes']==path(m).stat().st_size and i['module']==m,m)
        require(not FORBID.search(path(m).read_text()),m)
        imports={d:required[d] for d in IMPORT.findall(path(m).read_text()) if d.startswith('LeapsInBounds.')}
        require(i['imports']==imports and str(path(m).with_suffix('.olean')) in r['outputs'],m)
        graph[m]=set(imports)
    @lru_cache(None)
    def ancestors(m):
        return {m}.union(*(ancestors(d) for d in graph[m]))
    require(ancestors(ENTRY)==set(graph)==set(required),'import closure')
    proof=set(graph)-{ST}
    require(proof==set(read(BASE/'preflight.stdout')) and len(proof)==closure['proof_modules']==566,'modules')
    require(sum(path(m).stat().st_size for m in proof)==closure['proof_bytes']==735089,'size')
    totals=read(RUN/'summary.json')
    receipts=(RUN/'receipts.jsonl').read_text().splitlines()
    require(len(receipts)==len(totals['receipts'])==totals['groups']==130,'group count')
    seen={}
    reported=[]
    auxiliary=[]
    for item,line in zip(totals['receipts'],receipts):
        files=json.loads(line)
        key=item['key']
        receipt=files[key+'.json']
        require(sha(receipt)==item['receipt'],key)
        ref=json.loads(receipt)
        top=ref['run']+'/'
        raw=files[top+'timing.json']
        require(sha(raw)==ref['timing'],key)
        t=json.loads(raw)
        spec=t['spec']
        require(sha(json.dumps(spec,sort_keys=True))==key,key)
        require(spec['closure']==done['closure'] and spec['inputs']==env,key)
        for ext in ['stdout','stderr']:
            require(sha(files[top+ext])==t[ext],key)
        require(t['exit']==0 and files[top+'stderr']=='',key)
        require(all(t[k]==item[k] for k in ['start','end','user_s','sys_s','wall_s','max_rss_kib']),key)
        client=Replay if spec['group']==digest(Replay.group) else Reuse
        require(spec['group']==digest(client.group) and t['command']==client.command(client,spec),key)
        report=json.loads(files[top+'stdout'])
        names=set(spec['targets'])
        base=set().union(*(ancestors(m) for m in names))-names-{ST}
        require(sorted(base)==spec['base']==sorted(report['base']),key)
        require(all(d in seen and seen[d]<=t['start'] for d in base),key)
        require(not names.intersection(seen) and sorted(names)==sorted(m for m,_ in report['modules']),key)
        require(item['constants']==sum(n for _,n in report['modules']) and
                item['modules']==len(names) and item['auxiliary']==report['auxiliary'],key)
        seen.update({m:t['end'] for m in names})
        reported.extend(report['modules'])
        auxiliary.extend(report['auxiliary'])
    require(set(seen)==proof and sorted(reported)==sorted(result['modules']),'coverage')
    require(sorted(auxiliary)==sorted(result['auxiliary']),'auxiliaries')
    require(len(auxiliary)==done['auxiliary']==totals['auxiliary']==30,'auxiliary count')
    require(result['distinct']==done['distinct']==4035 and len(result['duplicates'])==done['repeated']==234,
            'inventory')
    require(sum(n for _,n in reported)==totals['constants']==done['distinct']+done['repeated'],'entry count')
    endpoints=['C1584.Geo.'+x for x in ['lower30','upper30','exact30','minimum30','fitsThree_complete']]
    require(result['types']==endpoints[:4] and result['axiomWalk']==endpoints,'roots')
    print('Evidence consistent: 566 proof sources, 735089 bytes, 567 build records, 130 replay groups.')
    print('All four type comparisons and five axiom roots match the recorded final audit.')
    print('This command checks recorded evidence only. Use reproduce.sh for a fresh Lean run.')

if __name__=='__main__':
    check()
