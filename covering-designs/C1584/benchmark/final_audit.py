"""Post-replay statement, axiom, declaration coverage and input checks."""
import json,os,tempfile,argparse,time
from pathlib import Path
from replay_group import Replay,Reuse,read,digest,write,ROOT,P
from replay_all import partition,summary
from verify_result import CHECKER,CHECKSUM,RESULT,CERTS,invoke
from clean import ST,path

EXPECTED=Path('../benchmark/C1584Expected.lean')
SUFFIX=Path('../benchmark/ResultAudit.lean.in')
ROOTS=['C1584.Geo.'+n for n in ['lower30','upper30','exact30','minimum30','fitsThree_complete']]

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def inputs(out,audit):
    a=Replay(out,audit)
    b=Reuse(out,audit)
    require(a.b.done==b.b.done,'inconsistent clean outputs')
    closure=read(a.manifest)
    require(digest(CHECKER)==CHECKSUM==closure['checker'],'different upstream checker')
    require(digest(path(ST))==closure['statement'],'different statement')
    require(path(ROOT).read_text()==RESULT,'different Result source')
    spec=audit/'check.json'
    require(read(spec)==CERTS and digest(spec)==closure['spec'],'different certificate specification')
    require(digest(audit/'Audit.lean')==closure['preflight'],'different preflight')
    pre=read(audit/'preflight.json')
    require(pre['exit']==0 and (audit/'preflight.stderr').read_bytes()==b'' and
        all(pre[k]==digest(audit/('preflight.'+k)) for k in ['stdout','stderr']) and
        sorted(read(audit/'preflight.stdout'))==sorted(a.records),'preflight mismatch')
    require(closure['proof_modules']==len(a.records) and
        closure['proof_bytes']==sum(path(m).stat().st_size for m in a.records),'size mismatch')
    return a,b

def audit_types(client,folder):
    spec=client.audit/'check.json'
    script=folder/'ResultAudit.lean'
    script.write_text(CHECKER.read_text().split('def replayProofs ',1)[0].rsplit('/--',1)[0]
                      +'\n'+SUFFIX.read_text())
    env=client.b
    cmd=['lean','-j1','-s131072']
    import subprocess
    obj=folder/'C1584Expected.olean'
    build=cmd+['--root='+str(EXPECTED.parent),'-o',str(obj),str(EXPECTED)]
    print('start',' '.join(build),flush=True)
    comp=subprocess.run(build,env=env.env,capture_output=True)
    if comp.returncode or comp.stdout or comp.stderr:
        raise ValueError((comp.returncode,comp.stdout,comp.stderr))
    env.env['LEAN_PATH']=str(folder)+os.pathsep+env.env['LEAN_PATH']
    write(folder/'targets.json',dict(command=build,source=digest(EXPECTED),object=digest(obj),
        checker=digest(CHECKER),audit=digest(script),suffix=digest(SUFFIX),spec=digest(spec)))
    report=invoke(env,folder,'result',cmd+['--run',str(script),str(spec)])
    require(sorted(m for m,_ in report['modules'])==sorted(client.records),'unexpected imported modules')
    require(report['types']==ROOTS[:4] and report['axiomWalk']==ROOTS,'missing endpoint')
    print('Passed exact types and axiom walk',len(report['modules']),'modules',report['distinct'],
          'distinct names,',len(report['auxiliary']),'auxiliaries',flush=True)
    return report

def validate(plan,audit):
    total=summary(plan)
    require(total['pending']==0 and total==read(audit/'replay.json'),'incomplete or changed receipts')
    seen={}
    modules=[]
    aux=[]
    for c,g in plan:
        info,report=c.lookup(g)
        require(all(seen[m]<=info['start'] for m in g['base']),'earlier group was not complete')
        for m in g['targets']:
            require(m not in seen,'duplicate module')
            seen[m]=info['end']
        modules.extend(report['modules'])
        aux.extend(report['auxiliary'])
    require(sorted(seen)==sorted(plan[0][0].records),'missing module')
    return dict(modules=sorted(modules),auxiliary=sorted(aux),replay=digest(audit/'replay.json'))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('audit',type=Path)
    p.add_argument('--test-types',action='store_true',help='test the comparison in isolation, no replay conclusion')
    a=p.parse_args()
    audit=a.audit.resolve()
    c,d=inputs(a.out,audit)
    if not a.test_types:
        before=validate(partition(c,d),audit)
    folder=Path(tempfile.mkdtemp(dir=audit,prefix='test-' if a.test_types else 'final-'))
    print('output',folder,flush=True)
    report=audit_types(c,folder)
    if a.test_types:
        print('Comparison test only')
        return
    require(sorted(report['modules'])==before['modules'] and sorted(report['auxiliary'])==before['auxiliary'],
            'replay and global inventory disagree')
    require(sum(n for _,n in report['modules'])==report['distinct']+len(report['duplicates']),
            'declaration count mismatch')
    after=validate(partition(*inputs(a.out,audit)),audit)
    require(before==after,'changed proof inputs or receipts')
    write(folder/'completed.json',dict(closure=digest(c.manifest),replay=after['replay'],
        checker=CHECKSUM,expected=digest(EXPECTED),result=digest(folder/'result.stdout'),
        targets=digest(folder/'targets.json'),audit=digest(folder/'result.json'),
        modules=len(report['modules']),distinct=report['distinct'],auxiliary=len(report['auxiliary']),
        repeated=len(report['duplicates']),time=time.time()))
    print('Complete grouped kernel replay, exact types, axiom and integrity checks passed',folder)

if __name__=='__main__':
    main()
