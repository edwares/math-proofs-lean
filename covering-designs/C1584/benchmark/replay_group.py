"""Isolated kernel runs with receipts bound to a clean result closure.

Use replay_all.py to validate the complete partition and the base of every run.
A single receipt is conditional on the full list of dependencies in its base.
"""
from pathlib import Path
import hashlib,json,os,subprocess,tempfile,time
from clean import P, Clean, digest, path, IMPORT

GROUP=Path('../benchmark/KernelGroup.lean')
ROOT=P+'Geo.Result'

def read(p):
    return json.loads(p.read_text())

def write(p,x):
    with p.open('x') as f:
        f.write(json.dumps(x,sort_keys=True,indent=2)+'\n')

class Replay:
    group=GROUP
    def __init__(self,top,audit):
        self.b=Clean(top)
        self.audit=audit.resolve()
        self.manifest=self.audit/'closure.json'
        expected=read(self.manifest)['build_records']
        if not all(self.b.record(m).is_file() for m in expected):
            raise ValueError('incomplete clean build')
        self.b.build(ROOT)
        if self.b.done!=expected:
            raise ValueError('changed closure')
        self.records={m:read(self.b.record(m)) for m in expected if m.startswith(P)}
        self.deps={}
        for m in self.records:
            self.dependencies(m)
        self.pins=dict(group=digest(self.group),closure=digest(self.manifest),inputs=digest(self.b.meta))
        self.out=self.audit/'groups'
        self.out.mkdir(exist_ok=True)

    def dependencies(self,m):
        if m not in self.deps:
            self.deps[m]={m}.union(*(self.dependencies(i) for i in
                self.records[m]['inp']['imports'] if i.startswith(P)))
        return self.deps[m]

    def spec(self,targets):
        names=sorted(targets)
        if not names or len(set(names))!=len(names):
            raise ValueError('empty or duplicate targets')
        base=sorted(set().union(*(self.deps[m] for m in names))-set(names))
        if any(self.deps[i].intersection(names) for i in base):
            raise ValueError('group would import itself')
        return dict(targets=names,base=base,**self.pins)

    def key(self,spec):
        return hashlib.sha256(json.dumps(spec,sort_keys=True).encode()).hexdigest()

    def command(self,spec):
        return ['lean','-j1','-s131072','--run',str(self.group),*spec['targets']]

    def check(self,spec,run):
        info=read(run/'timing.json')
        out=run/'stdout'
        err=run/'stderr'
        if (info['exit']!=0 or info['command']!=self.command(spec) or
                info['spec']!=spec or err.read_bytes()!=b'' or info['stderr']!=digest(err)
                or info['stdout']!=digest(out) or digest(self.group)!=spec['group']):
            raise ValueError('review '+str(run))
        result=read(out)
        if (sorted(m for m,n in result['modules'])!=spec['targets'] or
            sorted(result['base'])!=spec['base'] or result['names']<=0):
            raise ValueError('wrong module set in '+str(run))
        return info,result

    def lookup(self,spec):
        success=self.out/(self.key(spec)+'.json')
        if not success.exists():
            return None
        receipt=read(success)
        run=self.out/receipt['run']
        if digest(run/'timing.json')!=receipt['timing']:
            raise ValueError('receipt changed')
        return self.check(spec,run)

    def run(self,targets):
        spec=self.spec(targets)
        key=self.key(spec)
        if self.lookup(spec):
            return
        run=Path(tempfile.mkdtemp(prefix=key[:10]+'-',dir=self.out))
        cmd=self.command(spec)
        print('start',run.name,len(targets),targets[0],flush=True)
        start=time.time()
        out=run/'stdout'
        err=run/'stderr'
        with out.open('xb') as f,err.open('xb') as e:
            proc=subprocess.Popen(cmd,env=self.b.env,stdout=f,stderr=e)
            _,code,r=os.wait4(proc.pid,0)
            proc.returncode=os.waitstatus_to_exitcode(code)
        finish=time.time()
        info=dict(command=cmd,start=start,end=finish,exit=proc.returncode,spec=spec,
            wall_s=round(finish-start,3),user_s=round(r.ru_utime,3),sys_s=round(r.ru_stime,3),
            max_rss_kib=r.ru_maxrss,stdout=digest(out),stderr=digest(err))
        write(run/'timing.json',info)
        self.check(spec,run)
        tmp=run/'receipt.json'
        write(tmp,dict(run=run.name,timing=digest(run/'timing.json')))
        os.link(tmp,self.out/(key+'.json'))
        print('saved',run.name,targets[0],info['wall_s'],'s',info['max_rss_kib'],'KiB',flush=True)

class Reuse(Replay):
    group=Path('../benchmark/KernelReuse.lean')

    def command(self,spec):
        needed={n for m in spec['targets'] for n in IMPORT.findall(path(m).read_text())}
        initial=sorted(needed-set(spec['targets']))
        return ['lean','-j1','-s131072','--run',str(self.group),*initial,'--targets',*spec['targets']]
