"""Partition the C1584 Geo.Result closure, replay it and audit the receipts.

From formal with LEAN_PATH from Lake, after verify_result.py OUT (preflight),
run python3 -B ../benchmark/replay_all.py OUT OUT/audit-xxxxxxxx --run
and repeat with --check. Existing successful groups are always checked first.
"""
import argparse,fcntl,os,re,time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from replay_group import Replay, Reuse, read, write, P, ROOT, Path, digest
from clean import MEM

def partition(standard,shared):
    seen=set()
    plan=[]
    def step(*roots,first=False):
        client=standard if first else shared
        group=sorted(set().union(*(client.deps[P+n] for n in roots))-seen)
        if not group:
            raise ValueError(roots)
        spec=client.spec(group)
        if not set(spec['base'])<=seen:
            raise ValueError('out of order')
        plan.append((client,spec))
        seen.update(group)
    step('CoveringDesignSeven.Cases',first=True)
    step('C1584.Upper','Geo.Planes','C1584.Incidence','C1584.ResidualDemand',first=True)
    step('Geo.ClassThree',first=True)
    step('Geo.Match','Geo.Catalog')
    step('Geo.Dominance')
    step('Geo.Expansion','Geo.Equality','Geo.Produce')
    step('C1584.Paths')
    step('C1584.Select','C1584.Realize','Geo.Ten','Geo.OneData','Geo.Shared')
    for i in range(0,17,3):
        step(*('C1584.Exclude'+str(j) for j in range(i,min(17,i+3))))
    step('Geo.Trial','Geo.Wide','Geo.Mask','Geo.OrbitCover','Geo.StarTest')
    step('Geo.OneTies')
    for x in ['Nine','EightHard','ClassOne','ClassTwo','ClassFour','ClassSix',
              'Stability','Shapes','Canonical','MaskLists']:
        step('Geo.'+x)
    # Numeric modules have no dependencies on one another.
    for prefix,width in [('K1B',5),('K4B',1),('K6B',1),('K2B',4),('R1B',5),
                         ('R4B',4),('R6B',4),('Batch',4)]:
        matches=sorted((m[len(P):] for m in shared.records if m.startswith(P+'Geo.'+prefix)),
                       key=lambda m:int(m.split(prefix)[-1]))
        for start in range(0,len(matches),width):
            step(*matches[start:start+width])
    step('Geo.TwoSample')
    step('Geo.Rotated','Geo.Series','Geo.Progress2')
    step('Geo.Result')
    if seen!=set(shared.records):
        raise ValueError('incomplete plan')
    return plan

def rss(client,spec):
    # Initial reservation in decimal MB. The scheduler also checks actual cgroup use.
    if type(client) is Replay:
        return 6600
    kib=max(client.records[m]['max_rss_kib'] for m in spec['targets'])
    return (kib*1024)//1000000 + 1400

def collect(plan):
    accepted=set()
    pending=[]
    results=[]
    for client,spec in plan:
        entry=client.lookup(spec)
        if not entry:
            pending.append((client,spec))
            continue
        if not set(spec['base'])<=accepted or set(spec['targets'])&accepted:
            raise ValueError('missing predecessor or repeated module')
        info,report=entry
        key=client.key(spec)
        record=client.out/(key+'.json')
        results.append(dict(key=key,receipt=digest(record),modules=len(spec['targets']),
            constants=sum(n for _,n in report['modules']),auxiliary=report['auxiliary'],
            **{f:info[f] for f in ['start','end','user_s','sys_s','wall_s','max_rss_kib']}))
        accepted.update(spec['targets'])
    return accepted,pending,results

def schedule(plan,jobs,budget):
    done,todo,_=collect(plan)
    active={}
    print('resume',len(done),'modules,',len(todo),'remaining groups',flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        while todo or active:
            reserved=sum(rss(c,g) for c,g in active.values())
            current=int(MEM.read_text())//1000000 if MEM.exists() else 0
            if todo and len(active)<jobs:
                for i,(c,g) in enumerate(todo):
                    need=rss(c,g)
                    if not set(g['base'])<=done or reserved+need>budget:
                        continue
                    if active and current+need>15500:
                        continue
                    todo.pop(i)
                    active[pool.submit(c.run,g['targets'])]=(c,g)
                    break
            if not active:
                raise ValueError('blocked group or insufficient memory budget')
            for f in wait(active,timeout=1,return_when=FIRST_COMPLETED).done:
                c,g=active.pop(f)
                f.result()
                if not c.lookup(g):
                    raise ValueError('no receipt')
                done.update(g['targets'])
                print('completed',len(done),'modules',flush=True)

def summary(plan):
    covered,todo,rows=collect(plan)
    result=dict(modules=len(covered),groups=len(rows),pending=len(todo),
        constants=sum(r['constants'] for r in rows),
        auxiliary=sum(len(r['auxiliary']) for r in rows),
        start=min((r['start'] for r in rows),default=0),end=max((r['end'] for r in rows),default=0),
        max_rss_kib=max((r['max_rss_kib'] for r in rows),default=0),
        **{key:round(sum(r[key] for r in rows),3) for key in ['wall_s','user_s','sys_s']})
    print(result,flush=True)
    return dict(**result,receipts=rows)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('audit',type=Path)
    mode=p.add_mutually_exclusive_group(required=True)
    for option in ['plan','status','run','check']:
        mode.add_argument('--'+option,action='store_true')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--budget',type=int,default=14500,help='total reservations in MB')
    a=p.parse_args()
    if not a.out.is_dir() or not (a.audit/'closure.json').is_file():
        p.error('use the completed clean build and its preflight audit directory')
    def setup():
        return partition(Replay(a.out,a.audit),Reuse(a.out,a.audit))
    plan=setup()
    if a.plan:
        for i,(c,g) in enumerate(plan):
            print(i,len(g['targets']),len(g['base']),rss(c,g),g['targets'][0].split('.')[-1],
                  g['targets'][-1].split('.')[-1])
        return
    if a.run:
        lock=(a.audit/'groups.lock').open('a')
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        schedule(plan,a.jobs,a.budget)
        plan=setup()
    result=summary(plan)
    if a.status:
        return
    if result['pending'] or result['modules']!=len(plan[0][0].records):
        raise ValueError('incomplete replay')
    output=a.audit/'replay.json'
    if not output.exists():
        write(output,result)
    if result!=read(output):
        raise ValueError('changed replay report')
    print('All groups covered with checked predecessor receipts. Run the final audit.')

if __name__=='__main__':
    main()
