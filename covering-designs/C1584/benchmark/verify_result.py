"""Final clean build, exact statement and dependency checks, and full replay.

Run from formal/ in the pinned Lean environment after the numeric checks.
The first stage requires a premise-free Geo.Checkpoint. It writes Geo.Result
to the project only after its clean compilation, keeping previous results.
The second stage invokes the unchanged upstream checker. Both its exit code
and output are required. All audit logs stay in the clean build directory.
"""
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile
import time
from clean import Clean, ST, P, path, digest
from orbits import put

CHECKER=Path('../upstream/check_lean.lean')
CHECKSUM='671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd'
ROOT=P+'Geo.Result'
RESULT="""import LeapsInBounds.Proofs.Geo.Checkpoint

namespace C1584.Geo
open LeapsInBounds.CoveringDesign

theorem lower30 : LowerBound 15 8 4 30 := via_rotations

theorem upper30 : UpperBound 15 8 4 30 := C1584.upper

theorem exact30 : LowerBound 15 8 4 30 ∧ UpperBound 15 8 4 30 :=
  ⟨lower30, upper30⟩

theorem minimum30 : IsLeast {n : Nat | ∃ B, IsCovering 15 8 4 B ∧ B.card = n} 30 :=
  minimum_via_rotations

example : ∀ B : Finset (Finset (Fin 15)), IsCovering 15 8 4 B → 30 ≤ B.card :=
  lower30

example : ∃ B : Finset (Finset (Fin 15)), IsCovering 15 8 4 B ∧ B.card = 30 :=
  minimum30.1

#check lower30
#check upper30
#check exact30
#check minimum30
#print axioms lower30
#print axioms upper30
#print axioms exact30
#print axioms minimum30
end C1584.Geo
"""

CERTS=[dict(id=bound.lower()+'30',statementModule=ST,statement='LeapsInBounds.CoveringDesign.'+bound+'Bound',
            args=[15,8,4,30],proofModule=ROOT,theorem='C1584.Geo.'+bound.lower()+'30')
       for bound in ['Lower','Upper']]

# The separate preflight uses the upstream exact-type comparison and also
# walks the minimum and conjunction. Only the subsequent unaltered checker
# invocation counts as a replay.
AUDIT="""
def main (args : List String) : IO UInt32 := do
  let [input] := args | throw <| .userError "expected certificate input"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile input)
  let certs ← IO.ofExcept <| json.getArr? >>= (·.toList.mapM Cert.ofJson)
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `LeapsInBounds.Statements.CoveringDesign},
                             {module := `LeapsInBounds.Proofs.Geo.Result}] {}
  for c in certs do
    if let some err ← check env c then throw <| .userError err
  let roots := [`C1584.Geo.lower30, `C1584.Geo.upper30, `C1584.Geo.exact30,
                `C1584.Geo.minimum30, `C1584.Geo.fitsThree_complete]
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| .userError s!"Missing theorem {n}"
  unless (disallowedAxioms env roots).isEmpty do
    throw <| .userError "Unexpected axiom in dependency graph"
  let mods := env.header.moduleNames.filter isProofModule
  IO.println (toJson (mods.map Name.toString)).compress
  return 0
"""

def invoke(b,temp,title,cmd):
    print('start',title,*cmd,flush=True)
    start=time.time()
    out=temp/(title+'.stdout')
    err=temp/(title+'.stderr')
    with out.open('xb') as f,err.open('xb') as e:
        proc=subprocess.Popen(cmd,env=b.env,stdout=f,stderr=e)
        _,code,r=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(code)
    end=time.time()
    detail=dict(start=start,end=end,command=cmd,wall_s=end-start,user_s=r.ru_utime,
                sys_s=r.ru_stime,max_rss_kib=r.ru_maxrss,exit=proc.returncode,
                stdout=digest(out),stderr=digest(err))
    (temp/(title+'.json')).write_text(json.dumps(detail,sort_keys=True)+'\n')
    print(title,detail,flush=True)
    if proc.returncode or err.read_text().strip():
        raise RuntimeError('review '+str(temp))
    return json.loads(out.read_text())

def prepare(b):
    if digest(CHECKER)!=CHECKSUM:
        raise ValueError('pinned checker changed')
    if 'theorem via_rotations : LowerBound 15 8 4 30 :=' not in path(P+'Geo.Checkpoint').read_text():
        raise ValueError('conditional aggregate, complete the remaining checks first')
    staged=b.top/'staging'/path(ROOT)
    staged.parent.mkdir(parents=True,exist_ok=True)
    put(staged,RESULT)
    b.build(ROOT,source=staged)
    data=json.loads(b.record(ROOT).read_text())
    trace=Path(data['log']).read_text()
    for name in ['lower30','upper30','exact30','minimum30']:
        expected=f"'C1584.Geo.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in trace:
            raise ValueError('review axiom output in '+data['log'])
    put(path(ROOT),RESULT)
    print(trace,flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('--replay',action='store_true',help='include the full upstream kernel replay')
    a=p.parse_args()
    if not a.out.is_dir():
        p.error('pass the directory created by clean.py')
    b=Clean(a.out)
    prepare(b)
    temp=Path(tempfile.mkdtemp(dir=b.top,prefix='audit-'))
    spec=temp/'check.json'
    spec.write_text(json.dumps(CERTS,indent=2)+'\n')
    lean=['lean','-j1','-s131072','--run']
    pre=temp/'Audit.lean'
    pre.write_text(CHECKER.read_text().split('def replayProofs ',1)[0].rsplit('/--',1)[0]+AUDIT)
    actual=invoke(b,temp,'preflight',lean+[str(pre),str(spec)])
    expected=sorted(m for m in b.done if m.startswith(P))
    if sorted(actual)!=expected:
        raise ValueError('different import closures '+repr(set(actual)^set(expected)))
    records=[json.loads(b.record(m).read_text()) for m in b.done]
    stats=dict(proof_modules=len(expected),proof_bytes=sum(path(m).stat().st_size for m in expected),
               first_start=min(r['start'] for r in records),last_finish=max(r['finish'] for r in records),
               total_user_s=sum(r['user_s'] for r in records),total_sys_s=sum(r['sys_s'] for r in records),
               total_wall_s=sum(r['wall_s'] for r in records),max_rss_kib=max(r['max_rss_kib'] for r in records),
               checker=CHECKSUM,statement=digest(path(ST)),spec=digest(spec),preflight=digest(pre),
               build_records=b.done)
    (temp/'closure.json').write_text(json.dumps(stats,sort_keys=True,indent=2)+'\n')
    print('clean build, exact statements and axiom audit passed',temp,flush=True)
    if not a.replay:
        print('kernel replay still required')
        return
    if digest(CHECKER)!=CHECKSUM or digest(spec)!=stats['spec']:
        raise ValueError('changed replay input')
    result=invoke(b,temp,'upstream',lean+[str(CHECKER),str(spec)])
    if result!={}:
        raise RuntimeError('checker errors '+str(result))
    after=Clean(a.out)
    after.build(ROOT)
    if after.done!=b.done or digest(CHECKER)!=CHECKSUM or digest(spec)!=stats['spec']:
        raise ValueError('changed inputs during replay')
    print('upstream returned {} after full proof-module replay',temp)

if __name__=='__main__':
    main()
