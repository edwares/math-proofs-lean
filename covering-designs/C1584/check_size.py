"""Compute the stored Lean dependency size using the Leaps proof-module rule.
Pass the formal directory, followed by one or more module suffixes.
No certificate YAML is submitted here. Count it separately for any future submission.
"""
import sys,re,json
from pathlib import Path
def footprint(root,modules):
    pending=list(modules)
    seen={}
    while pending:
        name=pending.pop()
        if name in seen or not name.startswith('LeapsInBounds.Proofs.'):continue
        p=root/(name.replace('.','/')+'.lean')
        s=p.read_text()
        seen[name]=p.stat().st_size
        pending+=re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)',s,re.M)
    return seen
if __name__=='__main__':
    path=Path(sys.argv[1])
    modules=['LeapsInBounds.Proofs.'+s for s in sys.argv[2:]]
    seen=footprint(path,modules)
    byarea={}
    for m,length in seen.items():
        label=m.split('.')[2]
        byarea[label]=byarea.get(label,0)+length
    print('roots',','.join(modules))
    print(len(seen),'proof modules',sum(seen.values()),'bytes before YAML')
    print(json.dumps(byarea,sort_keys=True))
