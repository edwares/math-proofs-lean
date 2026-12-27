"""Exact branch models and local link transforms. No external solver required."""
import json,itertools,collections
from pathlib import Path
from campaign import V,P,Q,A,X,B,C,PAIRS,TRIPLES,p_link_model,anchor
OUT=Path('results_v3')
def completions(h):
    fixed, choices, _=p_link_model(h)
    return [fixed+tuple(choices[i] for i in sorted(map(int,line.split()))) for line in (OUT/f'link_sets_{h}.txt').read_text().splitlines()]
def transform(h,rec):
    b,U,W=rec['representative'];U=set(U);W=set(W)
    groups=[set((A,*X)),set(B),set(C)]
    x=set(next(g for g in groups if b in g))-{b}
    g1,g2=[g for g in groups if b not in g]
    if len(g1&U)>2:U,W=W,U
    j=len(g1&U);assert j in (1,2)
    mp=[Q,P,b,*sorted(x),*sorted(g1&U),*sorted(g1&W),*sorted(g2&U),*sorted(g2&W)]
    assert len(mp)==14 and set(mp)==set(V)
    assert {tuple(sorted(mp[i] for i in row)) for row in anchor(j)}=={tuple(row) for row in rec['fixed'] if Q in row}
    return j,mp
def get_branches():
    frontier=json.loads(Path('results_v2/two_root_frontier.json').read_text())
    for case in frontier['cases']:
        h=case['first_root_case']
        for k,rec in enumerate(case['records'],1):
            j,mp=transform(h,rec)
            yield h,k,j,mp,rec
def transformed(rows,mp):
    return tuple(sorted(tuple(sorted(mp[i] for i in row)) for row in rows))
def prepare():
    import struct
    links={h:completions(h) for h in (1,2)}
    outer=tuple(range(2,14));pairs=list(itertools.combinations(outer,2));triples=list(itertools.combinations(outer,3))
    pair_idx={p:i for i,p in enumerate(pairs)};triple_idx={t:i for i,t in enumerate(triples)}
    def features(root,blocks):
        # Multiplicities include shared blocks in both links; subtract shared once later.
        d=[0]*12;p=[0]*66;cov=0
        for row in blocks:
            out=tuple(i for i in row if i>=2)
            for i in out:d[i-2]+=1
            for t in itertools.combinations(out,2):p[pair_idx[t]]+=1
            for t in itertools.combinations(out,3):cov|=1<<triple_idx[t]
        return bytes(d)+bytes(p)+cov.to_bytes(32,'little')
    raw_features={h:[features(None,b) for b in L] for h,L in links.items()}
    info=[]
    for h,k,j,mp,rec in get_branches():
        name=f'c{h}_{k:02d}'
        l1=links[h];l2=[transformed(b,mp) for b in links[j]]
        shared=[row for row in rec['fixed'] if P in row and Q in row]
        sd=[sum(i in row for row in shared) for i in outer]
        sp=[sum(set(pair)<=set(row) for row in shared) for pair in pairs]
        assert sd==[1]*12
        with (OUT/f'{name}.bin').open('wb') as f:
            f.write(struct.pack('<II',len(l1),len(l2)));f.write(bytes(sp))
            for record in raw_features[h]:f.write(record)
            for b in l2:f.write(features(None,b))
        info.append(dict(branch=name,case_p=h,case_q=j,second_neighbor=rec['representative'][0],mapping=mp,fixed=rec['fixed'],raw_orbit_members=len(rec['members']),links_p=len(l1),links_q=len(l2),pairs=len(l1)*len(l2)))
    (OUT/'branches.json').write_text(json.dumps(info,indent=2)+'\n')
    print('raw paired link choices:',sum(v['pairs'] for v in info),'branches:',len(info))
if __name__=='__main__':
    prepare()
