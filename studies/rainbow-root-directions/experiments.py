"""Diagnostics only. The Lean proof uses none of these computations."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from math import log, floor

base = Path(__file__).parent / 'verification'
def mode(r, double, s):
    return 2*r + 1 + int(double and s > 1)

def level(k, r, double, m, f, t):
    """Largest integer satisfying the unit-normalized resource bound."""
    a = mode(r, double, m+f)
    def test(x):
        return max((t+1)*x**r,(m+f)*x**a) <= k
    lo,hi=0,k+1
    while hi-lo>1:
        mid=(hi+lo)//2
        if test(mid): lo=mid
        else: hi=mid
    assert test(lo) and not test(lo+1)
    return a,lo,(t+1)*lo**r,(m+f)*lo**a

lines=['depth\tdouble\tk\tm\tf\tt\tdenominator\tgrid_x\tvertex_term\tcolour_term\tcase']
for r in (2,3,5):
    for joint in (0,1):
        for u in (2,5,17):
            a=mode(r,joint,2)
            k=u**(2*a)
            for m,f,t,tag in [
                    (1,0,0,'fixed'),
                    (1,1,0,'one-colour'),
                    (2,0,0,'two-components'),
                    (1,floor(log(k))-1,0,'log'),
                    (1,max(0,floor(log(log(k)))-1),0,'loglog'),
                    (1,u**a-1,u**(2*a-r)-1,'transition'),
                    (1,u**a-1,2*u**(2*a-r)-1,'vertex')]:
                data=level(k,r,joint,m,f,t)
                if tag=='transition':
                    assert data[1:]==(u,k,k)
                lines.append('\t'.join(map(str,(r,joint,k,m,f,t,*data,tag))))
(base/'scales.tsv').write_bytes(('\n'.join(lines)+'\n').encode())
print('Normalized threshold diagnostics:',len(lines)-1,'rows. No assertion on Lean size cutoffs.')
for t,a in [(12,144),(13,200),(18,300)]:
    H=range(3*t)
    Y=range(3*t,3*t+3*a)
    def colour(x,y):
        x,y=sorted((x,y))
        return 0 if y in H else x+1
    counts=Counter(colour(x,y) for x,y in combinations(range(3*t+3*a),2))
    assert 2*counts[0]==3*t*(3*t-1)
    assert all(len({colour(v,y) for y in Y})==1 for v in H)
    assert all(colour(v,w)==0 for v,w in combinations(H,2))
    peak=max(2*sum(counts[j] for j in {0,i}) for i in counts)
    assert peak<=2*t*a
    print(f't={t} a={a} orientated banned mass={2*counts[0]} max union={peak} cap={2*t*a}')
