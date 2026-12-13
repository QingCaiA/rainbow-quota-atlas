"""Finite regression of the two directed edge tests. No Lean proof uses this file."""
from itertools import combinations
from pathlib import Path
import argparse
import json


def expand(arms, direct):
    adj = [set() for _ in arms]
    def edge(u,v):
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    for u,v in direct:
        edge(u,v)
    for i,row in enumerate(arms):
        for length in row:
            v=i
            for _ in range(length):
                a=len(adj)
                adj.extend([set(),set()])
                edge(v,a)
                edge(a,a+1)
                edge(v,a+1)
                v=a+1
    return adj


def scan(adj, d, square):
    vertices=set(range(len(adj)))
    hubs=set()
    for v,nb in enumerate(adj):
        common=vertices.copy()
        for x,y in combinations(nb,2):
            if x in adj[y]:
                common.intersection_update((x,y))
        if not common:
            hubs.add(v)
    arcs={(p,x) for x in hubs for p in adj[x] & hubs}
    # Only need states with an incoming hub edge. Recursion stays in this set.
    marked={(p,x) for p,x in arcs if adj[p] & adj[x]}
    state={(p,x,0) for p,x in arcs}
    steps=1
    while True:
        nxt=set(state)
        for x,y,l in state:
            for p in (adj[x] & hubs)-{y}:
                nxt.add((p,x,l))
                if l<d and (x,y) in marked:
                    nxt.add((p,x,l+1))
        if nxt==state:
            break
        state=nxt
        steps+=1
        assert steps <= len(adj)**2*(d+1)
    return sorted([x,y] for x,y in arcs if x<y and (square or (x,y) in marked)
                  and (x,y,d) in state and (y,x,d) in state)


def run():
    tests=[]
    def check(name,arms,direct,r,expected):
        adj=expand(arms,direct)
        odd=scan(adj,r-2,False)
        even=scan(adj,r-1,True)
        if expected==2*r+1:
            assert len(odd)>=2 and len(even)<2
        if expected==2*r+2:
            assert len(even)>=2
        tests.append(dict(name=name,r=r,arms=arms,direct=direct,vertices=len(adj),
            edges=sum(map(len,adj))//2,odd_guards=odd,even_guards=even,
            theorem_index=expected))
    for q in range(2,10):
        tree=[[i,i+1] for i in range(q-1)]
        for r in range(2,7):
            for t in range(1,r):
                check('two terminal chains',[[r,t]]+[[1,1]]*(q-2)+[[r,t]],tree,r,2*r+1+(q>2))
            if q>=3:
                for site in range(q):
                    arms=[[r,r]]+[[1,1] for _ in range(q-1)]
                    arms[site].append(r)
                    check('one added arm',arms,tree,r,2*r+1+(site>=2))
    for n in range(5,10):
        for t in range(4):
            for r in (2,3,4):
                arms=[[r,1] if i==0 or i>=n else [] for i in range(n+t+1)]
                base=[[i,i+1] for i in range(n+t)]+[[n+t,0]]
                check('marked cycle',arms,base,r,2*r+1+(t>0))
                if t==1:
                    check('marked cycle with chord',arms,base+[[0,n]],r,'linear')
    return tests


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--input',type=Path,help='JSON with arms, direct (base edges), r')
    args=parser.parse_args()
    if args.input:
        s=json.loads(args.input.read_bytes())
        assert isinstance(s['r'],int) and s['r']>=2
        graph=expand(s['arms'],s['direct'])
        print(json.dumps(dict(odd_guards=scan(graph,s['r']-2,False),
                              even_guards=scan(graph,s['r']-1,True))))
    else:
        samples=run()
        data=(json.dumps(samples,ensure_ascii=False,separators=(',',':'))+'\n').encode()
        target=Path(__file__).parent/'verification'/'examples.json'
        if args.record:
            target.write_bytes(data)
        elif target.read_bytes()!=data:
            raise ValueError('Record mismatch')
        print('PASS',len(samples),'finite guard tests')
        for index in [9,10,'linear']:
            print('example',next(a for a in samples if a['theorem_index']==index))
