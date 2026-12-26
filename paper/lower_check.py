"""Verify a tree of exclusions on the 36 input sites."""
from pathlib import Path
from itertools import combinations
from math import isqrt
from collections import Counter
from heapq import heappush, heappop
base=Path(__file__).resolve().parent
P=[tuple(map(int,s.split(','))) for s in (base/'input/Z.csv').read_text('ascii').splitlines()]
R=1445325922419711586706166
scale=10**15
def require(c,*info):
    if not c: raise ValueError(info)
require(len(P)==len(set(P))==36 and all(len(p)==2 for p in P))
def sub(u,v):return (u[0]-v[0],u[1]-v[1])
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def turn(i,j,k):return det(sub(P[j],P[i]),sub(P[k],P[i]))
V=range(len(P))
E=list(combinations(V,2))
A=set(range(len(E)))
areas=[abs(turn(*T)) for T in combinations(V,3)]
require(min(areas)>0)
hull=[(i,j) for i,j in E if len({turn(i,j,k)>0 for k in V if k not in (i,j)})==1]
print('triples',len(areas),'min doubled area',min(areas),'hull',len(hull),
      'interior',sorted(set(V)-{k for h in hull for k in h}))
# Parametric segment intersection, using strict open intervals, no division.
def inside(p,q):return 0<p<q or q<p<0
def clash(e,f):
    a,b=map(P.__getitem__,E[e]);c,d=map(P.__getitem__,E[f])
    u,v,t=sub(b,a),sub(d,c),sub(c,a)
    D=det(u,v)
    return inside(det(t,v),D) and inside(det(t,u),D)
C=[set() for _ in E]
for e,f in combinations(range(len(E)),2):
    if clash(e,f):C[e].add(f);C[f].add(e)
print('edges',len(E),'conflicts',sum(map(len,C))//2)
sq=[scale**2*sum(v*v for v in sub(P[i],P[j])) for i,j in E]
w=list(map(isqrt,sq))
require(all(u*u<=s<(u+1)**2 for s,u in zip(sq,w)))
def budget(r):return [(u+1)*r//10**24 for u in w]
# Reachability with a fixed integer length budget. No "infinite" numerical sentinel.
def over(G,t,B):
    source,target=E[t]
    adj=[[] for _ in V]
    for e in G:
        i,j=E[e]
        adj[i].append((j,w[e]));adj[j].append((i,w[e]))
    q=[(0,source)]
    done=set()
    while q:
        cost,u=heappop(q)
        if u in done:continue
        if u==target:return False
        done.add(u)
        for v,l in adj[u]:
            if v not in done and cost+l<=B[t]:heappush(q,(cost+l,v))
    return True
def verify(lines,r):
    B=budget(r)
    todo=[(A,0)]
    stat=Counter()
    for line_no,line in enumerate(lines,1):
        require(todo,'extra record',line_no)
        g,depth=todo.pop()
        op,*args=line.split()
        stat[op]+=1
        stat['depth']=max(stat['depth'],depth)
        nums=list(map(int,args))
        require(all(j in A for j in nums),'bad index')
        if op=='X':
            t,=nums
            require(over(g,t,B),'invalid terminal',line_no,E[t])
        elif op=='D':
            e,t=nums
            require(e in g and over(g-C[e],t,B),'invalid exclusion',line_no,E[e],E[t])
            todo.append((g-{e},depth))
        elif op=='S':
            e,=nums
            require(e in g and g&C[e],'invalid split',line_no)
            children=[(g-{e},depth+1),(g-C[e],depth+1)]
            todo.extend(children)
        else:raise ValueError('unknown opcode')
    require(not todo and stat['S']+1==stat['X'],'missing branch',len(todo))
    return dict(stat)
if __name__=='__main__':
    trace=(base/'trace.txt').read_text('ascii').splitlines()
    print('PASS',R,'/10^24 strict lower, scale',scale,verify(trace,R))
    for label,test,r in [('truncated',trace[:-1],R),('threshold +1 unit',trace,R+1),
                         ('root X', ['X 0'],R)]:
        try: verify(test,r)
        except ValueError as err: print('REJECT',label,err)
        else: raise RuntimeError(('unexpected control acceptance',label))
