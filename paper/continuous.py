"""Continuous certificate, integer arithmetic. Barycentric clipping on pairs of sectors."""
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,product
from math import gcd
from heapq import heappop,heappush
from collections import Counter
import json
base=Path(__file__).resolve().parent
K=10**18
M=10**10
U=10**6
def up(a,b):return -((-a)//b)
def need(v,*msg):
    if not v: raise ValueError(msg)
def atan(d,k):return sum(Fraction((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(k))
# arctan(1/2)+arctan(1/3) = pi/4.
P=3141592653589793238
need(P<4*K*(atan(2,36)+atan(3,36))<4*K*(atan(2,37)+atan(3,37))<P+1)
def arc(t):
    need(t>=0,'negative arc')
    return up((P+1)*t,M)
@lru_cache(None)
def trig(t):
    need(0<=t<=M,'range',t)
    x=P*min(t,M-t)//M
    a=b=l=h=x
    for j in range(1,15):
        d=K*K*(2*j)*(2*j+1)
        a=a*x*x//d
        b=up(b*x*x,d)
        if j%2:l-=b;h-=a
        else:
            if j<14:l+=a
            h+=b
    return max(0,l),min(h+2,K)
def chord(t):return trig(abs(t))[1]
def topology(F,T):
    m=len(F)
    need(len(T)==3 and len(set(T))==3 and all(type(k)==int and 0<=k<m for k in F+T))
    # Model the cyclic order by points (i,i^2) on a parabola. Two internal test points per sector.
    q=3*m
    edges=set()
    def add(a,b):
        a,b=a%q,b%q
        if a!=b:edges.add(tuple(sorted((a,b))))
    for a,b in combinations(T,2):add(3*a,3*b)
    for i,f in enumerate(F):
        for s in range(4):add(3*i+s,3*f)
    for k in range(q):add(k,k+1)
    def side(a,b,c):return (b-a)*(c-a)*(c-b)
    for (a,b),(c,d) in combinations(edges,2):
        if side(a,b,c)*side(a,b,d)<0 and side(c,d,a)*side(c,d,b)<0:
            raise ValueError(('crossing',a,b,c,d))
    return {(i//3,j//3) for i,j in edges if i%3==j%3==0}
def matrix(X,F,T,err):
    m=len(F)
    adj=[[] for i in F]
    def add(i,j,v):
        w=v+arc(2*err)
        adj[i].append((j,w));adj[j].append((i,w))
    for i,j in sorted(topology(F,T)):add(i,j,chord(X[i]-X[j]))
    for i in range(m):add(i,(i+1)%m,arc(X[i+1]-X[i]))
    H=[]
    for s in range(m):
        q=[(0,s)]; D={}
        while q:
            v,k=heappop(q)
            if k in D:continue
            D[k]=v
            for j,c in adj[k]:
                if j not in D:heappush(q,(v+c,j))
        need(len(D)==m)
        H.append([D[j] for j in range(m)])
    return H
def no_common_point(rows):
    # Closed triangle p>=0 (homogeneous coordinates). Clip by each possible failure halfplane.
    poly=[(1,0,0),(0,1,0),(0,0,1)]
    for a,b,c in rows:
        if max(a,b,c)<0:return True
        if min(a,b,c)>=0:continue
        nxt=[]
        x=poly[-1]; u=a*x[0]+b*x[1]+c*x[2]
        for y in poly:
            v=a*y[0]+b*y[1]+c*y[2]
            if u*v<0:
                p=tuple(abs(v)*t+abs(u)*s for t,s in zip(x,y))
                g=gcd(*p)
                nxt.append(tuple(t//g for t in p))
            if v>=0:nxt.append(y)
            x,u=y,v
        if not nxt:return True
        poly=nxt
    return False
def verify(obj):
    X,F,T,t,err=(obj[k] for k in ('cuts','fans','triangle','ppm','radius'))
    m=len(F)
    need(all(type(v)==int for v in X+[t,err]),len(X))
    need(0<=err<=10**5 and len(X)==m+1 and X[0]==0 and X[-1]==M)
    g=45*M//100
    need(all(0<v-u<=g for u,v in zip(X,X[1:])))
    need(arc(g)*U<t*trig(g)[0] and trig(g)[0]*100>98*K)
    H=matrix(X,F,T,err)
    exits=[(i,(i+1)%m,f) for i,f in enumerate(F)]
    @lru_cache(None)
    def costs(i,x):
        return arc(x-X[i]),arc(X[i+1]-x),chord(x-X[F[i]])
    choices=list(product(range(3),repeat=2))
    @lru_cache(40000)
    def vertex(i,j,x,y):
        A,B=costs(i,x),costs(j,y)
        tx=t*trig(y-x)[0]
        return tuple(U*(A[u]+H[exits[i][u]][exits[j][v]]+B[v]+2*arc(err))-tx for u,v in choices)
    stats=Counter()
    for i,j in combinations(range(m),2):
        todo=[(X[i],X[i+1],X[j],X[j+1],0)]
        while todo:
            a,b,c,d,h=todo.pop()
            stats['depth']=max(stats['depth'],h)
            if d-a<=g or c-b>=M-g:stats['short']+=1;continue
            # Only the exit chords need a curvature allowance. pi^2/8 < 5/4.
            ex=up(5*K*(b-a)**2,4*M*M)
            ey=up(5*K*(d-c)**2,4*M*M)
            allowances=[U*(ex*(u==2)+ey*(v==2)) for u,v in choices]
            lo=vertex(i,j,a,c);hi=vertex(i,j,b,d)
            for mid in (vertex(i,j,b,c),vertex(i,j,a,d)):
                if not no_common_point((l+e,z+e,r+e) for l,z,r,e in zip(lo,mid,hi,allowances)):break
            else:
                stats['pair_of_triangles']+=1;continue
            stats['split']+=1
            need(max(b-a,d-c)>1,'unresolved',i,j,a,b,c,d)
            if b-a>=d-c:
                z=(a+b)//2
                todo.extend([(a,z,c,d,h+1),(z,b,c,d,h+1)])
            else:
                z=(c+d)//2
                todo.extend([(a,b,c,z,h+1),(a,b,z,d,h+1)])
    need(stats['short']+stats['pair_of_triangles']==stats['split']+m*(m-1)//2)
    print('PASS',m,t,'radius',err,'min gap',min(b-a for a,b in zip(X,X[1:])),dict(stats),flush=True)
def load(name):
    data=json.loads((base/'input'/(name+'.json')).read_text('utf8'))
    data.setdefault('radius',0)
    return data
if __name__=='__main__':
    print('pi floor',P,'sine 0.45',trig(45*M//100))
    need(no_common_point([(-1,0,0),(0,-1,0),(0,0,-1)]))
    need(not no_common_point([(-1,0,0),(0,-1,0)]))
    need(not no_common_point([(2,-1,-1),(-1,2,-1),(-1,-1,2)]))
    for name,t,err in [('cut1',1445200,0),('circle',1445060,0),('tail',1445100,7000)]:
        o=load(name)
        need(o['ppm']==t and o['radius']==err and len(o['fans'])==(14 if name=='cut1' else 22))
        verify(o)
    for what in ['cross','lowered','larger radius']:
        o=load('cut1')
        if what=='cross':o['fans'][1]=9
        if what=='lowered':o['ppm']=1445180
        if what=='larger radius':o['radius']=100000
        try:verify(o)
        except ValueError as err: print('REJECT',what,err)
        else:raise RuntimeError('unexpected pass '+what)
