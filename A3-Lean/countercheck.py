"""Read-only diagnostic. Run beside the generated sources; standard Python >=3.10."""
import json, re, math, sys, os
from pathlib import Path
from itertools import combinations
from collections import Counter
from functools import cache
os.chdir(Path(__file__).resolve().parent)
if not __debug__:raise RuntimeError('Please disable -O')
def txt(name):return Path(name).read_text(encoding='utf8')
E=list(combinations(range(36),2))
X,Y=[int(re.search('def '+k+r' : ℕ := (\d+)',txt('Sites.lean'))[1]) for k in 'XY']
def unpack(v):return [(v>>(54*k))%(1<<54) for k in range(36)]
P=list(zip(unpack(X),unpack(Y)))
assert [(x-15*10**14,y-15*10**14) for x,y in P]==[tuple(map(int,s.split(','))) for s in txt('Z.csv').splitlines()]
def det(i,j,k):
 a,b=P[i];c,d=P[j];x,y=P[k]
 return (c-a)*(y-b)-(x-a)*(d-b)
def crosses(e,f):
 i,j=E[e];p,q=E[f]
 return det(i,j,p)*det(i,j,q)<0 and det(p,q,i)*det(p,q,j)<0
A=min(abs(det(*t)) for t in combinations(range(36),3))
assert A>0
W=[math.isqrt(sum((a-b)**2 for a,b in zip(P[i],P[j]))) for i,j in E]
q={};num=0;calls=0
def check_leaf(e,p,Q):
 i,j=E[e]
 return (p[j]-p[i])*10**11>(W[e]+1)*144532592241 and all((Q>>f)&1 or abs(p[b]-p[a])<=W[f] for f,(a,b) in enumerate(E))
for line in txt('witness.txt').splitlines():
 k,e,l,r,s,*v=line.split();k,e,l,r=map(int,(k,e,l,r))
 assert k not in q
 Q=int(s,2)
 if l<0:
  p=list(map(int,v))
  assert len(p)==36 and check_leaf(e,p,Q)
  if num==0:assert not check_leaf(e,p,0)
  num+=1
 else:
  assert (q[r]&~(Q|1<<e))==0
  mask=q[l]&~Q
  while mask:
   f=(mask&-mask).bit_length()-1
   assert crosses(e,f)
   mask&=mask-1;calls+=1
 q[k]=Q
assert q[k]==0
print('36 translated sites match. min |det|',A,'leaves',num,'resolutions',len(q)-num,'conflict uses',calls)
o=json.loads(txt('cut1.json'));X=o['cuts'];M=10**10
F=[tuple(map(int,r)) for r in re.findall(r'Fan := ⟨⟨(\d+),(\d+)⟩,(\d+)⟩',txt('Network.lean'))]
assert len(F)==18 and X[-1]==M and all(F[i][:2]==(X[i],X[i+1]) and F[i][2]%M==X[j] for i,j in enumerate(o['fans']))
assert {(a,h) for a,b,h in F[14:17]}==set(combinations([X[i] for i in o['triangle']],2))
assert F[17]==(0,0,M)
# Independently read the proof DAG, without calling either generator.
nodes={};roots={}
for m in range(6):
 for row in txt('Cover%d.lean'%m).splitlines():
  if row.startswith('def '):nodes[row.split()[1]]=row.split(':= ')[1]
  if row.startswith('theorem '):
   i,j=map(int,row.split()[1][2:].split('_'));roots[i,j]=row.split()[7]
assert set(roots)==set(combinations(range(14),2))
count=Counter();depth=0;paths=Counter()
# Independent exact arithmetic. Pi via 4 atan(1/5) - atan(1/239).
from fractions import Fraction as Rat
def atan(d,k):return sum(Rat((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(k))
assert 31415926535<M*(16*atan(5,12)-4*atan(239,13))
assert M*(16*atan(5,13)-4*atan(239,12))<31415926536
@cache
def enclosure(t):
 assert 0<=t<=M
 z=t*31415926536
 # Positive and negative terms are accumulated as independent rationals.
 a=b=Rat(0)
 for j in range(1,22,2):
  v=Rat(M*z**j,math.factorial(j)*10**(20*j))
  if j%4==3:b+=v
  else:
   if j==21:lo=max(0,int(a)-int(b)-2)
   a+=v
 return lo,max(0,int(a)+2-int(b))
def arc(t):return 31415926536*t//M+9
def topo(fans):
 # Each open sector gets a sample, with both ends kept distinct on the lift.
 edges=set()
 for l,r,h in fans:
  for v in (2*l,l+r,2*r):edges.add(tuple(sorted([v,2*h])))
 return all(not (a<c<b<d or c<a<d<b) for (a,b),(c,d) in combinations(edges,2))
assert topo(F)
assert not topo(F+[(X[3],X[3],X[9])])
assert arc(4500000000)*10**6<=1445200*enclosure(4500000000)[0]
assert X==sorted(set(X)) and X[0]==0
for a,b,h in F[:14]:
 assert b-a<=4500000000 and max(h-a,b-h)<=M//2
@cache
def fee(x,y):
 for l,r,h in F:
  if (l<=x<=r and h==y) or (l<=y<=r and h==x):return enclosure(abs(x-y))[1]+8
 return arc(abs(x-y))
def exitprice(i,a,b,k):
 l,r,h=F[i]
 assert l<=a<=b<=r
 if k==0:return l,arc(b-l)
 if k==1:return r,arc(r-a)
 assert k==2
 return h,enclosure(max(h-a,b-h))[1]+8
margin=None
def walk(name,a,b,c,d,h):
 global depth,margin
 depth=max(depth,h);kind,*args=nodes[name].split();count[kind]+=1
 if kind=='.near':assert d-a<=4500000000 or c-b>=5500000000
 elif kind=='.run':
  ps=json.loads(' '.join(args[2:]))
  paths[len(ps)]+=1
  assert all(p in X for p in ps)
  x,e=exitprice(i,a,b,int(args[0]))
  y,f=exitprice(j,c,d,int(args[1]))
  cost=e+f+sum(fee(u,v) for u,v in zip([x]+ps,ps+[y]))
  lower=min(enclosure(c-b)[0],enclosure(d-a)[0])
  slack=1445200*lower-10**6*cost
  assert slack>=0
  if margin is None or slack<margin[0]:margin=slack,(i,j,a,b,c,d),lower,cost
 elif kind=='.hor':
  t=(a+b)//2
  walk(args[0],a,t,c,d,h+1);walk(args[1],t,b,c,d,h+1)
 else:
  assert kind=='.ver'
  t=(c+d)//2
  walk(args[0],a,b,c,t,h+1);walk(args[1],a,b,t,d,h+1)
for (i,j),name in roots.items():walk(name,X[i],X[i+1],X[j],X[j+1],0)
print('least integer slack and rectangle, chord lower and cost',margin)
assert margin[0]<margin[2]   # Keeping this same proof tree but decreasing ppm by one fails.
print('14 intervals and triangle match. roots',len(roots),'DAG',len(nodes),'tree',sum(count.values()),dict(count),'depth',depth,'intermediate vertices',dict(paths))
