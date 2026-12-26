from pathlib import Path
from math import isqrt
from itertools import combinations
P=[tuple(map(int,s.split(','))) for s in open('Z.csv')]
E=list(combinations(range(36),2))
pack=lambda row:sum(v<<(54*i) for i,v in enumerate(row))
X,Y=[pack([p[j]+1500000000000000 for p in P]) for j in (0,1)]
w=[pack([isqrt(sum((a-b)**2 for a,b in zip(p,q))) for q in P]) for p in P]
def fn(i,j):
 if j==i+1:return str(w[i])
 k=(i+j)//2
 return f'(if i < {k} then {fn(i,k)} else {fn(k,j)})'
pre='namespace A3.L\nset_option maxHeartbeats 20000000\n'
def save(n,s):Path(n+'.lean').write_text(s+'end A3.L\n',encoding='utf8')
save('Sites','import LowCheck\n'+pre+f'def X : ℕ := {X}\ndef Y : ℕ := {Y}\ndef W (i j : ℕ) := dig {fn(0,36)} j\n')
q={};c={};leaves={};steps={}
def m(x):return sum(1<<(36*i+j) for f,(i,j) in enumerate(E) if x>>f&1)
for line in open('witness.txt'):
 i,e,l,r,v,*p=line.split()
 i,e,l,r=map(int,(i,e,l,r));q[i]=int(v,2)
 if l<0:leaves[i]=(e,pack(list(map(int,p))))
 else:
  c[e]=c.get(e,0)|(q[l]&~q[i])
  steps[i]=(e,l,r)
def leaf(i):
 e,p=leaves[i];a,b=E[e]
 return f'theorem l{i} : cert W {a} {b} {p} {m(q[i])} = true := by decide +kernel\n'
def cut(e):
 a,b=E[e]
 return f'theorem c{e} : checked X Y {a} {b} {m(c[e])} = true := by decide +kernel\n'
save('Generic','import Sites\n'+pre+'theorem size_ok : sizes X Y W = true := by decide +kernel\ntheorem gen_ok : generic X Y = true := by decide +kernel\n')
s=[leaf(i) for i in leaves]+[cut(e) for e in c]
for k in range(6):save('Bits'+str(k),'import Sites\n'+pre+''.join(s[k::6]))
body='import Lower\n'+''.join(f'import Bits{j}\n' for j in range(6))+pre+'set_option exponentiation.threshold 2000\n'
for i in q:
 if i in leaves:
  e,p=leaves[i];a,b=E[e]
  term=f'fromCert {a} {b} (by decide) {p} l{i}'
 else:
  e,l,r=steps[i];a,b=E[e]
  term=f'combine {a} {b} c{e} n{l} n{r} rfl rfl'
 body+=f'theorem n{i} : Need {m(q[i])} := {term}\n'
save('Exclusion',body+f'theorem impossible : ¬ Attains Z lo := exclude n{i}\n#print axioms impossible\n')
