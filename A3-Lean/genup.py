from math import factorial as fac
from pathlib import Path
from functools import cache
from itertools import combinations,product
import json
o=json.load(open('cut1.json'))
X=o['cuts']; f=[14 if i>=10 and t==0 else t for i,t in enumerate(o['fans'])]
M=X[-1]; rate=o['ppm']; S=4500000000
F=[(i,i+1,h) for i,h in enumerate(f)]+[(a,a,b) for a,b in combinations(o['triangle'],2)]+[(0,0,14)]
D=fac(21)*10**410
co=[fac(21)//fac(j)*10**(20*(21-j)) for j in range(22)]
@cache
def sc(t):
 z=31415926536*t
 p=sum(co[j]*z**j for j in range(1,21,4));n=sum(co[j]*z**j for j in range(3,21,4))
 return max(0,p//D-n//D-2),max(0,(p+z**21)//D+2-n//D)
def arc(t):return 31415926536*t//M+1
def linked(a,b):return any(l<=a<=r and h==b for l,r,h in F)
def edge(a,b):
 t=abs(X[a]-X[b])
 return (sc(t)[1] if linked(a,b) or linked(b,a) else arc(t))+8
U=range(15)
H={(i,j):(edge(i,j),[]) for i,j in product(U,U)}
for k,i,j in product(U,U,U):
 a,v=H[i,k];b,w=H[k,j]
 if a+b<H[i,j][0]:H[i,j]=a+b,v+[X[k]]+w
def ports(i,a,b):
 h=f[i]
 return [(i,arc(b-X[i])+8),(i+1,arc(X[i+1]-a)+8),(h,sc(max(X[h]-a,b-X[h]))[1]+8)]
def build(i,j):
 nodes={};size=0
 def node(s):
  if s not in nodes:nodes[s]=f'z{i}_{j}_{len(nodes)}'
  return nodes[s]
 def rec(a,b,c,d):
  nonlocal size
  size+=1
  if d-a<=S or b+M<=c+S:return node('.near')
  bound=rate*min(sc(c-b)[0],sc(d-a)[0])
  z,k,l,ps=min((u+v+H[x,y][0],k,l,H[x,y][1]) for k,(x,u) in enumerate(ports(i,a,b)) for l,(y,v) in enumerate(ports(j,c,d)))
  if 10**6*z<=bound:return node(f'.run {k} {l} {ps}')
  assert max(b-a,d-c)>1
  if b-a>=d-c:
   m=(a+b)//2
   return node(f'.hor {rec(a,m,c,d)} {rec(m,b,c,d)}')
  m=(c+d)//2
  return node(f'.ver {rec(a,b,c,m)} {rec(a,b,m,d)}')
 root=rec(X[i],X[i+1],X[j],X[j+1])
 s=''.join(f'def {v} : Tree := {k}\n' for k,v in nodes.items())
 return size,len(nodes),s+f'theorem ok{i}_{j} : covers layout fan{i} fan{j} {root} {X[i]} {X[i+1]} {X[j]} {X[j+1]} = true := by decide +kernel\n'
pre='namespace A3.U\nset_option maxHeartbeats 50000000\n'
def save(n,s):Path(n+'.lean').write_text(s+'end A3.U\n',encoding='utf8')
names=[f'fan{i}' for i in range(len(F))]
s=''.join(f'def fan{i} : Fan := ⟨⟨{X[a]},{X[b]}⟩,{X[h]}⟩\n' for i,(a,b,h) in enumerate(F))
s+='def layout : List Fan := ['+', '.join(names)+']\n'
s+='theorem tidy : clean layout = true := by decide +kernel\n'
for i in range(14):s+=f'theorem fit{i} : good fan{i} = true := by decide +kernel\ntheorem mem{i} : fan{i} ∈ layout := by simp [layout]\n'
save('Network','import Boxes\n'+pre+s)
jobs=sorted((build(i,j) for i,j in combinations(range(14),2)),reverse=True)
print('tree',sum(z for z,n,s in jobs),'DAG',sum(n for z,n,s in jobs),'largest',[(z,n) for z,n,s in jobs[:8]])
for k in range(6):
 save('Cover'+str(k),'import Network\n'+pre+''.join(s for z,n,s in jobs[k::6]))
s='import SoundBox\n'+''.join(f'import Cover{i}\n' for i in range(6))+pre
s+="""
theorem away {x y : ℝ} {a b : ℕ} (h : Far x y) (l : u a ≤ x) (r : b ≤ a + short) : u b ≤ y := by
  have e := u_le.mpr r
  rw [u_add] at e
  linarith only [h.1,l,e]

"""
for i in range(14):
 s+=f'''theorem row{i} (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u {X[i]} ≤ x) (r : x ≤ u {X[i+1]}) (t : y ≤ u {M}) :
    R n layout x y (upper*ch (y-x)) := by
  have c{i+1} : u {X[i+1]} ≤ y := away h l (by decide)
'''
 if i==13:
  s=s[:s.index('theorem row13 ')]+s[s.index('theorem row13 '):].replace('(hn :','(_hn :').replace('(r :','(_r :')
  s+='  have p := h.1\n  norm_num [u,short] at l t p\n  linarith\n'
 for j in range(i+1,14):
  term=f'(rootBox mem{i} mem{j} fit{i} fit{j} (by decide) ok{i}_{j}) n hn x y h l r c{j}'
  if j==13:s+=f'  exact {term} t\n'
  else:s+=f'  rcases le_total y (u {X[j+1]}) with b|c{j+1}\n  · exact {term} b\n'
s+=f'''theorem farOK (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : 0 ≤ x) (r : x ≤ 1) (t : y ≤ 1) : R n layout x y (upper*ch (y-x)) := by
  have c0 : u 0 ≤ x := by simpa
  rw [← um] at t r
'''
for i in range(13):
 s+=f'  rcases le_total x (u {X[i+1]}) with b|c{i+1}\n  · exact row{i} n hn x y h c{i} b t\n'
s+='  exact row13 n hn x y h c13 r t\n#print axioms farOK\n'
save('Whole',s)
