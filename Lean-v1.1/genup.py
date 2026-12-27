"""Generate table applications. Every check of a plan and every missing case is proved in Lean."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
M=10**10
X=[x*100000 for x in (0,4224,7652,18932,19815,32055,38118,56336,63606,67445,80144,88191,100000)]
H=[0,4,3,4,0,6,6,8,8,12,10,12]
def out(name,s): Path(name+'.lean').write_text(s+'end\nend A3.U\n',encoding='utf8')
head='namespace A3.U\nnoncomputable section\nset_option maxHeartbeats 12000000\n'
var='variable {n : ℕ} [NeZero n] {x y : ℝ}\n'
idx=range(12)
s='import Half\n'+head
for i,h in enumerate(H):
 s+=f'def fan{i} : Fan := ⟨⟨{X[i]},{X[i+1]}⟩,{X[h]}⟩\n'
for i,(a,b) in enumerate([(0,6),(0,8),(6,8)],12):
 s+=f'def fan{i} : Fan := ⟨⟨{X[a]},{X[a]}⟩,{X[b]}⟩\n'
s+='def sectors := ['+', '.join(f'fan{i}' for i in idx)+']\n'
s+='def layout := sectors ++ [fan12,fan13,fan14]\ntheorem tidy : clean layout = true := by decide +kernel\n'
s+='''
theorem locate {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : ∃ f ∈ sectors, Zone f x := by
  have h0 : u fan0.s.l ≤ x := by change u 0 ≤ x;simpa using a
'''
for i in idx:
 if i!=11:
  s+=f'  rcases le_total x (u fan{i}.s.r) with h|h{i+1}\n  · exact ⟨fan{i},by simp [sectors],h{i},h⟩\n'
 else:s+='  exact ⟨fan11,by simp [sectors],h11,by change x ≤ u M;simpa using b⟩\n'
s+=var+'''
theorem skipPair {f g : Fan} (z : Query n layout f g x y)
    (h : g.s.r ≤ f.s.l+short ∨ M+f.s.r ≤ g.s.l+short) : GoalR n layout x y := by
  have a := z.zx
  have b := z.zy
  have c := z.far
  unfold Zone at a b
  unfold Far at c
  rcases h with h|h
  · have e := u_le.mpr h
    rw [u_add] at e
    exfalso;linarith
  have e := u_le.mpr h
  rw [u_add,u_add,um] at e
  exfalso;linarith
'''
out('Network',s)
def edge(i,j):return tuple(sorted((i,j)))
chords={(0,6),(0,8),(6,8)}|{edge(k,h) for i,h in enumerate(H) for k in (i,i+1) if k!=h}
def code(i,a,c):
 if c=='L':return i,0
 if c=='R':return i+1,M
 h=H[i]
 return h,(a-X[h] if h<=i else M-(X[h]-a))
def plan(i,j,a,b,route):
 h,I=code(i,a,route[0]);k,J=code(j,b,route[1])
 seq=[int(c,12) for c in route[2:]]
 assert (h%12,k%12)==(seq[0],seq[-1])
 ps=[h]
 for t,w in zip(seq,seq[1:]):
  d,e=(12 if t==0 and w>=9 else t),(12 if w==0 and t>=9 else w)
  if ps[-1]!=d:ps.append(d)
  assert edge(d,e) in chords or edge(d,e) in [(1,2),(4,5),(9,10)]
  ps.append(e)
 if ps[-1]!=k:ps.append(k)
 assert len(ps)<=6
 return I,J,'⟨'+str('LRF'.index(route[0]))+','+str('LRF'.index(route[1]))+','+str([X[t] for t in ps[1:-1]])+'⟩',ps
rows={};used=set();calls=groups=0
report=[]
for row in Path('circle.txt').read_text().splitlines():
 label,x,d,L,R=row.split()
 i,j=map(lambda c:int(c,12),label)
 a=int(Q(x)*100000);b=a+int(d)*100000
 s=f'theorem row{i}_{j} (z : Query n layout fan{i} fan{j} x y) : GoalR n layout x y := by\n'
 s+=f'  have fa : Fits fan{i} {a} := by decide +kernel\n  have gb : Fits fan{j} {b} := by decide +kernel\n  have ab : {a} ≤ {b} := by decide\n'
 if '-' not in (L,R):s+=f'  rcases le_total 0 ((x-u {a})-(y-u {b})) with h|h\n'
 else:
  bound='z.zx.2, z.zy.1' if L=='-' else 'z.zx.1, z.zy.2'
  rel='≤' if L=='-' else '≥'
  s+=f'  have h : (x-u {a})-(y-u {b}) {rel} 0 := by\n    have p := {bound.split(", ")[0]}\n    have q := {bound.split(", ")[1]}\n    norm_num [fan{i},fan{j},u] at p q ⊢\n    linarith\n'
 for left,part in [(True,L),(False,R)]:
  if part=='-':continue
  groups+=1
  ways=[]
  for w in part.split(','):
   calls+=1;used.add((label,w))
   I,J,p,nodes=plan(i,j,a,b,w)
   report.append(f'{label} {x} {d} {"≤" if left else "≥"} {w} {nodes} {I} {J}')
   ways.append((I,J,p))
  plus=next(p for I,J,p in ways if I+J>=M)
  minus=next(p for I,J,p in ways if I+J<=M)
  axis=next(t for t in (True,False) if len({(J if t else I) for I,J,p in ways})==1 and all((3*q<=M if left else 3*q>=2*M) for I,J,p in ways for q in [J if t else M-I]))
  s+=('  · ' if '-' not in (L,R) else '  ')+f'exact half_ok z fa gb ab {str(left).lower()} {str(axis).lower()} {plus} {minus} (by decide +kernel) h\n'
 assert (i,j) not in rows
 rows[i,j]=s
assert (len(rows),groups,calls,len(used))==(18,30,41,37)
Path('routes.txt').write_text('\n'.join(report)+'\n',encoding='utf8')
out('Rows','import Network\n'+head+var+''.join(rows.values()))
s='import Rows\n'+head+var
s+='''
theorem farOK (ex : angle n x = x) (ey : angle n y = y)
    (far : Far x y) (hx : 0 ≤ x) (ax : x ≤ 1) (ay : y ≤ 1) : GoalR n layout x y := by
  obtain ⟨f,m,l⟩ := locate hx ax
  obtain ⟨g,k,r⟩ := locate (show 0 ≤ y by linarith [far.1,u_nn short]) ay
  have z : Query n layout f g x y :=
    ⟨List.mem_append_left _ m,List.mem_append_left _ k,l,r,ex,ey,far⟩
  simp only [sectors,List.mem_cons,List.not_mem_nil,or_false] at m k
  rcases m with '''+'|'.join(['rfl']*12)+'\n'
for i in idx:
 s+='  · rcases k with '+'|'.join(['rfl']*12)+'\n'
 for j in idx:
  s+='    · exact '+(f'row{i}_{j} z' if (i,j) in rows else 'skipPair z (by decide +kernel)')+'\n'
out('Whole',s)
print('rows, groups, occurrences, distinct',len(rows),groups,calls,len(used))

