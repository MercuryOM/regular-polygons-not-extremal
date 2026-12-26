"""Optional discovery trace to certificate. Requires GNU C++20, never used by audit.py."""
from pathlib import Path
from math import isqrt
from itertools import combinations
import subprocess as sp, tempfile, os
root=Path(__file__).resolve().parent
os.chdir(root)
P=[tuple(map(int,s.split(','))) for s in open('Z.csv')]
E=list(combinations(range(len(P)),2))
def turn(i,j,k):
 a,b=P[i];c,d=P[j];x,y=P[k]
 return (c-a)*(y-b)-(x-a)*(d-b)
def cross(i,j,k,l):return turn(i,j,k)*turn(i,j,l)<0 and turn(k,l,i)*turn(k,l,j)<0
with tempfile.TemporaryDirectory(dir=root) as tmp:
 env=os.environ.copy();env.update(TEMP=tmp,TMP=tmp,TMPDIR=tmp)
 exe=Path(tmp)/'discover.exe'
 sp.run(['g++','-std=c++20','-O3','reduce.cpp','-o',exe],check=True,env=env)
 rows=[]
 for i,j in E:
  w=isqrt(sum((x-y)**2 for x,y in zip(P[i],P[j])))
  t=(w+1)*144532592241//100000000000+1
  q=''.join('1' if cross(i,j,k,l) else '0' for k,l in reversed(E))
  rows.append(f'{i} {j} {w} {t} {q}')
 feed='\n'.join(rows)+'\n'+Path('trace.txt').read_text(encoding='ascii')
 z=sp.run([exe],input=feed,text=True,stdout=sp.PIPE,check=True,env=env)
 if z.stdout.split()!=Path('witness.txt').read_text(encoding='ascii').split():raise RuntimeError('mismatch')
 print('Discovery agrees with witness.txt token for token.')
