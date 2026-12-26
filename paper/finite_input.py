"""Preprocess every layout and generate rigorous sine table used by finite.cpp."""
from continuous import base,M,K,topology,need,trig,arc,load
from collections import Counter
from array import array
import sys
def records(file):
    return [list(map(int,line.split())) for line in (base/'input'/file).read_text('ascii').splitlines()]
ls=records('layouts.txt')
need(ls[0]==[6] and len(ls)==19)
shapes=[]
for i in range(6):
    (m,a,b),X,F=ls[3*i+1:3*i+4]
    T=[0,a,b]
    need(3<=m<=22 and len(F)==m and len(X)==m+1 and X[0]==0 and X[-1]==M)
    need(all(u<v for u,v in zip(X,X[1:])))
    edges=sorted(topology(F,T))
    shapes.append((X,F,T,edges))
    print('layout',i,'m',m,'chords',len(edges))
o=load('circle')
need(shapes[0][:3]==(o['cuts'],o['fans'],o['triangle']))
raw=records('exceptions-all.txt')
need(raw[0]==[3732] and len(raw)==3733)
over={}
for n,k,*X in raw[1:]:
    need(3<=n<=714285 and n not in over and 0<=k<6 and len(X)==len(shapes[k][0]))
    need(X[0]==0 and X[-1]==n and all(a<=b for a,b in zip(X,X[1:])))
    over[n]=(k,X)
print('overrides',len(over),Counter(k for k,X in over.values()),'extremes',min(over),max(over))
# Each sector's image includes both endpoints, including sectors of width zero.
with open('finite.in','w',encoding='ascii') as out:
    for X,F,T,E in shapes:
        print(len(F),len(E),*F,*X,*(u for edge in E for u in edge),file=out)
    for n in sorted(over):
        k,X=over[n]
        print(n,k,*X,file=out)
# grid step 10^-6 turn. Store floor of lower bound in units 10^-12.
need(K==10**18 and M==10**10 and 10**6*(trig(45*M//100)[0])*14451 > 10**6*arc(45*M//100)*10000)
tab=array('q')
maxspread=0
for j in range(500001):
    l,h=trig(j*10000)
    maxspread=max(maxspread,h-l)
    val=l//10**6
    need(val*10**6<=l<=h<=(val+2)*10**6)
    tab.append(val)
    if j%50000==0:trig.cache_clear()
need(sys.byteorder=='little' and tab.itemsize==8)
print('sine LUT entries',len(tab),'max width (1e-18)',maxspread)
with open('sines.bin','wb') as out:tab.tofile(out)
