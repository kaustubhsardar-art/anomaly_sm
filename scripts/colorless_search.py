import itertools
from fractions import Fraction as F
res=[]
R=range(-12,13)
for nd in (2,4,6):
  for D in itertools.combinations_with_replacement([y for y in R if y!=0],nd):
    if sum(D)!=0 or any(-y in D for y in D): continue
    for h in range(1,13):
      S=[-(y+h) for y in D]+[-(y-h) for y in D]
      if 0 in S or any(-s in S for s in S): continue
      if 2*sum(y**3 for y in D)+sum(s**3 for s in S)!=0: continue
      if 2*sum(D)+sum(S)!=0: continue
      res.append((D,h,tuple(sorted(S))))
print(len(res),res[:5])
two=[r for r in res if len(r[0])==2]
print("2 doublets:",len(two))
best=min(res,key=lambda r:max(map(abs,r[0]+r[2])))
print("smallest charges:",best)
