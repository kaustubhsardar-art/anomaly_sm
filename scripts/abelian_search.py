import itertools
R=range(-4,5)
Q=[(a,b) for a in R for b in R if (a,b)!=(0,0)]
found=[]
for npair in (1,2,3,4):
  for h in [(a,b) for a in range(0,4) for b in range(-3,4) if (a,b)!=(0,0)]:
    for P in itertools.combinations_with_replacement(Q,npair):
      F=[]
      for q in P: F+= [q,(-q[0]-h[0],-q[1]-h[1])]
      if any((-x[0],-x[1]) in F for x in F): continue   # vectorlike or zero
      sa=sum(x[0] for x in F); sb=sum(x[1] for x in F)
      if sa or sb: continue
      if sum(x[0]**3 for x in F) or sum(x[1]**3 for x in F): continue
      if sum(x[0]**2*x[1] for x in F) or sum(x[0]*x[1]**2 for x in F): continue
      found.append((len(F),h,F)); break
    if found: break
  if found: break
print(found[:3])
