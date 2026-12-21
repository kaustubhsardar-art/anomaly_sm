# Colourless SU(2) x U(1): singlets (dim 1), doublets (2), triplets (3); y = 2Y.
# Necessary conditions only: anomalies (grav, Y^3, SU(2)^2 Y), Witten (even doublets),
# chiral (no conjugate pair, no y=0 singlet/triplet), and an electric-charge spectrum that
# can be fully massive (2Q multiset symmetric under sign, zeros even... Majorana allowed for 0).
import itertools
from collections import Counter
T={1:0,2:1,3:4}   # 2*T(r)*... use index ratio: T(2)=1/2,T(3)=2 -> scale x2: 1,4
best=None
fields=[(d,y) for d in (1,2,3) for y in range(-6,7) if not (d!=2 and y==0)]
fields=[f for f in fields if (f[0]==2)==(f[1]%2!=0) or f[0]!=2]  # doublet y odd so Q half-int*2 ok
for k in range(1,8):
  for F in itertools.combinations_with_replacement(fields,k):
    st=sum(d for d,_ in F)
    if st>=15: continue
    if any((d,-y) in F for d,y in F): continue
    if sum(1 for d,_ in F if d==2)%2: continue
    if sum(d*y for d,y in F): continue
    if sum(d*y**3 for d,y in F): continue
    if sum(T[d]*y for d,y in F): continue
    if not any(d>1 for d,_ in F): continue
    Q=Counter()
    for d,y in F:
      for t in range(-(d-1),d,2): Q[t+y]+=1
    if all(Q[q]==Q[-q] for q in Q):
      if best is None or st<best[0]: best=(st,F)
print(best)
