# Coloured chiral theories: SU(3) reps 1,3,3b (c=0,1,-1) x SU(2) reps 1,2,3 x U(1) with y in [-8,8].
# Keeps anomaly-free (grav, Y^3, SU(2)^2 Y, SU(3)^3, SU(3)^2 Y), Witten-even, chiral theories where
# every field has a Yukawa partner with one Higgs (any |y_H| from 1 to 8). Prints all with < 16 states.
# Result (v37): none below 15; at 15 only the Standard Model one generation, up to sign and conjugation.
T2={1:0,2:1,3:4}
F=[(c,d,y) for c in (0,1,-1) for d in (1,2,3) for y in range(-8,9) if (y+d-1)%2==0 and not(c==0 and d!=2 and y==0)]
nc=lambda c:3 if c else 1
F.sort(key=lambda f:nc(f[0])*f[1])
res=[]
def ok(S):
  if not any(c for c,_,_ in S): return False
  if any((-c,d,-y) in S for c,d,y in S): return False
  if sum(nc(c)*d for c,d,_ in S if d==2)%2: return False
  if sum(c*d for c,d,_ in S): return False
  for e in (1,3):
    if sum(nc(c)*d*y**e for c,d,y in S): return False
  if sum(nc(c)*T2[d]*y for c,d,y in S): return False
  if sum(d*y for c,d,y in S if c): return False
  if not any(all(any(((a[0]==0 and b[0]==0) or a[0]==-b[0]!=0) and (a[1],b[1]) in ((1,2),(2,1),(2,3),(3,2)) and abs(a[2]+b[2])==h for b in S) for a in S) for h in range(1,9)): return False
  return True
def rec(i,S,n):
  if S and ok(S): res.append((n,tuple(S)))
  for j in range(i,len(F)):
    m=nc(F[j][0])*F[j][1]
    if n+m>=16: continue
    S.append(F[j]); rec(j,S,n+m); S.pop()
rec(0,[],0); res.sort(); print(len(res), res[:5])
