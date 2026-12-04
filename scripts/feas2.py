import math
from feas import lhs
def evalp(b,K,L,c,ratio,lam1=math.log(2),h1=math.log(2),h2=math.log(3)):
    S2=max(1,int(math.sqrt(((K-1)*L+1)/ratio))); R2=(K-1)*L//S2+1
    if R2>b: return None
    S1=max(1,int(math.sqrt(L))); R1=-(-L//S1)
    R=R1+R2-1;S=S1+S2-1
    v,gain=lhs(K,L,R,S,b,b,lam1,h1,h2,c)
    if v>=0: return None
    return gain+math.log(2)+math.log((L-1)*(S-1))-math.log(b)
def best(b):
    res=None
    for L in [int(1.3**i) for i in range(3,25)]:
      for K in sorted(set(int(L*1.5**j) for j in range(0,25))):
        if K*L>2e5: continue
        for c in (1.5,2,3,5,8,15):
          for ratio in (0.3,1,3):
            r=evalp(b,K,L,c,ratio)
            if r is not None and (res is None or r<res[0]): res=(r,K,L,c,ratio)
    return res
for b in (10**3,10**6,10**12,10**24):
    r=best(b); lb=math.log(b)
    print(b, r and (round(r[0],1), r[1:], 'C=%.1f'%(r[0]/(lb**2*math.log(2)*math.log(3)))))
