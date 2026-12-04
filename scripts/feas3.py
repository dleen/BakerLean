# Simplified hparam (no factorials): see Simple.lean
import math
def lhs(K,L,R,S,b1,b2,lam1,h1,h2,c,D=1,m0=1):
    X=(R-1)*b2+(S-1)*b1; rho=c*X; nu=K*L
    T=nu*math.log(2)+nu*math.log(nu)+L*K*(K-1)/2*math.log(rho+K)+K*L*(L-1)/2*lam1*rho/b2-nu*(nu-1)/2*math.log(c)
    A=nu/2*math.log(nu)+L*K*(K-1)/2*math.log(X)
    H=(L-1)*nu*((R-1)*h1+(S-1)*h2)
    return m0*T+(D-m0)*A+H, nu*math.log(c)
def evalp(b,K,L,c,ratio,lam1=math.log(2),h1=math.log(2),h2=math.log(3),D=1):
    S2=max(1,int(math.sqrt(((K-1)*L+1)/ratio))); R2=(K-1)*L//S2+1
    if R2>b: return None
    S1=max(1,int(math.sqrt(L))); R1=-(-L//S1)
    R=R1+R2-1;S=S1+S2-1
    v,gain=lhs(K,L,R,S,b,b,lam1,h1,h2,c,D)
    if v>=0: return None
    return gain+math.log(2)+math.log((L-1)*(S-1))-math.log(b)
def best(b,D=1):
    res=None
    for L in [int(1.2**i) for i in range(4,40)]:
      for K in sorted(set(int(L*1.3**j) for j in range(0,40))):
        if K*L>1e6: continue
        for c in (2,3,5,8,12,20,40):
          for ratio in (0.3,1,3):
            r=evalp(b,K,L,c,ratio,D=D)
            if r is not None and (res is None or r<res[0]): res=(r,K,L,c,ratio)
    return res
for D in (1,2):
  for b in (10**6,10**12,10**24,10**48):
    r=best(b,D); lb=math.log(b)
    print(D,b, r and (round(r[0],1), r[1:], 'C=%.1f'%(r[0]/(lb**2*math.log(2)*math.log(3)))))
