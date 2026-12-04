import math, itertools
lg=math.lgamma
def lhs(K,L,R,S,b1,b2,lam1,h1,h2,c,D=1,m0=1):
    # R=R1+R2-1, S=S1+S2-1 ; X=(R-1)b2+(S-1)b1 ; rho=c*X ; logs
    X=(R-1)*b2+(S-1)*b1; rho=c*X; nu=K*L
    C0=lg(nu+1)+sum(L*(k*math.log(rho+k)-lg(k+1)) for k in range(K))+K*sum(l for l in range(L))*lam1*rho/b2
    t_an=nu*math.log(2)+C0-(nu*(nu-1)//2)*math.log(c)
    A=sum(L*(0.5*math.log(nu)+k*math.log(X)-lg(k+1)) for k in range(K))
    H=(L-1)*nu*((R-1)*h1+(S-1)*h2)   # log H = D h ; D=1
    return m0*t_an+(D-m0)*A+H, nu*math.log(c)
def best(b, lam1=math.log(2), h1=math.log(2), h2=math.log(3)):
    b1=b2=b  # (b1 ~ b2 ~ b)
    res=None
    for L in range(2,80,2):
      for K in [int(x) for x in [L*q for q in (1,2,3,5,8,12,20,30,50)]]:
        for c in (2,3,5,8,15,30,60):
          # choose R,S with R1*S1>=L, R2*S2>(K-1)L, R2<=b
          for ratio in (0.5,0.7,1,1.4,2):
            S2=max(1,int(math.sqrt(((K-1)*L+1)/ratio)))
            R2=(K-1)*L//S2+1
            if R2>b: continue
            S1=max(1,int(math.sqrt(L))); R1=-(-L//S1)
            R=R1+R2-1;S=S1+S2-1
            v,gain=lhs(K,L,R,S,b,b,lam1,h1,h2,c)
            if v<0:
              bound=gain+math.log(2)+math.log((L-1)*(S-1)) - math.log(b)  # -log|Λ| <= this
              if res is None or bound<res[0]: res=(bound,K,L,R,S,c)
    return res
for b in (10**3,10**6,10**12,10**24):
    r=best(b)
    lb=math.log(b)
    print(b, r and (round(r[0],1), r[1:], 'C=%.1f'%(r[0]/((lb)**2*math.log(2)*math.log(3)))))
