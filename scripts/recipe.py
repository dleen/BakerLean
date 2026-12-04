# Constant of linearForm_lower_bound_recipe (Recipe.lean): -log|Λ| <= 2KL + log(2(L-1)S) - log b2
import math
def best(b, D=1, lam1=math.log(2), h1=math.log(2), h2=math.log(3)):
    res=None
    for L in range(2,4000):
        for K in sorted(set(int(L*1.05**j) for j in range(0,200))):
            if K<1: continue
            # R2*S2 > (K-1)L, balance R2*h1 ~ S2*h2 ; R1*S1 >= L
            S1=max(1,int(math.isqrt(L))); R1=-(-L//S1)
            best_s=None
            target=(K-1)*L+1
            S2g=max(1,int(math.sqrt(target*h1/h2)))
            for S2 in range(max(1,S2g-3),S2g+4):
                R2=-(-target//S2)
                if R2>b: continue
                Ra=R1+R2-2; Sa=S1+S2-2
                X=max(Ra*b+Sa*b,K,1)
                if 2*(3+D*math.log(X))>L: continue
                if Ra*h1+Sa*h2>K/4: continue
                if math.exp(2)*lam1*X/b>K/2: continue
                if 2+D*math.log(K*L)>=K*L/4: continue
                v=2*K*L+math.log(2*(L-1)*Sa)-math.log(b)
                if best_s is None or v<best_s[0]: best_s=(v,K,L,R2,S2)
            if best_s and (res is None or best_s[0]<res[0]): res=best_s
            if best_s: break
    return res
for D in (1,2):
  for b in (10**6,10**12,10**24,10**48):
    r=best(b,D); lb=math.log(b)
    print(D,b,r and (round(r[0]),r[1:],'C=%.0f'%(r[0]/(lb**2*math.log(2)*math.log(3)))))
