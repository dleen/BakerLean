# Check that the hypotheses of Multi.main_param can be met, and compute the resulting bound.
import math
def best(Ns, B):
    n = len(Ns); a = [math.log(x) for x in Ns]
    bestv = None
    for X in [10**(k/6) for k in range(6, 150)]:
        T0 = [max(1, math.ceil(X/aj)) for aj in a]
        Tm = max(T0); I = max(1, math.ceil(math.log2(Tm)))
        V = math.prod(T0); logV = sum(math.log(t) for t in T0)
        P = 2*B*Tm; L = sum(t*aj for t, aj in zip(T0, a))
        for S in sorted(set(int(1.12**k) for k in range(1, 130))):
            R = 25*S
            # smallest m making hi true, given K0 = I*m + 1
            g = math.log(3*S/(R-2*S+1))            # negative
            def hi_ok(m):
                K0 = I*m+1
                logC = logV + K0*math.log(P) + 2*S*L
                logW = logV + logC + K0*math.log(P)
                lhs = m*S*g + logW + R*(L+1) + (2**n-1)*(logW + S*L)
                return lhs <= -math.log(2), logW, K0
            lo, hi = 1, 10**16
            if not hi_ok(hi)[0]: continue
            while lo < hi:
                mid = (lo+hi)//2
                if hi_ok(mid)[0]: hi = mid
                else: lo = mid+1
            m = lo; ok, logW, K0 = hi_ok(m)
            if 2*K0**(n-1)*S > V: continue        # Siegel count
            logQ = math.log(3*S*m*m) + m*S*math.log(3*S*(R+2*S))
            # hii fails  <=>  delta >= delta_max (assume 2 S delta <= 1)
            logdmax = -math.log(2) - (logW + L + 1 + 2*S*L + math.log(2*S) + 1
                                      + (2**n-1)*(logW + S*L) + logQ)
            loglam = logdmax - math.log(T0[-1])   # |Lambda| > exp(loglam)
            if bestv is None or loglam > bestv[0]:
                bestv = (loglam, X, S, m, I, K0, T0)
    return bestv
for Ns, B in [((2,3), 10**3), ((2,3), 10**6), ((2,3,5), 10**6)]:
    r = best(Ns, B)
    if r: print(Ns, "B=%g" % B, "log|Lambda| >= %.4g" % r[0], "X=%.3g S=%d m=%d I=%d K0=%d T0=%s" % r[1:])
    else: print(Ns, B, "no parameters found")
