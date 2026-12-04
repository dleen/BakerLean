"""Feasibility check for the n-log Kummer-descent scheme (notes/multilog-blueprint.md).

Scheme (T0 = 1, Kummer p = 2 descent all the way down):
  P_0 = sum_{t in box(T)} c_t Y^t, Siegel: G_sigma(P_0; s) = 0 for s odd < 2S, |sigma| < K0.
  Stage i: vanishing at odd s (order K_i) -> vanishing at s/2 (order K_i - m_i)
           -> Kummer split -> chunk P_{i+1} (box halved) vanishing at odd s, order K_{i+1}.
  After I stages (2^I >= max T_j) the chunk is a nonzero constant: contradiction.
Conditions (log scale, E = 15e so that the Schwarz factor is e^{-N}):
  (C1) L >= 2 binom(K0+n-2, n-1) S                      (Siegel, L = prod T_j)
  (C2) m_i S >= (2^n+1) log Xi + 30e S (Th_i+1) + 3 2^n S Th_i + log 4
  (C3) K0 >= 1 + sum m_i
  (C5) U >= max_i [log A1_i + V + log Xi + S Th + log(S T) + 1 + 2^n (log Xi + 3 S Th) + log 4]
with log C_P = log L + K0 W + 2 S Th, log Xi = log L + log C_P + K0 W, W = log(2 B Tmax),
log A1_i = log(2 N_i m_i) + N_i log(60 S), N_i = m_i S.
"""
import math, sys

E1 = 30 * math.e

def check(n, a, B, Tstar):
    T = [max(1, math.ceil(Tstar / aj)) for aj in a]
    L = math.prod(T)
    Tmax = max(T)
    Th = sum(Tj * aj for Tj, aj in zip(T, a))
    W = math.log(2 * B * Tmax)
    I = max(1, math.ceil(math.log2(Tmax)))
    V = sum(a)
    Th_i = [sum(math.ceil(Tj / 2 ** i) * aj for Tj, aj in zip(T, a)) for i in range(I)]
    best = None
    for Sfac in [1.5, 2, 3, 4, 6, 8, 12, 16]:
        S = math.ceil(Sfac * 2 * I * (2 ** n + 1) * W) + 1
        # fixed point for K0
        K0 = 1
        for _ in range(200):
            logCP = math.log(L) + K0 * W + 2 * S * Th
            logXi = math.log(L) + logCP + K0 * W
            ms = [math.ceil(((2 ** n + 1) * logXi + E1 * S * (th + 1) + 3 * 2 ** n * S * th
                             + math.log(4)) / S) for th in Th_i]
            newK0 = 1 + sum(ms)
            if newK0 == K0:
                break
            K0 = newK0
        else:
            continue
        eqs = math.comb(K0 + n - 2, n - 1) * S
        if L < 2 * eqs:
            continue
        U = max(math.log(2 * m * S * m) + m * S * math.log(60 * S) + V + logXi + S * Th
                + math.log(S * Tmax) + 1 + 2 ** n * (logXi + 3 * S * Th) + math.log(4)
                for m in ms)
        if best is None or U < best[0]:
            best = (U, dict(S=S, K0=K0, I=I, L=L, Th=Th, W=W, ms=ms[:3]))
    return best

def search(n, a, B):
    lo, hi = 1.0, 2.0
    while check(n, a, B, hi) is None:
        hi *= 1.5
        if hi > 1e60:
            return None
    res = check(n, a, B, hi)
    # crude scan below hi for a smaller U
    bestU = res
    x = hi
    for _ in range(40):
        x /= 1.1
        r = check(n, a, B, x)
        if r is not None and r[0] < bestU[0]:
            bestU = r
    return bestU

if __name__ == "__main__":
    for n in [2, 3, 4, 5]:
        for B in [1e3, 1e10, 1e30]:
            a = [max(1.0, math.log(p)) for p in [2, 3, 5, 7, 11, 13][:n]]
            res = search(n, a, B)
            if res is None:
                print(n, B, "infeasible")
                continue
            U, info = res
            pa = math.prod(a)
            lb = math.log(B)
            print(f"n={n} B=1e{round(math.log10(B))} U={U:.3e}  U/(prod a * logB^2)={U/(pa*lb*lb):.3e}  "
                  f"S={info['S']} K0={info['K0']} I={info['I']} L={info['L']:.2e}")
