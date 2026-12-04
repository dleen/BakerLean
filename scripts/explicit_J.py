# Evaluate the bound of Multi.explicit_bound_J: least J, then Xi = xiB d 2^J B (J+2) m S.
import math
def xi(Ns, B):
    n = len(Ns); d = n - 1; a = [math.log(x) for x in Ns]; k = 2**n
    J = 1
    while True:
        lhs = 10*(66*k*n)**d * k * (J+2)**n * (J + math.log(6*B)) * math.prod(a)
        if lhs <= 2**J and all(x <= 2**J for x in a): break
        J += 1
    X = 2.0**J; I = J + 2
    m = math.ceil(64*k*n*X); S = math.ceil(4*k*I*math.log(6*B*X)) + 1
    L = 2*n*X
    w = 2*n*math.log(3*X) + 2*(I*m+1)*math.log(6*B*X) + 2*S*L
    Y = (w + (L+1) + 2*S*L + math.log(2*S) + 2*S + (k-1)*(w+S*L)
         + math.log(3*S*m*m) + m*S*math.log(81*S*S))
    return J, math.log(3*X) + 1 + Y
for Ns, B in [((2,3),1e3), ((2,3),1e6), ((2,3,5),1e6)]:
    J, X = xi(Ns, B); print(Ns, "B=%g" % B, "J=%d" % J, "|Lambda| >= exp(-%.3g)" % X)
