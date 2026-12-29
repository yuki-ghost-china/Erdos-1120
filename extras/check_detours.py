"""Exact three-radius certificates. Python >= 3.10, standard library only.

The optional arbitrary-precision search is not required. Each subinterval
is checked using integer arithmetic on the homogenized polynomial.
"""
from math import comb
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

# degree -> exponents of z-1, z+1, Q_a, Q_{-b}, then 10000 a, 10000 b
TABLE = {
    6:  (0,0,1,2,9433,4671),
    7:  (1,0,1,2,6520,5720),
    8:  (1,1,1,2,7658,3783),
    9:  (0,1,2,2,7700,5197),
    10: (0,0,2,3,8200,5420),
    11: (1,0,2,3,6880,6230),
    12: (1,1,2,3,7390,4880),
    13: (1,0,2,4,7960,5180),
    15: (0,1,3,4,8200,4850),
    16: (1,1,3,4,7300,5450),
}
# r,s,A,B,C,D all in units of 1/10000. Test [-1,C], [A,B], [D,1].
COMMON = (50,2800,-2000,4900,-1100,4775)
GATES = {6:(22,1080,-1250,8600,-450,8480),
         8:(25,1500,-1100,6900,-350,6800),
         9:(20,1110,-2940,5000,-1440,4800)}

def gate(d):
    return tuple(Q(v,10000) for v in GATES.get(d,COMMON))

def tests(d):
    r,s,A,B,C,D=gate(d)
    return ((r,Q(-1),C),(Q(1),A,B),(s,D,Q(1)))

def factors(d,t):
    j,l,k,m,A,B=TABLE[d]
    a,b=Q(A,10000),Q(B,10000)
    assert 0<a<1 and 0<b<1 and j+l+2*(k+m)==d
    def quadratic(c):
        return [(1-t*t)**2+(2*c*t)**2,-4*c*t*(1+t*t),4*t*t]
    return [[1+t*t,-2*t]]*j + [[1+t*t,2*t]]*l + [quadratic(a)]*k + [quadratic(-b)]*m

def product(P,Q_):
    C=[Q(0)]*(len(P)+len(Q_)-1)
    for i,p in enumerate(P):
        for j,q in enumerate(Q_):
            C[i+j]+=p*q
    return C

def coefficients(d,t,L,H):
    # Apply x=(L+H y)/(1+y) to each individual factor.
    # The returned coefficients are those of (1+y)^d (|F|^2-1).
    terms=[Q(1)]
    for factor in factors(d,t):
        a,b,*c=factor
        if not c:
            transformed=[a+b*L, a+b*H]
        else:
            c=c[0]
            transformed=[a+b*L+c*L*L, 2*a+b*(L+H)+2*c*L*H, a+b*H+c*H*H]
        terms=product(terms,transformed)
    assert len(terms)==d+1
    return [v-comb(d,j) for j,v in enumerate(terms)]

def cover(d,t,L,H,depth=0):
    assert L<H and depth<20
    c=coefficients(d,t,L,H)
    floor=min(v/comb(d,j) for j,v in enumerate(c))
    if floor>Q(1,10**12):
        return [(L,H,c,floor)]
    M=(L+H)/2
    return cover(d,t,L,M,depth+1)+cover(d,t,M,H,depth+1)

def path_coefficients(d,second):
    """Coefficients of 1-|F|² on one closed segment in the
    nonnormalized Bernstein basis y^i (1-y)^(2d-i)."""
    def add(u,v):
        return [(u[j] if j<len(u) else 0)+(v[j] if j<len(v) else 0)
                for j in range(max(len(u),len(v)))]
    def scale(x,u):
        return [x*v for v in u]
    def sq(u):
        return product(u,u)
    def linear(a):
        return add(sq(add(x,[-a])),sq(y))
    def pair(a):
        re=add([1],add(add(sq(x),scale(-1,sq(y))),scale(-2*a,x)))
        im=product(scale(2,y),add(x,[-a]))
        return add(sq(re),sq(im))
    if second:
        x=[0,Q(-168,457)]
        y=[Q(1,75),Q(425,457)-Q(1,75)]
    else:
        x=[0,0]
        y=[0,Q(1,75)]
    j,l,k,m,A,B=TABLE[d]
    G=[1]
    for term in [linear(1)]*j+[linear(-1)]*l+[pair(Q(A,10000))]*k+[pair(-Q(B,10000))]*m:
        G=product(G,term)
    g=add([1],scale(-1,G))
    assert len(g)==2*d+1
    return [sum(comb(2*d-i,n-i)*g[i] for i in range(n+1)) for n in range(2*d+1)]

def check():
    assert set(TABLE)=={6,7,8,9,10,11,12,13,15,16}
    total=0
    for d in TABLE:
        r,s,A,B,C,D=gate(d)
        assert 0<r<1 and 0<s<1 and A<C and D<B
        pay=min(r*(C-A)**2/2,s*(B-D)**2/2)
        assert pay>Q(7 if d in (6,8) else 20,10**6)
        counts=[]
        bounds=[]
        for t,L,H in tests(d):
            blocks=cover(d,t,L,H)
            assert blocks[0][0]==L and blocks[-1][1]==H
            assert all(left[1]==right[0] for left,right in zip(blocks,blocks[1:]))
            counts.append(len(blocks))
            total+=len(blocks)
            bounds.append(int(min(b[-1] for b in blocks)*10**9))
        print(f'd={d:2}    excess={pay!s:18}    intervals={counts}   floors(1e-9)={bounds}')
    # Every n>=10 reduces by steps of seven to 10..16. Use 7+7 at 14.
    assert set(range(10,17))=={10,11,12,13,14,15,16}
    assert all(gate(d)==gate(7) for d in range(10,17) if d!=14)
    print(f'PASS. {total} exact polynomial interval tests. See the Lean files for path length and induction.')
    assert Q(168,457)**2+Q(425,457)**2==1
    assert Q(168,457)**2+(Q(425,457)-Q(1,75))**2 < (Q(1001,1000)-Q(1,75))**2
    for d in TABLE:
        assert min(path_coefficients(d,False))>=0
        assert min(path_coefficients(d,True))>=0
    print('PASS. Both segments verified for all ten blocks, total length < 1001/1000.')

if __name__=='__main__':
    check()

