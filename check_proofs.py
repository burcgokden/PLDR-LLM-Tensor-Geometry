"""Exact finite probes for integer maps, simultaneous errors and mask estimates. Python standard library only.
Numerical entropy and decimal reports are distinct from the integer checks.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from fractions import Fraction as F
from itertools import product
from math import log2
from collections import Counter

def matrix(d):
    return [[0]*d for i in range(d)]

def shift_decompose(T,centered):
    d=len(T)
    B=matrix(d)
    if centered:B[0][1]=B[1][0]=T[0][0]
    for i in range(d):
        for j in range(i+1,d):
            B[i+1][j]=B[j][i+1]=T[i][j]-T[j][i]+(B[i][j+1] if j<d-1 else 0)
    A=[[T[i][j]-(B[i+1][j] if i+1<d else 0) for j in range(d)] for i in range(d)]
    return A,B

def shift():
    for d in range(2,13):
        for i,j,flag in product(range(d),range(d),(True,False)):
            T=matrix(d)
            T[i][j]=1
            A,B=shift_decompose(T,flag)
            assert (not flag or A[0][0]==B[0][0]==0)
            for x,y in product(range(d),repeat=2):
                assert A[x][y]==A[y][x] and B[x][y]==B[y][x]
                assert A[x][y]+(B[x+1][y] if x+1<d else 0)==T[x][y]
    print('Integer shift decomposition all matrix units, widths 2 through 12, both forms.')

def raw_lift():
    for d in range(3,11):
        # Columns e_0 and e_j-e_0 have sums 1 and 0.
        U=[[int(i==j)-int(i==0 and j>0) for j in range(d)] for i in range(d)]
        for i in range(d):
            for j in range(max(i,1),d):
                B=[[U[x][i]*U[y][j]+(i!=j)*U[x][j]*U[y][i] for y in range(d)] for x in range(d)]
                b=list(map(sum,B));assert sum(b)==0
                M=[[B[x][y]-(y==0)*b[x]+(x==0)*b[y] for y in range(d)] for x in range(d)]
                assert all(sum(t)==0 for t in M)
                for x,y in product(range(d),repeat=2):
                    assert M[x][y]+M[y][x]==2*B[x][y]
    print('Unimodular change and integer extraction from the rational centered map, widths 3 through 10.')

def rates(d,flag):
    r=d*(d+1)//2-int(flag)
    tau=F(d*(d-2),(d-1)*(d+2)) if flag else F(d,d+1)
    return r,tau

def coupling(d,flag):
    r,tau=rates(d,flag)
    C=[[F(0) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(i,d):
            if flag and i==j==0:continue
            a=F(2,d) if flag and i==0 else F(0)
            C[0][0]+=a/r
            C[i][j]+=(1-a)/(2*r)
            C[j][i]+=(1-a)/(2*r)
    assert all(sum(row)==F(1,d) for row in C)
    for k in range(1,d):
        assert C[0][k]==C[k][0] and C[k][k]==C[1][1]
    assert d*(C[0][0]-C[1][0])==1-tau
    assert 0<=d*(C[1][1]-C[1][2])<=1-tau

def rows(d,N,m,flag,j):
    i=N-j
    r,tau=rates(d,flag)
    k=m*r**i//d**i-4
    if k*tau<d**i:return 0
    u=min(d**N,k*r**j//d**j-4)
    if u*tau<d**j:return 0
    return u

def width64_example(centered, m, best):
    """Check the ten-copy example after Theorem C.2 independently of the search."""
    d, i, j = 64, 8, 2
    n = d**(i+j)
    r, tau = rates(d, centered)
    expected = ((438, 545181359555049, 575847811030020502, 49946836),
                (440, 545567887169816, 575702121632996255, 49934199))
    L = F(r, d)
    k = int(m * L**i) - 4
    q = min(n, int(k * L**j) - 4)
    assert k*tau >= d**i and q*tau >= d**j
    assert q == rows(d, i+j, m, centered, j=2) == best
    rounded = round(10**8 * F(q, n))
    assert (m, k, q, rounded) == expected[centered]
    # Compare before rounding. The difference has denominator n squared.
    numerator = m * r**(i+j) - q*n
    assert 0 < 10**15 * numerator < 5 * n**2
    balanced = rows(d, i+j, m, centered, j=5)
    assert round(10**8 * F(balanced, n)) == rounded
    assert 10**10 * (m * r**(i+j) - balanced*n) > n**2
    assert rows(d, i+j, m, centered, j=1) == 0
    print("C" if centered else "I", "width 64, split", (i, j), "k", k, "q", q,
          "retained", f"0.{rounded:08d}", "exact deficit", F(numerator, n**2))


def cert(d,N,flag):
    r,tau=rates(d,flag)
    m=(d**(2*N)+r**N-1)//r**N
    if m==2**N:return 'shift'
    if any(rows(d,N,m,flag,j)==d**N for j in range(1,N)):
        return 'integer split'
    return 'undecided'

def rounded_rectangles():
    """Exact comparisons for the width-three integer refinement in Appendix C."""
    from check_all_widths import boxes, maps, image_columns, eliminate

    def certify(centered, h, q, labels, p0, minimum, cap):
        r,tau = rates(3, centered)
        n,R = 3**h,r**h
        gaps = []
        for t in range(1,min(n,q)+1):
            H = (R*(n-t)*(n-tau*t))//(n*n)
            gaps.append(labels*(R-H)-t*(q+n-t))
        assert min(gaps) == minimum >= 1
        total = sum(F(4,p0**gap) for gap in gaps)
        assert total <= F(cap) < 1
        if p0 == 3:
            assert (centered,h,q,labels) == (True,2,30,11)
            family = maps("integer-30",labels,n,q)
            cols = list(image_columns(family,list(boxes(3,centered,h)),q))
            assert len(cols) == 275 and len(eliminate(cols)[0]) == n*q == 270
        else:
            assert p0 == 2
        print("Rounded block", centered,h,q,labels,p0,minimum,float(total))
        return h,q,labels

    done = set()
    for flag,blocks in [
        (False, [(2,9,3,2,4,"0.289629")]),
        (False, [(3,27,4,2,3,"0.548036")]),
        (True, [(2,30,11,3,2,"0.786489"),(2,81,30,2,21,"0.000001910")]),
        (True, [(4,263,35,2,16,"0.000061070"),(2,729,263,2,14,"0.000244141")]),
    ]:
        stages = [certify(flag,*row) for row in blocks]
        N = sum(h for h,_,_ in stages)
        R = rates(3,flag)[0]**N
        assert stages[0][2] == (3**(2*N)+R-1)//R
        assert stages[-1][1] == 3**N
        assert all(left[1] == right[2] for left,right in zip(stages, stages[1:]))
        done.add((flag,N))
    return done


def minor_certificates():
    """Check the integer archive. Use integer_minors.py to regenerate it from maps."""
    from hashlib import sha256
    from math import gcd
    from pathlib import Path

    sizes = [2191, 2195, 2214, 2194, 2194, 2212, 2195, 2196, 2209,
             2194, 2191, 2190, 2207, 2199, 2194, 2209, 2195, 2196,
             2190, 2214, 2196, 2199, 2207, 2194, 2196, 2209, 2195]
    extra = {11: [(7, 2187, 2188, 4)], 15: [(3, 2187, 2188, 2)],
             16: [(11, 2187, 2188, 1)], 23: [(3, 2187, 2190, 2), (5, 2187, 2188, 3)],
             24: [(3, 2189, 2190, 2)]}
    lines = iter(Path(__file__).with_name("integer_minors.txt").read_text("ascii").splitlines())

    def determinants(power, grade, start, end):
        values = []
        for j in range(start, end+1):
            h, g, k, det = map(int, next(lines).split())
            assert (h, g, k) == (power, grade, j)
            values.append(det)
        return values

    small = determinants(3, -1, 729, 732)
    assert gcd(*small) == 1
    assert [x % 1000000007 for x in small] == [608088146, 288314081, 831073973, 932376074]
    large = []
    for g, size in enumerate(sizes):
        block = determinants(5, g, 2187, size)
        large.extend(block)
        d = gcd(*block)
        assert d == {11: 7, 15: 3, 16: 11, 23: 15, 24: 3}.get(g, 1)
        for p, i, j, residue in extra.get(g, []):
            assert next(lines) == f"mod {g} {p} {i} {j} {residue}"
            assert d % p == 0 and gcd(residue, p) == 1
            while d % p == 0:
                d //= p
        assert d == 1
    assert len(large) == 353 and next(lines, None) is None
    digest = sha256("".join(f"{v}\n" for v in large).encode("ascii")).hexdigest()
    assert digest == "4c38f051a439cd0e7bdefd95a31d8958bf8ecf64dcb9b178ad59a9a31542fb3d"
    print("Checked gcds and residues in the centered archive for powers 3 and 5.")
    return (3, 5)


def arithmetic():
    rounded = rounded_rectangles()
    for d in range(3,41):
        for flag in (False,True):
            coupling(d,flag)
    print('Pair probabilities and transition eigenvalues verified for d=3..40.')
    for flag in (False,True):
        for d in (3,4,6,16,64):
            r,tau=rates(d,flag); rho=F(d*d,r)
            results=["rounded" if d==3 and (flag,N) in rounded else cert(d,N,flag)
                     for N in range(1,129)]
            if d == 3:
                assert [j+1 for j,x in enumerate(results) if x=="undecided"] == ([3,5] if flag else [])
                if flag:
                    for power in minor_certificates():
                        results[power-1] = "integer minors"
                assert "undecided" not in results
            print('I' if not flag else 'C','width',d,'m_64',-(-rho**64//1),
                  'powers 1..128',dict(Counter(results)),
                  'outside elementary tests',[i+1 for i,k in enumerate(results) if k=='undecided'])
            if d==64:
                assert 'undecided' not in results
                for N in (10,12,16,32,64,128):
                    m=int(rho**N/2)
                    q=max(rows(d,N,m,flag,j) for j in range(1,N))
                    if N == 10:
                        width64_example(flag, m, q)
                    assert F(q,d**N)<=m/rho**N
                    print('half budget N, m, retained mass, excess loss over rank limit',
                          N,m,float(F(q,d**N)),float(m/rho**N-F(q,d**N)))
    for d in range(3,21):
        for flag in (False,True):
            r,tau=rates(d,flag)
            rho=F(d*d,r);L=F(r,d)
            for N in range(2,25):
                i=N//2;j=N-i
                B=rho**(-j)*(1/tau+F(5,d**i))+F(1,d**i)/tau+(5*L**j+5)/d**N
                for m in (1,int(rho**N/2),int(rho**N),-(-rho**N//1)):
                    q=rows(d,N,m,flag,j)
                    assert min(1,m/rho**N)-B<=F(q,d**N)<=min(1,m/rho**N)
    print('Finite uniform bound checked on the stated grid.')

def ent(p):
    return -sum(x*log2(x) for x in p if x)

def centered_entropy():
    """Check the two class laws by listing every oriented pair except (0,0)."""
    for d in (3, 4, 8, 64):
        values = []
        for x in (F(2,d+2), F(2,d+1)):
            first, second, output = Counter(), Counter(), Counter()
            for i, j in product(range(d), repeat=2):
                if not (i or j):
                    continue
                w = (x/(d-1) if not (i and j) else (1-x)*2/(d*(d-1)))
                w /= 1 if i == j else 2
                first[i] += w
                second[j] += w
                output[min(i,j),max(i,j)] += w
            assert first == second and first[0] == x/2 and sum(first.values()) == 1
            values.append(ent(first.values()) + ent(output.values())/2)
        assert values[0] < values[1]
        exact = log2(d*d-1) + .5*log2((d+1)/(2*d))
        assert abs(values[1]-exact) < 1e-12
        print("centered d",d,"s=128 uniform and optimized",7+values[0],7+exact)


def masks():
    for n in (2,16,64,128):
        M=n*(n+1)//2
        h=ent([i/M for i in range(1,n+1)])
        p=[.9,.1]
        assert abs(sum(i/M for i in range(1,n+1))-1)<1e-12
        print('causal s, H(I), gap reduction to, equilateral lower/upper, collinear exact/rate',
              n,h,2*h-log2(M),ent(p)+h+.5*log2(M),ent(p)+2*h,
              2+2*log2(n),2*(ent(p)+h))
    for flag in (False,True):
        d=64;r,tau=rates(d,flag)
        h=ent(([F(d-1,2*r)]+[F(d+1,2*r)]*(d-1)) if flag else [F(1,d)]*d)
        print('centered',flag,'price lower for s=128 d=64',7+h+log2(r)/2)

if __name__=='__main__':
    shift()
    raw_lift()
    arithmetic()
    masks()
    centered_entropy()
