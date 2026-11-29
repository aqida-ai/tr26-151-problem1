"""Exact checks for the constructive solution of Hrubeš--Iyer Problem 3.

Run with Python 3.9 or later. The asymptotic proof is in
paper/TR26-151_Problem3_Sphere.pdf.
All identities, sign decisions, eigenvalues and norm checks below use integers
or fractions. No floating-point root finder is involved.
"""

from fractions import Fraction as Q
from math import comb, isqrt


def binomial(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def gegenbauer_values(n, t, degree):
    """Zonal spherical polynomials on S^(n-1), normalized to P_j(1)=1."""
    values = [Q(1)]
    if degree:
        values.append(Q(t))
    for j in range(1, degree):
        values.append(((2*j+n-2)*t*values[-1]-j*values[-2])/(j+n-2))
    return values


def jacobi_edge_squared(n, j):
    """Square of edge (j-1,j) of the degree-d Jacobi matrix (j>=1)."""
    return Q(j*(j+n-3), (2*j+n-4)*(2*j+n-2))


def jacobi_determinants(n, t, degree):
    """det(t I-J_j) for each leading j by the monic tridiagonal recurrence."""
    values = [Q(1)]
    if degree:
        values.append(Q(t))
    for j in range(1, degree):
        values.append(t*values[-1] - jacobi_edge_squared(n,j)*values[-2])
    return values


def harmonic_dimension(n, j):
    return comb(n+j-1, j)-binomial(n+j-3, j-2)


def first_nonpositive(n, delta, max_degree):
    values = gegenbauer_values(n, delta, max_degree)
    return next((j for j in range(1,len(values)) if values[j] <= 0), None)


def degree_from_second_moment(n, delta):
    assert 0 < 2*delta**2 < 1
    return 2 + ceil_fraction(n*delta**2/(1-2*delta**2))


def check_recurrences():
    evaluations = 0
    for n in (3,4,5,9,17,32,90):
        kmax = 24
        at_one = jacobi_determinants(n,Q(1),kmax)
        assert all(x>0 for x in at_one)
        for t in (Q(-7,9),Q(0),Q(1,10),Q(1,3),Q(2,3),Q(1)):
            normalized = gegenbauer_values(n,t,kmax)
            monic = jacobi_determinants(n,t,kmax)
            assert all(m/v==p for m,v,p in zip(monic,at_one,normalized))
            evaluations += len(normalized)
        for k in range(2,kmax+1):
            # tr(J_k^2)/k is the average squared zero, bounded by s_k^2.
            trace_sq = 2*sum(jacobi_edge_squared(n,j) for j in range(1,k))
            assert trace_sq/k == Q(k-1,n+2*k-4)
    print(f"Normalized polynomials vs. Jacobi determinants: {evaluations} exact evaluations.")


def check_constructive_degree():
    cases = []
    for n in (3,4,5,8,15,32,64,128,256):
        for delta in (Q(1,25),Q(1,10),Q(1,4),Q(1,3),Q(1,2),Q(3,5)):
            k = degree_from_second_moment(n,delta)
            assert Q(k-1,n+2*k-4) > delta**2
            # Interlacing (equivalently, leading minors) gives a direct
            # alternative to the largest-root lift. It uses rational weights.
            j = first_nonpositive(n,delta,k)
            assert j is not None
            val = gegenbauer_values(n,delta,j)[-1]
            harmonic_weight = 1/(1-val)
            constant_weight = -val/(1-val)
            assert min(harmonic_weight,constant_weight)>=0
            assert harmonic_weight+constant_weight==1
            assert harmonic_weight*val+constant_weight==0
            cases.append((n,str(delta),k,j))
    print(f"Second-moment degree and exact zero from positive mixture: {len(cases)} cases.")
    for n,delta,k,j in cases:
        if n in (32,128,256) and delta in ("1/4","1/2"):
            print(f"  n={n} delta={delta} certified cap={k} first nonpositive degree={j}")


def check_quadratic_latitude():
    # On S^8, P_2(t)=(9t^2-1)/8 has largest zero 1/3.
    # The trace-free matrix yy^T-I/9 is a real harmonic feature.
    delta, root = Q(1,5), Q(1,3)
    t = (root-delta)/(1-delta)
    assert t == Q(1,6) and (1-t)*delta+t == root
    assert root*root-Q(1,9)==0 and Q(1)-Q(1,9)>0
    assert gegenbauer_values(9,root,2)[-1]==0
    print("Exact latitude map S^7 -> S^8: delta=1/5 mapped to the quadratic zero 1/3.")


def binary_orbit_eigenvalues(n, kernel):
    """Eigenvalues of the distance kernel, from elementary Walsh characters."""
    values = []
    for ell in range(n+1):
        eigen = Q(0)
        for h,kh in enumerate(kernel):
            signed_count = sum((-1)**z * binomial(ell,z)*binomial(n-ell,h-z)
                               for z in range(h+1))
            eigen += signed_count*kh
        values.append(eigen)
    return values


def check_nontrivial_gram_matrices():
    for n,k in ((5,2),(6,2),(8,2),(9,3),(10,2),(12,3)):
        delta = Q(n-2*k,n)
        j = first_nonpositive(n,delta,degree_from_second_moment(n,delta))
        assert j is not None
        val = gegenbauer_values(n,delta,j)[-1]
        kernel = [(gegenbauer_values(n,Q(n-2*h,n),j)[-1]-val)/(1-val)
                  for h in range(n+1)]
        eigenvalues = binary_orbit_eigenvalues(n,kernel)
        assert kernel[0]==1 and kernel[k]==0 and min(eigenvalues)>=0
        rank = sum(comb(n,ell) for ell,e in enumerate(eigenvalues) if e)
        assert rank<=harmonic_dimension(n,j)+int(val<0)
        assert sum(comb(n,ell)*e for ell,e in enumerate(eigenvalues))==2**n
        print(f"  Real PSD Gram: {2**n} vertices, delta={delta}, degree={j}, rank={rank}.")


def check_sharp_root_window():
    # Exactly rational angle pairs with sqrt(1-delta^2) rational. The last
    # b coordinates give the flat-vector lower bound and Gershgorin the upper.
    n = 10**6
    for delta, sine in ((Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),
                        (Q(7,25),Q(24,25)),(Q(4,5),Q(3,5)),
                        (Q(12,13),Q(5,13)),(Q(8,17),Q(15,17))):
        assert delta**2+sine**2==1
        rho = (1/sine-1)/2
        assert 4*rho*(1+rho)/(1+2*rho)**2==delta**2
        k_small = int(Q(9,10)*rho*n)
        k_large = ceil_fraction(Q(11,10)*rho*n)
        b = isqrt(k_large)
        # The square of the exact Gershgorin upper bound at k_small.
        assert 4*jacobi_edge_squared(n,k_small-1)<delta**2
        # For n>=4 the edges are nondecreasing, so every internal edge in
        # the trailing b-by-b block is at least the one used here.
        first_internal = k_large-b+1
        lower_sq = (2*Q(b-1,b))**2*jacobi_edge_squared(n,first_internal)
        assert lower_sq>delta**2
    print("Sharp root threshold: exact spectral brackets at six rational angles, n=1000000.")


def check_paper_cube_inclusion():
    cases = 0
    for d in (100,101,234,511,1000):
        for delta in (Q(1,20),Q(2,9),Q(1,2),Q(2,3),Q(7,11)):
            ell = int(d*delta)
            ell -= (ell-d)%4
            k = (d-ell)//2
            assert 0<k<=d//2 and k%2==0 and 0<=d*delta-ell<4
            a_squared = (1-delta)/(d-ell)
            b_squared = (d*delta-ell)/(d-ell)
            assert a_squared>0 and b_squared>=0
            assert d*a_squared+b_squared==1
            assert (d-2*k)*a_squared+b_squared==delta
            cases+=1
    print(f"Lower-bound reduction: {cases} exact parity-correct hypercube embeddings.")


if __name__=="__main__":
    check_recurrences()
    check_constructive_degree()
    check_quadratic_latitude()
    check_nontrivial_gram_matrices()
    check_sharp_root_window()
    check_paper_cube_inclusion()
    print("All sphere checks passed.")
