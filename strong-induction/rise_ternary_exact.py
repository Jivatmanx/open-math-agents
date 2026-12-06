"""Exact integer arithmetic for the ternary logarithm sieve.

Uses python-flint's fmpz when installed. Python's ordinary int implements
the same operations. Each logarithm is certified by a finite rational sum,
with a ternary-valuation bound on the omitted terms.
"""
from functools import lru_cache
try:
    from flint import fmpz as Integer
except ImportError:
    Integer = int


def safety(P):
    g=1
    while 3**g<=2*(P+2):
        g+=1
    return g+1


def _series_over_three(A,B,a,P):
    """sum((A/B)^k/k, k>=1)/3 modulo 3^P; v3(A)=a>=1, v3(B)=0."""
    if a>P:return Integer(0)
    top=(P+1+safety(P+1))//a
    A,B=Integer(A),Integer(B)

    @lru_cache(maxsize=None)
    def powerA(k):return A**k

    @lru_cache(maxsize=None)
    def powerB(k):return B**k

    def split(l,r):
        # U/(B^(r-l) F) = sum((A/B)^(k-l)/k, l<k<=r).
        if r-l<=24:
            F=Integer(1);U=Integer(0);ak=Integer(1)
            for k in range(l+1,r+1):
                ak*=A
                U=U*(B*k)+ak*F
                F*=k
            return F,U
        m=(l+r)//2
        left,low=split(l,m);right,high=split(m,r)
        U=low*powerB(r-m)*right+powerA(m-l)*high*left
        return left*right,U

    F,U=split(0,top)
    v=0;n=top
    while n:
        n//=3;v+=n
    q=Integer(3)**P;divisor=Integer(3)**v
    den=(F//divisor)%q*pow(B,top,q)%q
    num,rem=divmod(U,3*divisor)
    if rem:raise ArithmeticError('inexact ternary cancellation')
    return (num%q)*pow(den,-1,q)%q


@lru_cache(maxsize=10)
def reciprocal(P):
    """The residue 3/log(4) modulo 3^P."""
    mod=Integer(3)**P
    return pow(-_series_over_three(-3,1,1,P),-1,mod)


def exact_F(i,a,P,C=None):
    """-log(1-2^i(3/2)^a)/log(4) modulo 3^P."""
    if a>P:return 0
    if C is None:C=reciprocal(P)
    q=Integer(3)**P
    if a>=2 and 2*a-2>=P:
        small=Integer(3)**(P-a+1)
        return int((C*pow(Integer(2),i-a,small)%small)*Integer(3)**(a-1))
    A=(Integer(3)**a)<<max(0,i-a)
    B=Integer(1)<<max(0,a-i)
    return int(C*_series_over_three(A,B,a,P)%q)


def lift_candidate(i,a,precision):
    """Append blocks of ternary digits to D, the exponent of 4 in the row.

    At level n solve lambda*D = -log(1-x)/3 modulo 3^n, x=2^i*(3/2)^a.
    The old level t already divides out exactly. The new trits range from
    zero through 3^(n-t)-1 and lambda=log(4)/3 is a unit.
    """
    A=(Integer(3)**a)<<max(i-a,0)
    B=Integer(1)<<max(a-i,0)
    t=0;D=Integer(0);old=Integer(1);levels=[]
    while t<precision:
        n=min(precision,max(1,2*t));q=Integer(3)**n;block=q//old
        rhs=_series_over_three(A,B,a,n)
        lam=-_series_over_three(-3,1,1,n)%q
        residual=(rhs-lam*D)%q
        unit,remainder=divmod(residual,old)
        if remainder:raise ArithmeticError('inconsistent previous ternary digits')
        digits=unit*pow(lam,-1,block)%block
        D+=old*digits
        if (lam*D-rhs)%q or not 0<=D<q:raise ArithmeticError('failed block lift')
        t,old=n,q;levels.append(n)
    return int(D),levels


