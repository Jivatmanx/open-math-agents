#set document(title: "Strong induction and the remaining Collatz implication", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.85in, top: 0.79in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53696a"))[Collatz conjecture #h(1fr) Research note · 3 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53696a"))[Strong induction #h(0.65em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: 0.60em, spacing: 0.75em)
#show heading.where(level: 1): set text(size: 17pt, fill: rgb("#18474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 12pt, fill: rgb("#18474b"), weight: "bold")
#show link: set text(fill: rgb("#20646a"))
#let title(t) = block[#set par(justify: false)
  #text(size: 24pt, hyphenate: false, weight: "semibold", fill: rgb("#162c30"), t)]

#title[Strong induction and the remaining Collatz implication]

Write $G(n)$ for the assertion that the ordinary positive Collatz orbit of $n$ visits 1. Strong induction and exact orbit identities give the equivalence
$ (forall n>=1, G(n)) quad <==> quad
  (forall z equiv 2 " mod " 3, G(z) ==> G(9z+2)). $
The implication on the right remains unproved. The cutoff version on page 2 specifies exactly which indices must be tested to settle the assertion for every start up to a given bound.

== The induction step

The base is $G(1)$. Assume $G(m)$ for every $1<=m<n$. If the orbit of $n$ meets the orbit of one of these smaller starts, $G(n)$ follows. The two meeting times may differ. When writing paths use the shortcut map $T$, which halves an even input and sends an odd input to $(3n+1)/2$. It preserves the ordinary reach-one property.

Even $n$ halves to a smaller integer. If $n=4v+1>1$, then $T^2 (n)=3v+1<n$. If $n=3v+2$, the smaller $2v+1$ reaches $n$ in one shortcut step. Finally, $8v+3$ reaches $9v+4$ via $12v+5$ and $18v+8$, so $n=9v+4$ also has a genuine smaller source.

Every remaining $n$ is $3$ modulo 4. Write $n=2^(k+1)u-1$ with $k>=1$ and $u$ odd, and set $m=2^k u-1=(n-1)/2$. Then $0<m<n$. The identity $T(2v-1)=3v-1$ for $v>=1$ gives
$ T^(k+1) (n)=3X-1, quad T^k (m)=X-1, quad X=3^k u. $
Two more shortcut steps on each path give the endpoints in the table.

#align(center)[#table(columns: (auto,auto,auto), inset:(x:12pt,y:5pt),stroke:0.35pt+rgb("#c0cbcc"),
  [*$X$*],[*From $n$*],[*From the smaller $m$*],
  [$4z+3$],[$3z+2$],[$3z+2$],
  [$4z+1$],[$9z+2$],[$z$])]

The first row proves the step. In the second row $z equiv 2$ modulo 3, because $3$ divides $X$. The induction hypothesis applied to $m$ proves $G(z)$ even if $z$ happens to be larger than $n$. The extra implication in the displayed theorem would give $G(9z+2)$, hence $G(n)$. Its necessity follows immediately from universal convergence.

The first row uses the known comparison with the half-start after a consecutive odd run. Board notes 1056539 and 967608 previously studied $9z+2$ and a global harmonic criterion. The reduction here is directed and preserves the original finite cutoff. #link("https://rstation.ai/problems/collatz/papers/21")[Half-start comparisons.] #link("https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture")[Left to Solve research board.]

For context, Tao proved that for every function $f(n)$ tending to infinity, almost every start $n$ in logarithmic density has an iterate at most $f(n)$. Barina’s computation has verified convergence for all positive starts below $2^71$. An induction must also handle a possible first exception beyond any verified cutoff. #link("https://arxiv.org/abs/1909.03562")[Tao’s theorem.] #link("https://pcbarina.fit.vutbr.cz/")[Barina’s verification.]

#pagebreak()
= A cutoff-preserving test

For $z equiv 2$ modulo 3, write $4z+1=3^k u$ with $3$ not dividing $u$. Then $k>=1$, $u$ is odd, and the corresponding starting integer is
$ N(z)=2^(k+1)u-1. $
For every cutoff $B$, all positive starts $n<=B$ reach 1 if and only if $G(z) ==> G(9z+2)$ holds for those $z$ with $N(z)<=B$ and $N(z)$ unequal to 4 modulo 9. For the forward direction, $N(z)$ and $9z+2$ have the same fate. For the converse, apply the induction on page 1. Its exclusion of $n equiv 2$ modulo 3 makes $u$ coprime to 3, so $k$ is necessarily the exact exponent of 3 in $4z+1$. The step for $n equiv 4$ modulo 9 removes the other discarded class.

The number of these arithmetic tests is $(5/72)B+O(log(B+2))$ before the filter below. For fixed $k>=1$, the condition $3^k u equiv 1$ modulo 4 places $N(z)$ in one class modulo $2^(k+3)$. Independently, its allowed residues modulo 9 are $0,1,3,6,7$. The Chinese remainder theorem yields five classes modulo $9 dot 2^(k+3)$. Sum over $k$, using $sum_(k>=1) 2^(-k-3)=1/8$ and at most $O(log B)$ nonempty levels. This counts possible induction obligations. It gives no frequency for actual failure.

== A further smaller partner

When $z$ is even, write it as $2^(2s+1)w$ or $4^(s+1)w$ with $w$ odd. The identity $T^2 (4v+1)=3v+1$ gives the following sufficient tests. In both rows, $N(z)$ and the displayed partner have a common forward state.

#align(center)[#table(columns:(auto,auto,auto),inset:(x:8pt,y:5pt),stroke:0.35pt+rgb("#c0cbcc"),
  [*$z$*],[*Partner*],[*Condition implying partner $<N(z)$*],
  [$2 dot 4^s w$],[$3^(s+1) w$],[$3^(k+s)<=3 dot 2^k 4^s$],
  [$4^(s+1) w$],[$2 dot 3^(s+2) w+1$],[$3^(k+s)<=2^k 4^s$])]

In the first row, $9z+2$ halves to $4^s dot (9w)+1$. After $2s$ shortcut steps this reaches $3^(s+2)w+1$, the ordinary odd image of the partner. In the second row, $9z+2$ halves to $4^s dot (18w)+1$ and reaches the partner itself after $2s$ more shortcut steps.

For the size check put $A=3^k$, $P=2^k 4^s$, and $S=3^s$. In row one the condition gives $A(3S w+1)<=12P w$, whereas $A(N(z)+1)=16P w+2^(k+1)$. In row two one gets $A(18S w+2)<=20P w$ and $A(N(z)+1)=32P w+2^(k+1)$. Thus these tests can be deleted at every cutoff without weakening the equivalence. Both inequalities apply whenever $s>=2k$, as $3^3<=2 dot 4^2$.

#pagebreak()
= Two attempts to close the remaining cases

*Powers of two.* If $z=2^(2s+1)$, the first smaller-partner condition holds for every $s>=0$. Here $3^k$ divides $2^(2s+3)+1$. Squaring the congruence shows $4^(2s+3) equiv 1$ modulo $3^k$. The order of 4 is $3^(k-1)$, so $3^(k-1)<=2s+3$. The order formula follows by factoring $4^(3^j)-1$ successively or from the standard prime-power order theorem used in Lean.

Induction on $s$ gives $(2s+3)9^s<=3 dot 16^s$ using $9(2s+5)<=16(2s+3)$ at each step. Since $3^k<=4^k$ and $3^k<=3(2s+3)$, multiplication gives
$ (3^(k+s))^2 <= 4^k dot 3(2s+3)9^s <= (3 dot 2^k 4^s)^2. $
The positive integer $3^(s+1)$ is therefore strictly smaller than the *original* $N(z)$. No assumption about convergence of all powers of three is needed. The first four pairs of original start and smaller power of three are $(7,3)$, $(43,9)$, $(171,27)$ and $(303,81)$.

*An odd-parameter family.* Consider $E_r=7 dot 4^r-1$, $r>=1$. In the reduction take $k=2r-1$, $u=7$ and $z=(7 dot 3^k-1)/4$. Then $z$ is odd since $7 dot 3^k equiv 5$ modulo 8, and $E_r$ is divisible by 3. Hence these starting indices pass all the filters on page 2. For odd $w$, the numbers $4w+1$ and $w$ share a future since $3(4w+1)+1=4(3w+1)$. Applying this first at $z$ and then at $9z+2$ gives
$ G((E_r-1)/2) <==> G(7 dot 3^(2r-1)), quad
  G(E_r) <==> G(7 dot 3^(2r+1)). $
These are equalities of actual orbit fates.

Try induction on $r$. For $r=8+64t$, it works. Set $x=7 dot 3^(2r-1)$. Then $x equiv 237$ modulo 512, using $3^128 equiv 1$ modulo 512. The starts 237 and 2133 reach 38 after nine shortcut steps using four and two odd steps, respectively. If $x=237+512v$, the endpoint from $x$ increases by $3^4 v$ and the endpoint from $9x$ by $3^2 dot (9v)$. Thus $E_r$ and $E_(r-1)$ share a future. The genuine starting partner is smaller for every exponent in this progression.

For other exponents, the induction still needs a meeting or a descent. Already $r=1$ gives 27 and $z=5$. The smaller 13 establishes $G(5)$, but the value on the other arm is 47, which exceeds 27. The independent finite replay through 100,000 found 6,943 possible tests from page 2 and removed 1,859 using the even-parameter tests. These counts illustrate the proof obligations and do not settle the rest.

#pagebreak()
= A limit of the exponent induction

It is natural to add further identities like the one for $r equiv 8$ modulo 64, with longer pairs of words and more earlier exponents to choose from. This particular strategy cannot establish all exponents from any finite collection of verified bases.

Write $X_r=21 dot 9^r$. For a comparison of $X_s=x$ and $X_r=3^d x$, put $d=2(r-s)$. A fixed pair of parity words that merges these inputs identically on a binary residue class must have the same shortcut clock and have $d$ more odd steps on the lower arm. Indeed the two affine slopes are $3^p/2^j$ and $3^(d+q)/2^l$. An identity on two different lifts forces the slopes to agree, and unique factorization forces $j=l$ and $p=q+d$.

Suppose that the actual $x$ reaches 1 at time $a$ using $p_0$ odd departures. A meeting of the specified type, at *any* clock, forces
$ 4^d 2^a <= 3^d 4^(p_0)x. $
To prove it, extend the meeting to a common arrival at 1 at time $a+2m$. This is possible for sufficiently large $m$, because the shortcut cycle from 1 returns every two steps and uses one odd departure per lap. The low and high arms have $p_0+m$ and $p_0+m-d$ odd departures at that time. Each odd shortcut step at a positive integer multiplies by at most two, and each even step halves. Consequently any $j$-step path from $y$ with $p$ odd departures ends at a value at most $4^p y/2^j$. Apply this upper bound to the high arm at its arrival at 1 and cancel $4^m$.

For fixed $x$ and $a$, this bounds $d$ because $(4/3)^d$ tends to infinity. Such mergers compose because extending them to the same clock adds their count surpluses. If every exponent beyond a finite verified base led to a smaller exponent by this mechanism, strong induction on the exponent would connect every $r$ to a base $s$. For each base the inequality bounds $r-s$, a contradiction. This proof allows arbitrarily long clocks and free choice of the smaller exponent. Separate, input-specific meetings and other smaller positive partners remain possible.

*Verification.* Lean 4.33.1 checks the cutoff equivalences, the valuation tests, the power-of-two case, the nine-step exponent recurrence and the impossibility of the finite-base scheme just described. The accompanying Python replay checks the stated path examples with integer arithmetic. The conjecture remains open because the directed transfer has not been proved on every remaining index.

The nine-step calculation is an instance of the classical binary parity-cylinder formula. The earlier affine and harmonic proposals address other versions of the missing transfer. #link("https://rstation.ai/problems/collatz/papers/21")[Smaller Collatz sources before first descent.] #link("https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=967607")[Left to Solve note 967608.]
