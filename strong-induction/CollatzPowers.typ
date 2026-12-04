#set document(title: "Induction on the exponent of a power of three", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.84in, top: 0.82in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53696a"))[Collatz conjecture #h(1fr) Research note · 3 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53696a"))[Powers of three #h(0.6em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 12pt)
#set par(justify: true, leading: 0.60em, spacing: 0.74em)
#show heading.where(level: 1): set text(size: 19pt, fill: rgb("#18474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 13.5pt, fill: rgb("#18474b"))
#show link: set text(fill: rgb("#20646a"))

= Induction on the exponent of a power of three

Let $P(k)$ assert that $3^k$ reaches 1 under the ordinary Collatz map. The base $P(0)$ holds. Once $3^k$ for $k>=1$ takes its first odd step, its orbit stays coprime to 3. A proof by induction can still use an earlier power if the two orbits meet at a later value. Write $T$ for the shortcut map, which halves an even input and sends odd $x$ to $(3x+1)/2$.

*Result.* In the exponent interval $2^m<=k<2^(m+1)$ set $t=m+2$. For sufficiently large $m$, the number of $k$ for which $3^k$ and $3^(k-1)$ fail to meet with both shortcut clocks at most $t$ is
$ Theta(2^m / sqrt(m)). $
The two clocks may be chosen independently. Thus a density-one set of exponents has a proved induction step from its immediate predecessor. The proof applies a preprint estimate for neighboring integers to the binary residues of powers of three. Convergence for all the exceptional exponents remains open. #link("https://arxiv.org/html/2611.39424v1")[Petojević and Tamura, Proposition 12.13.]

== The first step of the comparison

Take $y=3^k$ and $x=3^(k-1)$ with $k>=1$. The identity
$ T(x)=(y+1)/2=T(y+1) $
shows that the future of $x$ agrees with that of the neighbor of $y$ after the first shortcut. The first step from $x$ is odd and the first from $y+1$ is even. Hence a meeting of $y$ and $y+1$ with equal numbers of odd departures gives a meeting of the two powers, with one extra odd departure from the smaller power.

For a concrete example, take $k=28+32r$. Then $3^(k-1)=59+128u$ since $3^27 equiv 59$ and $3^32 equiv 1$ modulo 128. In seven steps 59 and 177 both reach 38, using four and three odd departures, respectively. Adding $128u$ and $128 dot 3u$ to the two starts changes the endpoints by the same amount, $81u$. This proves $P(k-1) ==> P(k)$ for every exponent in this progression.

For an explicit remaining set, include $k<8$ and then include each $k$ that fails the neighbor test at its prescribed time $t$. Testing it requires only a residue modulo $2^t$. Strong induction shows that all powers of three reach 1 if and only if the powers at these remaining exponents do. The calculations on page 4 establish all cases through $k=65536$.

#pagebreak()
= Counting successful induction steps

For a starting integer $u$, write $Q_t (u)$ for the number of odd departures in its first $t$ shortcuts. Define $A_t (u)$ by the two requirements
$ T^t (u)=T^t (u+1), quad Q_t (u)=Q_t (u+1). $
It depends only on $u$ modulo $2^t$. Indeed the parity words stay fixed on such a class and
$ T^t (u+2^t b)=T^t (u)+3^(Q_t (u)) b. $
When the odd counts agree, the two endpoint increments agree. If the counts differ, $A_t$ is false on the whole class.

Denote by $f_t$ the fraction of all $2^t$ residues failing $A_t$. Proposition 12.13 of Petojević and Tamura gives $f_t=Theta(1/sqrt(t))$ for displacement 1, and attributes an earlier uniform estimate to David Leen. The published definition via normalized 2-adic Haar measure agrees with this finite fraction, since the event is constant on residue classes. This is the analytic input. #link("https://arxiv.org/html/2611.39424v1")[Definition of balanced coalescence and Proposition 12.13.]

For $t>=3$ the powers of three run exactly once through all residues equal to 1 or 3 modulo 8 during a period of $2^(t-2)$ exponents. To see the order, $v_2 (3^(2^r)-1)=r+2$ for $r>=1$. Start at $3^2-1=8$ and factor successive differences of squares. The new factor $3^(2^r)+1$ is twice an odd number. Raising an odd base to an odd power preserves the valuation of its difference from 1. Odd powers of three are 3 modulo 8. This proves the stated order, and the count of eligible residues gives the entire list.

Let $F_t$ be the failure fraction on this list. Its size is one quarter of the full residue space, so $F_t<=4 f_t$. There is a lower bound on the same scale. One quarter of the list is $y=1+16u$. After four steps the two starts $y,y+1$ are at $1+9u,2+9u$ with two odd departures on both arms. As $u$ varies modulo $2^(t-4)$, $1+9u$ takes each residue once. For $t>=5$,
$ (1/4) f_(t-4) <= F_t <= 4 f_t. $
In the dyadic interval from page 1 the exponent runs through one complete period. Page 3 shows that any actual meeting of adjacent powers with clocks at most $t$ is detected by $A_t (y)$ there. These two bounds prove the counting result.

The same argument works for a block of $D+1$ consecutive powers. Checking its $D$ edges at time $t$ gives failure fraction at most $D F_t$, since shifting the exponent permutes a full period. Thus if $D=o(sqrt(m))$, all the powers in that block have a common endpoint at time $m+2$ for a density-one fraction of exponents in the interval.

#pagebreak()
= Testing every earlier power

For any positive start $u$ and clock $a$ the parity formula gives
$ 2^a T^a (u)=3^p u+C, quad p=Q_a (u), quad 0<=C<3^a. $
The bound follows by appending a step. An even departure leaves the offset unchanged, and an odd departure sends $C$ to $3C+2^a$. In fact the all-odd word gives the maximum $3^a-2^a$.

*Rigidity for short paths.* Suppose $T^a (3^k)=T^b (3^j)$ with $j<k$ and $a,b<=H<=j$. Clear the common denominator $2^(max(a,b))$. Each leading term is divisible by $3^H$, and each scaled offset is less than $3^H$, since $2^(H-a)3^a<=3^H$. The two offsets must therefore agree. Unique factorization of the leading terms gives
$ a=b, quad j+Q_b (3^j)=k+Q_a (3^k). $
For the adjacent powers from page 1, $t<=k-1$ once $m>=3$. Any meeting by $t$ consequently has the required count difference and persists to $t$. The first-step identity now gives $A_t (3^k)$.

For an arbitrary earlier exponent a size bound is also available. A shortcut decreases its input by at most a factor of two, and $T(u)+1<=(3/2)(u+1)$. A meeting by clock $H$ implies
$ 3^k <=2^H T^b (3^j)<=3^H dot (3^j+1)<3^(H+j+1). $
Thus $k-j<=H$. In particular, $2H<=k$ is sufficient to ensure $H<=j$ and apply the rigidity argument.

*An explicit missed class.* If $2^H$ divides $3^k+5$ and $k>=2H$, there is no meeting with *any* earlier power at clocks $a,b<=H$. To prove it, suppose there is one and put $d=k-j$. By rigidity, the two affine parity formulas have the same offset and the same slope when expressed in the common variable $y=3^k$, with lower input $y/3^d$. The equality must still hold when $y$ is replaced by $-5$. Both first parity words are preserved because $y equiv -5$ modulo $2^H$ and $3^d$ is odd. For rationals with odd denominator, parity is the parity of the numerator and each shortcut uses the same affine branch.

The high test orbit cycles through $-5,-7,-10$. For $d>=2$ the low test input $-5/3^d$ is greater than $-1$, and both branches preserve that lower bound. For $d=1$ it goes from $-5/3$ to $-2$ to the fixed point $-1$. No meeting is possible. Since $-5 equiv 3$ modulo 8, every dyadic block with $H=m+2$ and $m>=4$ contains such a $k$. These positive exponents are missed by the short comparison. Their convergence is a separate question.

#pagebreak()
= How long a complete induction would have to run

Even if every power of three reaches 1, there must be arbitrarily large exponents $k$ for which *every* meeting with an earlier power takes more than $k/2$ shortcuts on at least one arm.

Assume all powers converge. Let $a_k$ be the first time $3^k$ reaches 1 and $p_k$ its number of odd departures by that time. Define
$ I_k=a_k-2p_k-2k. $
Two additional steps at 1 make one visit around the shortcut cycle $1,2,1$, so computing $I_k$ at any later return to 1 gives the same integer. If $3^j$ and $3^k$ meet with the equal clocks and the count difference from page 3, continue both to a common visit to 1. The lower arm still has $k-j$ extra odd steps, giving $I_j=I_k$.

On positive integers an odd departure satisfies $2T(u)=3u+1<=4u$, while at an even departure $2T(u)=u$. Multiplying along the orbit to 1 gives
$ 2^(a_k)<=4^(p_k)3^k, quad I_k<=-k log_2 (4/3). $
Consequently $I_k$ takes a new strict minimum infinitely often. At such a minimum, equality with any preceding $I_j$ is impossible. Rigidity excludes all comparisons with both clocks at most $k/2$, proving the assertion. This permits choosing the earlier exponent and the two clocks separately for every input. A complete induction would need longer paths or a different inference at those exponents.

== Finite verification

An exact integer computation proved $P(k)$ for every $0<=k<=65536$. For each positive exponent it first compared its endpoint at 4,096 shortcuts against previously certified powers. Given $r=3^k mod 2^4096$, the parity formula expresses the endpoint numerator as $3^(k+p)+C$. Equal pairs $(k+p,C)$ give an exact meeting.

#align(center)[#table(columns:(auto,auto),inset:(x:12pt,y:5pt),stroke:0.35pt+rgb("#b9c9c9"),
  [*Certificate for a positive exponent*],[*Count*],
  [Meeting with an earlier power],[63,584],
  [Explicit orbit to 1 or 2],[1,952])]

The program evaluates sixteen shortcuts at a time by exact integer arithmetic. The longest of the latter certificates ended after 502,096 shortcuts, at exponent 65,402. The first visit of $3^65536$ to 1 occurs at ordinary step 753,339. Both counts are reproducible in Python. Lean 4.33.1 checks the local identities, the exponent reduction, rigidity, the missed classes and the obstruction to a complete half-exponent comparison. The asymptotic count uses the separately cited analytic theorem. The powers at unverified exceptional exponents remain the gap in the proposed induction.
