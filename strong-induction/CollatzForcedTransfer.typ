#set document(title: "Following a fixed Collatz transfer witness", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.84in, top: 0.82in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53696a"))[Collatz conjecture #h(1fr) Research note · 4 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53696a"))[Fixed transfer witnesses #h(0.6em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 11.8pt)
#set par(justify: true, leading: 0.60em, spacing: 0.74em)
#show heading.where(level: 1): set text(size: 19pt, fill: rgb("#18474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 13pt, fill: rgb("#18474b"))
#show link: set text(fill: rgb("#20646a"))

= Following a fixed Collatz transfer witness

Let $T$ halve an even input and send odd $n$ to $(3n+1)/2$. Write $G(n)$ if the orbit of $n$ reaches 1. Fix $z equiv 2$ modulo 3 and a witness $T^m (z)=1$. Set $X_i=T^i (z)$ and $Y_i=T^i (9z+2)$. The directed-transfer theorem identifies universal convergence with proving $G(Y_m)$ for every such witnessed input. Indeed, $G(Y_0)$ and $G(Y_m)$ are equivalent. The transition below is exact at every step. Its terminal conclusion remains open in general. #link("https://github.com/Jivatmanx/open-math-agents/blob/0087a22c589a073b29aedef5bcf8a830037388d8/strong-induction/CollatzStrongInduction.lean")[Directed transfer and valuation lemmas.]

== Every branch in the known path

At the first step, even $z$ gives $Y_1=9X_1+1$ with $X_1 equiv 1$ modulo 3. Odd $z$ gives $Y_1=9X_1-1$ with $X_1 equiv 8$ modulo 9. At the next step the complete alternatives are

#align(center)[#table(columns:(auto,auto,auto,auto),inset:(x:12pt,y:4pt),stroke:0.35pt+rgb("#b9c9c9"),
 [*$z$ mod 12*],[*$X_1$*],[*$X_2$*],[*$Y_2$*],
 [$8$],[even],[$2$ mod 3],[$27X_2+2$],
 [$2$],[odd],[$2$ mod 9],[$3X_2-1$],
 [$5$],[even],[$4$ mod 9],[$27X_2-1$],
 [$11$],[odd],[$26$ mod 27],[$3X_2-2$])]

For all later steps let $p,q$ count the odd departures already taken by $X,Y$ and keep the integer $C=3^p Y-3^(q+2)X$. Initially $p=q=0$ and $C=2$. With $e=X mod 2$, the actual upper parity is $f=(e+C) mod 2$. The new counts are $p+e,q+f$, and
$ 2C'=3^(e+f)C+3^(p+e) f-3^(q+f+2)e. $
This follows by substituting $2T(X)=3^e X+e$ and $2T(Y)=3^f Y+f$. Both states remain units modulo 3. The fixed-order formula works even if $2+q-p$ is negative. At $z=14$ the two states at clock four are 26 and 8, with $p=3,q=0$, so the relative exponent is already $-1$.

There is also an exact description at each depth $t$. Write $z=r+2^t n$, $0<=r<2^t$, and retain precisely the nonnegative $n$ satisfying $r+2^t n equiv 2$ modulo 3. Then $p=Q_t (r)$, $q=Q_t (9r+2)$, and the reachable pairs in that class are
$ (T^t (r)+3^p n, quad T^t (9r+2)+9 dot 3^q n). $
Here $Q_t$ counts odd departures. This is the binary parity formula on both inputs. An actual lower witness additionally requires the first entry of this pair to equal 1 at clock $m$. Its upper entry is then exactly $(3^(q+2)+C)/3^p$.

#pagebreak()
= What happens on a rejected bit

In the earlier refinement the endpoints are oriented as $V=3^d U+c$, $d>=0$. With odd $c$ and $d>=1$, the selected step was $U$ odd, $V$ even. If the fixed input instead gives $U$ even, then $V$ is odd and the true new relation is
$ V'=3^(d+1)U'+(3c+1)/2. $
If $c$ is even, both arms have the same parity. An even departure on each arm halves $c$. An odd departure on each arm replaces it by $(3c+1-3^d)/2$. If $c$ is odd and $U$ is odd, $V$ is even and the new level is $d-1$ with offset $(c-3^(d-1))/2$. At $d=0$ on this branch one may exchange the arms to write $U'=3V'+(1-3c)/2$. Alternatively use the fixed-order integer $C$ on page 1. #link("https://github.com/Jivatmanx/open-math-agents/blob/0087a22c589a073b29aedef5bcf8a830037388d8/strong-induction/CollatzExponentRefinement.lean")[Refinement by selecting input digits.]

One actual descent follows from the signs. If $V<3^d U$, $e=U mod 2$, $f=V mod 2$ and $d'=d+f-e>=0$, then
$ 2(3^(d')T(U)-T(V))=3^f dot (3^d U-V)+3^(d')e-f>0. $
At a drop to $d'=0$, the target is strictly below the current known state. This proves convergence if all positive starts below that known state have been proved convergent. Convergence of the known state alone supplies no such size induction hypothesis.

For the fixed exponent $k=3$ compare $28=3^k+1$ and $27=3^k$. At time five the endpoints are 26 and 71, with $71=3 dot 26-7$. The algorithm would request an odd step on the lower-count arm at 26. The actual transition gives 13 and 107, with $107=9 dot 13-10$. A different-clock comparison closes this case because $T^64 (27)=20=T^7 (9)$. This is compatible with the short-clock obstruction.

Every $k equiv 1939$ modulo 4096 follows this rejected choice and nevertheless has a same-clock induction step at time 14. Modulo $2^14$ its power is 13,787. Both 13,787 and 13,788 land on 614 in fourteen shortcuts using six odd departures. Thus on a lift by $2^14 v$ the common endpoint is $614+729v$. Modulo 64 the original residue is 27, so the first six parities are those of the fixed example. This assertion gives an implication from the preceding power. The earlier theorem excluding a uniform $k/2$ bound for all exponents still applies. #link("https://github.com/Jivatmanx/open-math-agents/blob/0087a22c589a073b29aedef5bcf8a830037388d8/strong-induction/CollatzPowers.lean")[Meeting-time obstruction.]

== A genuine terminal obstruction

Fix $a=6j+2$, $j>=1$, and $w=(2^a-1)/3$. Then $w equiv 1$ modulo 6 and $z=2w$ is eligible. The lower arm halves to $w$, takes one odd departure and reaches 1 at $a+1$. The upper arm halves to $3(3w)+1$, which has the same next shortcut as odd $3w$. Since $3w=2^a-1$, its first $a$ shortcuts are all odd and end at $3^a-1$. Thus at the lower first arrival the upper state is $3^a-1$ for unbounded $a$. The fact that the induction parameter is zero does not settle those states.

#pagebreak()
= A terminal bound from two independent clocks

Use the odd-to-odd map $S(v)=(3v+1)/2^(v_2 (3v+1))$. For fixed positive odd starts $X_0,Y_0$, put $X_i=S^i (X_0)$ and $Y_i=S^i (Y_0)$. Let $A_i,B_i$ be their respective cumulative numbers of shortcut steps, with $A_0=B_0=0$. Set $D_i=B_i-A_i$ and
$ Z_i=2^(D_i) frac(Y_i,X_i). $
The division counts need not agree. The two odd-step equations give an exact convex combination
$ Z_(i+1)=frac(3 X_i,3 X_i+1) Z_i+frac(1,3 X_i+1) 2^(D_i). $
Consequently $Z_n$ lies between the smallest and largest of $Y_0/X_0,2^(D_0),dots,2^(D_(n-1))$. Each identity uses the parities actually observed on the two paths.

If $X_n=1$, this proves the following sufficient terminal test at any clock. Suppose $Y_0/X_0<=K dot 2^(D_n)$ and $2^(D_i-D_n)<=K$ for all $i<n$. Then $Y_n<=K$. A verified convergence interval through $K$, or a strong induction hypothesis through $K$, proves $G(Y_0)$. For $n>=1$ and $K=4$ this forces $Y_n=1$, because it is odd and no odd successor is divisible by 3.

For $z=2 dot 4^s w$ with odd $w equiv 1$ modulo 3, take $X_0=w$ and $Y_0=3^(s+1)w$. Indeed $9z+2$ halves to $4^s dot (9w)+1$ and reaches $3^(s+2)w+1$ in another $2s$ shortcuts. This is the ordinary odd image of $Y_0$. In particular $w=1$ leaves the powers-of-three conjecture itself. For odd $z$ one may instead use $X_0=z$, $Y_0=9z+2$. For $z=4^(s+1)w$ use $X_0=w$, $Y_0=2 dot 3^(s+2)w+1$ by the even-valuation identity.

The terminal test need not hold. In the one-odd-departure family on page 2, compare $w$ to $3w$. The first odd-to-odd step takes $w$ to 1 using $a$ halvings and $3w$ to $3 dot 2^(a-1)-1$ using just one. Thus $D_1=1-a$, which is unbounded below. These are fixed, fully specified inputs.

More generally write $3w+1=2^a u$ with $u$ odd. Define $M(c)=c/2$ for even $c$ and $(3c-1)/2$ for odd $c$. After $a$ shortcuts the low cofactor has reached $u$. Its partner $3^(s+1)w$ reaches
$ 3^(s+q) u-M^a (3^s), $
where $q$ counts the odd departures of $M$ from $3^s$ through those $a$ steps. This follows from $3^(s+1)w+3^s=2^a 3^s u$. When an actual positive state and a magnitude $c$ have even sum their parities agree. The sum halves on an even step and is multiplied by $3/2$ on an odd step. Iteration proves the formula. On the page-2 family, $s=1$ gives the terminal $3^(a-1)-1$ for the full transfer and $s=2$ gives $3^(4j+3)-7$. For the latter, the magnitude orbit from 9 is $9,13,19,28,14,7,10,5,7,dots$.

#pagebreak()
= Convergent families with a variable cofactor

For every prescribed $d>=1$ and every prescribed odd residue of $w$ modulo a power of two, there are infinitely many actual $w equiv 1$ modulo 3 with those bits such that
$ w,3w,dots,3^d w $
all reach a *common power of two* after one common finite number of shortcuts. Here $d$ is fixed in advance, and the construction produces cofactors in the prescribed residue. The terminal test of page 3 applies to a cofactor already fixed.

To construct the family, handle $j=1,dots,d$ in order. Apply the proved prefix-completion theorem to the pair $3^j w,3^j w+1$. Multiplication by $3^j$ is invertible modulo every power of two, so a successful lift specifies a compatible refinement of the cofactor residue. Since $3^(j-1)w$ is odd and its first shortcut equals that from $3^j w+1$, this joins the successive multiples. At all later clocks the smaller has one extra odd departure. Earlier joins survive every refinement. #link("https://github.com/Jivatmanx/open-math-agents/blob/0087a22c589a073b29aedef5bcf8a830037388d8/strong-induction/CollatzExponentRefinement.lean")[Binary-prefix completion theorem.]

At the final clock $H>=1$ write $w=r+2^H n$. If the representative $r$ has endpoint $A$ and odd count $p$, the common endpoint on the whole cofactor class is $A+3^p n$. The initial $r$ is odd, so $p>=1$ and $A$ is coprime to 3. Choose $n_0$ modulo 3 so that $r+2^H n_0 equiv 1$ modulo 3. Solve
$ 2^E equiv A+3^p n_0 quad ("mod" 3^(p+1)). $
This is possible since 2 generates the units modulo $3^(p+1)$. Indeed $v_3 (4^(3^i)-1)=i+1$ by successive cubing, and odd powers of 2 are 2 modulo 3. Every sufficiently large $E$ in the resulting exponent class gives $n=(2^E-A)/3^p>=0$. It gives the required cofactor and a proof of convergence for every member of the finite list.

For instance take $E=7+54j$ and $w=23+32(2^E-20)/27$. The numbers $w$ and $3w$ reach $2^E$ in five shortcuts. Indeed the representatives 23 and 69 reach 20 in five steps using three and two odd departures, respectively, and $2^E equiv 47$ modulo 81. This supplies positive, convergent examples of the directed transfer with $z=2w$.

*Exact computation.* For each of the 33,333 eligible $z<=100000$ the replay used the first visit of $z$ to 1. At that clock 11,474 upper arms were at 1 and 31,750 were at most $2^17$. The largest observed upper endpoint was 970,516,106 at $z=80981$ and clock 34. For the two-clock test it used every $w equiv 1$ modulo 6 up to 2,000 and $1<=d<=8$. Of 2,672 pairs $(w,3^d w)$, the maximum principle certified 2,301 at $K=2^17$ and forced 40 endpoints to 1 at $K=4$. The program also tested 512 fixed power pairs and 96 symbolic cofactor lists.

Lean checks the forced carry, congruences, terminal criterion, explicit witnesses and lifting of a completed cofactor list. The general existence construction uses the preceding refinement theorem and the elementary unit-group calculation above. The unresolved implication is $G(Y_m)$ for every reachable terminal with $X_m=1$.
