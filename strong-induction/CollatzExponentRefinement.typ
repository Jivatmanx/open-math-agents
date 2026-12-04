#set document(title: "Induction inside every exponent progression", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.82in, top: 0.83in, bottom: 0.74in),
  header: context text(size: 8pt, fill: rgb("#53696a"))[Collatz conjecture #h(1fr) Research note · 4 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53696a"))[Exponent progressions #h(0.6em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 12pt)
#set par(justify: true, leading: 0.59em, spacing: 0.73em)
#show heading.where(level: 1): set text(size: 19pt, fill: rgb("#18474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 13.5pt, fill: rgb("#18474b"))
#show link: set text(fill: rgb("#20646a"))

= Induction inside every exponent progression

Let $P(k)$ mean that $3^k$ reaches 1 under Collatz, and let $T$ halve an even number and send odd $x$ to $(3x+1)/2$. In *every* exponent progression of positive modulus one can construct a full subprogression on which $P(k-1) ==> P(k)$ for positive $k$. If $h>=3$ low binary digits of the starting value $3^k$ have already been prescribed, at most $13h+13$ total shortcuts suffice for the constructed subprogression.

The argument compares $x=3^k$ and $x+1$. After one step the latter shares the orbit of $3^(k-1)$ because $T(x+1)=(x+1)/2=T(3^(k-1))$. Thus a common future of the two neighbors closes the exponent induction step.

== Eight additional congruence classes

In each row, $3^k=r+2^t z$, and the two neighbors reach $c+3^p z$ at clock $t$. The eight rows are disjoint from the two explicit families of the preceding note. Each row lies in a different residue modulo 8. #link("https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=1207082")[Previous families, note 1207083.]

#align(center)[#table(columns:(auto,auto,auto,auto,auto),inset:(x:10pt,y:4.2pt),stroke:0.35pt+rgb("#b9c9c9"),
 [*Class of $k$*],[*Clock $t$*],[*Residue $r$*],[*Endpoint $c$*],[*Odd count $p$*],
 [240 mod 256],[10],[193],[47],[5],
 [121 mod 128],[9],[291],[47],[4],
 [626 mod 2048],[13],[4297],[128],[5],
 [443 mod 512],[11],[315],[38],[5],
 [20 mod 64],[8],[145],[47],[4],
 [469 mod 512],[11],[947],[38],[4],
 [198 mod 256],[10],[473],[38],[4],
 [151 mod 256],[10],[587],[47],[4])]

For the previously missed case $k equiv 3$ modulo 4, the fourth and eighth rows cover examples of both odd residues 3 and 7 modulo 8. In the eighth row the two paths are
#align(center)[#text(size:10.3pt)[$587 -> 881 -> 1322 -> 661 -> 992 -> 496 -> 248 -> 124 -> 62 -> 31 -> 47$]]
#align(center)[#text(size:10.3pt)[$588 -> 294 -> 147 -> 221 -> 332 -> 166 -> 83 -> 125 -> 188 -> 94 -> 47$]]
Each takes four odd steps. On any lift by $2^t z$, the same parity choices add $3^p z$ to the endpoint. The four relevant powers are $3^151 equiv 587$ modulo 1024, $3^256 equiv 1$ modulo 1024, $3^443 equiv 315$ modulo 2048, and $3^512 equiv 1$ modulo 2048. Only rows 1, 2 and 5 could share a residue modulo 8 with the previous families. The odd parts of $k$, $k-1$ and $k$ there are respectively 7, 7 and 5 modulo 8, whereas the previous tests at those valuations require 5, 5 and 7. The eight rows therefore add density $81/2048$, bringing this explicit union to $209/2048$.

#pagebreak()
= Constructing a successful continuation

Fix a starting residue $r$ modulo $2^h$ and compare $r+2^h n$ with $r+1+2^h n$. At time $h$ their values are $A+3^p n$ and $B+3^q n$. Here $A,B$ are the endpoints from $r,r+1$, and $p,q$ count odd departures. Each further choice of a binary input digit can prescribe the next parity on either chosen arm. Indeed, the two candidate lifts differ at the current endpoints by their respective odd slopes.

Orient the arms so that the lower-count arm is $X$ and the higher-count arm is $Y$. Throughout the current class,
$ Y=3^d X+c, quad d=q-p>=0. $
The integer $c$ may have either sign. When the counts agree the labels may be exchanged. The use of these comparison coordinates and the equal-count offset descent is related to the work of Petojević and Tamura. The construction here places the selected continuation back in the prescribed progression of powers of three. #link("https://arxiv.org/html/2611.39424v1")[Coalescence of orbits, Sections 11–12.]

*Removing one unit of count difference.* For $d>=1$ set $v=v_2 (3^d-1)$. If $2^(v+1)$ does not divide $c$, take both arms even $v_2 (c)<=v$ times, until the offset is odd. This includes an already odd $c$. If $2^(v+1)$ divides $c$, take both arms odd once. The offset becomes $(3c+1-3^d)/2$, whose binary valuation is exactly $v-1$. Take both arms even a further $v-1$ times. In both cases there is now an odd offset $b$. Choose $X$ odd and $Y$ even. Their next values satisfy
$ Y'=3^(d-1) X'+(b-3^(d-1))/2. $
This round takes at most $v+1$ steps. Repetition makes $d=0$.

*Closing the remaining gap.* Exchange labels if necessary and write the pair as $X,X+c$ with $c>=0$. Equality finishes the proof. For positive even $c$, choose both arms even, leaving offset $c/2$. For odd $c$, write $3c+1=2^v w$ with $w$ odd and $v>=1$. Choose $X$ even and $X+c$ odd. The new relation has slope 3 and offset $(3c+1)/2$. Choose both even $v-1$ times, then the lower-count arm odd and the other even. The counts are equal again and the new offset is
$ c'=(w-1)/2=(3c+1-2^v)/2^(v+1). $
It is nonnegative and strictly less than $c$. Descent on this integer reaches zero. Since the total odd counts are then equal, the meeting persists on the entire resulting binary residue class.

For $h>=3$ the powers of three modulo $2^h$ run exactly through the residues 1 and 3 modulo 8, with period $2^(h-2)$. For each $j>=3$, $3^(2^(j-2)) equiv 1+2^j$ modulo $2^(j+1)$, as follows by repeated squaring from $3^2=9$. Hence each chosen next input bit selects one of two exponent lifts. For a general modulus, keep the odd part of the prescribed exponent congruence by the Chinese remainder theorem.

#pagebreak()
= How much refinement is needed?

Let the original binary precision be $h$ and the initial count difference $D<=h$. The rounds in the first phase take at most
$ sum_(d=1)^D (1+v_2 (3^d-1)) = 2D+2e+v_2 (e!) <=4h, quad e=floor(D/2). $
The valuation is 1 for odd $d$ and $3+v_2 (d/2)$ for even $d$. The latter follows by factoring successive differences of squares. The sum of $v_2 (j)$ over $1<=j<=e$ is at most $e$, by counting multiples of each power of two.

For an initial representative $z<=2^h$ with $p$ odd departures, $T^h (z)<=2 dot 3^p$. To see this, divide the cleared affine formula by $3^p$. Its additive terms have the form $2^i/3^j$ with distinct $0<=i<h$ and $j>=1$, so their sum is below $2^h$. Both initial endpoint representatives are nonnegative, giving $abs(c)<=2 dot 3^h$. In a round at level $d$, the possible simultaneous odd step has offset bounded by $(3 abs(c)+3^d)/2$, and the final step halves the offset after subtracting $3^(d-1)$. Thus the absolute offset increases by at most $3^d$ per round. At level zero the absolute gap $C$ is at most $2 dot 3^h+sum_(d=1)^D 3^d < 4 dot 3^h$.

If $C>0$, let $C_f$ denote the last positive gap in the equal-count phase. A nonterminal odd round of length $v+1$ satisfies $2^(v+1)c'<3c$ and $c'<3c/4$. The number $J$ of such rounds is at most $frac(log_2 C, log_2 (4/3))$. The even rounds halve the gap exactly. Telescoping bounds the time before the last round by $log_2 (C/C_f)+J log_2 3$. The last round costs $1+log_2 (3C_f+1)<=3+log_2 C_f$. Altogether this phase costs at most $3+5 log_2 C$, using $3^5<2^8$. Adding the initial $h$ steps and the at most $4h$ earlier steps gives the stated total of $13h+13$. If $C=0$ this last phase is empty.

== A family of previously obstructed prefixes

For every $m>=2$, prescribe $v_2 (3^k+5)=3m$. This is a nonempty progression of exponents $3$ modulo 4. Write $3^k=8^m w-5$ with odd $w$. In the first $3m$ steps, the first arm takes $2m$ odd departures because $8v-5$ goes via $12v-7,18v-10$ to $9v-5$. Its neighbor starts at $4(2^(3m-2)w-1)$ and takes two even steps followed by $3m-2$ odd steps. The count difference at that clock is $m-2$. For $m>=3$, a counted meeting needs at least $m-2$ further steps. Nevertheless, applying the construction to the $h=3m+1$ prescribed bits gives a successful subprogression in each exact valuation class in at most $39m+26$ total steps.

For $m=3$ the constructor gives $k equiv 1419$ modulo 32768 and a meeting in 17 steps. The Lean source checks the existence of completions, the lift to arbitrary exponent progressions, and all eight tabulated induction steps. The length estimate above applies to the accompanying Python construction. A refinement selects a subclass. Universal convergence still requires a valid inference for each fixed exponent that avoids the successful subclasses.
