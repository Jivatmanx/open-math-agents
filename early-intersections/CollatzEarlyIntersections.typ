#set document(title: "Early intersections of neighboring Collatz trajectories", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.83in, top: 0.78in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#54696e"))[Collatz conjecture #h(1fr) Research note · 3 December 2026],
  footer: context align(right,text(size: 8pt,fill: rgb("#54696e"))[Early orbit intersections #h(0.7em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: 0.58em, spacing: 0.69em)
#show heading.where(level: 1): set text(size: 17pt, fill: rgb("#19474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 12pt, fill: rgb("#19474b"), weight: "bold")
#show link: set text(fill: rgb("#20646a"))
#let title(t) = block[#set par(justify: false)
  #text(size: 24pt,hyphenate:false,weight:"semibold",fill:rgb("#172c30"),t)]

#title[Early intersections of neighboring Collatz trajectories]

Let $C$ be the ordinary Collatz map, which halves even inputs and sends odd $x$ to $3x+1$. Include the starting value at time zero. The two clocks may be chosen independently.

*Ordinary-map theorem.* For every positive $n$ and every $j,k<=floor(log_2 n)$, if $C^j (n)=C^k (n+1)$ then $j=k$, and both paths have taken exactly the same number of odd steps. This is a pointwise result with an elementary proof. For example, 20 takes the path $20 -> 10 -> 5 -> 16$, and 21 takes $21 -> 64 -> 32 -> 16$. Both arrive on step three with one odd departure.

The best uniform additive extension for large starts is *three more steps*. Through $floor(log_2 n)+3$, the only exceptional starting positions are 1, 4 and 5. With four extra steps there are unequal-clock meetings for arbitrarily large $n$. These may revisit a state on an already shared orbit.

*Shortcut theorem.* Now let $T$ append one halving to every odd step, and let $o_j (x)$ count odd departures through $j$ shortcut steps. If $2^j<=n$, $2^k<=n$ and $T^j (n)=T^k (n+1)$, then $j=k$ and $o_j (n)=o_k (n+1)$, with the two exceptions in the table.

#align(center)[#table(columns:(auto,auto,auto,auto), inset:(x:12pt,y:4pt),stroke:0.35pt+rgb("#c4cfcf"),
  [*Starts*],[*Clocks* $(j,k)$],[*Shared value*],[*Path from the larger start*],
  [4, 5],[(0, 2)],[4],[$5 -> 8 -> 4$],
  [5, 6],[(0, 2)],[5],[$6 -> 3 -> 5$])]

Through $H=floor(log_2 n)$, every common shortcut value is therefore a meeting at equal clocks and equal odd counts for $n>=6$. The deadline matters. With starts 80 and 81 a shortcut meeting occurs at clocks 0 and 8, whereas $floor(log_2 80)=6$.

*Blocks and cycles.* For a shortcut block beginning at $n>=6$, if every member reaches a common value on some clock at most $H$, all those clocks and all those odd counts agree by applying the theorem to successive neighbors. In the shell $[2^H,2^(H+1))$ for $H>=3$, the number of adjacent pairs whose two shortcut paths remain disjoint through $H$ is therefore exactly the number of failed counted-fusion residues modulo $2^H$. The latter count has order $2^H/sqrt(H)$ by the published pair estimates. A counted merger persists, and translating both inputs by $2^H$ preserves the test. #link("https://doi.org/10.5281/zenodo.23268751")[Leen, Exact rates in Collatz synchronization.] #link("https://arxiv.org/abs/2611.39424")[Petojević and Tamura, Coalescence of orbits.]

The same proof allows both inputs to be $n$. Its two candidate small exceptions have no self-intersection. Hence $n,T(n),dots,T^H (n)$ are all distinct. In particular every member $x$ of a positive cycle of shortcut period $l$ satisfies $x<2^l$.

The fixed-clock affine-cylinder criterion already shows that for fixed unequal clocks there are only finitely many integer solutions. The shortcut theorem classifies them when the clocks are allowed to grow up to the stated boundary. The result on smaller starts on the last page addresses a different quantifier and permits a wider range of starting values. #link("https://rstation.ai/problems/collatz/papers/287")[Deterministic pair-synchronization horizons, paper 287, Section 2.]

#pagebreak()
= A small gap between two powers

*Lemma.* For positive $b$ and nonnegative $a$, the inequality
$ 0<2^a-3^b<2(3/2)^b $
has exactly the solutions $(a,b)=(2,1),(5,3),(8,5)$.

The inequality puts $2^a$ strictly between $3^b$ and $2 dot 3^b$. Thus only $a=floor(log_2 (3^b))+1$ can occur. For $1<=b<=255$, test this single exponent by the integer comparison $(2^a-3^b)2^b<2 dot 3^b$. The successful differences are 1, 5 and 13. This finite table is checked by the Lean kernel and independently by the Python replay.

For $b>=256$ the same interval implies $a<=2b$. Use Rhin’s effective lower bound for the nonzero linear form $a log 2-b log 3$. In the form stated by Waldschmidt, its absolute value is at least $max(a,b)^(-13.3)$ when $max(a,b)>=2$. All unqualified logarithms are natural. The weaker exponent 14 thus gives
$ frac(1,(2b)^14) <= log(frac(2^a,3^b)) <= frac(2^a-3^b,3^b). $
For $b>=256$ one has $2(2b)^14<=2^b$. Verify the starting value directly and note that $(257/256)^14<2$, so the left side increases by a factor below two at each subsequent increment. These inequalities contradict the proposed strict upper bound. #link("https://doi.org/10.1007/978-1-4757-4267-1_11")[Rhin, Approximants de Padé et mesures effectives d’irrationalité.] #link("https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf")[Waldschmidt, Linear independence of logarithms of algebraic numbers, chapter 12.]

== An envelope for a genuine path

If a path from $x$ reaches $y$ in $J$ steps with $p$ odd departures at positions $i_1<dots<i_p$, numbered from zero, then
$ 2^J y=3^p x+A, quad A=sum_(r=1)^p 3^(p-r)2^(i_r). $
Placing the odd departures as late as possible maximizes this numerator and gives $A+2^J<=2^(J-p)3^p$. The formula also implies $A>0$ when $p>0$. These facts can equivalently be proved by appending the last parity bit.

For either neighboring input $x=n+epsilon$, $epsilon in {0,1}$, absorb $3^p epsilon$ in a shifted numerator $u$. Then
$ 2^J y=3^p n+u, quad 0<=u, quad u+2^J<=3^p dot (1+2^(J-p)). $
We will use $u<=3^p 2^J$, strictly if $J>0$. When $p=0$, $u<=1$. For $p>=1$ use $1+2^(J-p)<=2^J$ in the displayed inequality. If $p>0$ then also $u>0$. This envelope works when the two inputs are identical as well.

#pagebreak()
= Proof of the two-clock classification

Let $J>=K$ be the two clocks in decreasing order. Either input may be the one on the longer path. Write $p,q$ for the corresponding odd counts and $u,v$ for the shifted numerators. Put $a=J-K$. Equality of the endpoints gives
$ 3^p n+u=2^a dot (3^q n+v), quad 2^J<=n. $
If $p<=q$, the coefficient on the right is an integer multiple of $3^p$. Unless $a=0$ and $p=q$, that multiple is at least two. This would give $u>=3^p n>=3^p 2^J$, contradicting the strict envelope for $J>0$. The case $J=0$ already has equal counts and clocks.

Now let $b=p-q>0$. If $3^b>2^a$, the excess on the left is at least $3^q n+u$ with $u>0$, so $v>3^q 2^K$, also impossible. Equality of these powers is excluded by divisibility by 3. Thus $D=2^a-3^b>0$, $a>b$, and $u=3^q D n+2^a v$. The envelope gives
$ (3^q D+1)2^J <= 3^p dot (1+2^(J-p)). $
Discard the positive term $2^J$ on the left and cancel $3^q$. Using $1+2^(J-p)<=2 dot 2^(J-p)$ gives $D 2^p<2 dot 3^b$. Alternatively use $J-p=(K-q)+(a-b)$ and $1+2^(J-p)<=2^K dot (1+2^(a-b))$ to obtain
$ D 2^a < 3^b dot (1+2^(a-b)). $
The first inequality implies the preceding power-gap lemma’s hypothesis. The second rules out $(5,3)$ and $(8,5)$, which would require $160<135$ and $3328<2187$, respectively.

In the remaining case $a=2,b=1,D=1$ we have $2^p<6$, so $p<=2$. If $q=1$ and $p=2$, the full envelope would require $16 dot 2^K<=9(1+2^K)$ with $K>=1$. Hence $q=0,p=1$. Now $u>=n$ and $u+2^J<=3(1+2^(J-1))$, giving
$ 2^J<=n<=3+2^(J-1). $
Consequently $J=2,K=0$, and $n$ is 4 or 5. Direct iteration gives exactly the two oriented meetings on page 1. Direct iteration also excludes both candidates if the two starting values coincide.

#pagebreak()
= The ordinary map needs no logarithm estimate

Suppose the two ordinary paths reach the same integer $y$ by the stated deadline. A raw odd step produces an even number, so a prefix is either aligned to shortcut time or ends immediately after the odd operation of a shortcut step. If $y$ is even and at least four, append one ordinary halving to both paths. Otherwise both were already aligned. This gives a common shortcut endpoint, with the same number of odd steps on each respective path as before padding.

Both new shortcut clocks still obey the original bound $H$. For a padded path with at least one odd departure, the extra halving is offset by combining each odd operation with its following halving. For a padded path with zero odd steps, the source was $2^h y<=n+1$ where $h$ is its original clock. Since $y>=4$, one has $2^(h+1)<=n$. This covers the only case where inserting a halving increases a pure-halving shortcut clock.

In the notation of the preceding page, the later shortcut path now satisfies the stronger bound $2^(J+p)<=2n$: its ordinary length after padding is $J+p$ and is at most $H+1$. In the only unresolved case, $3^q D n<=u$ and the shifted-numerator envelope gives
$ 3^q D n < 2 dot 3^p 2^(J-p). $
Combining this with the stronger clock bound and cancelling powers gives $D 4^p<4 dot 3^b$. As $D>=1$ and $p>=b$, it follows that $4^b<4 dot 3^b$. Already $4^5>=4 dot 3^5$, and the inequality persists for larger exponents. Consequently $b<=4$. Checking the four possible exponents in the power-gap lemma suffices, using only integers. The remaining classification on the preceding page applies unchanged.

For $n>=6$ the aligned clocks and odd counts must agree. Their sums are the two ordinary clocks plus the same padding, so the original clocks also agree. The ordinary paths for $1<=n<=5$ have deadlines at most two and direct evaluation gives no exception.

== Verification and scope

Lean 4.33.1 checks the ordinary-map theorem for all positive inputs without any additional number-theory hypothesis. For the unrestricted shortcut theorem the named real-logarithm inequality is an explicit input. The kernel checks its arithmetic consequences, the two exceptional paths, and the shortcut theorem without that input for all clocks at most 255. The finite replay tests every pair of clocks for the first 131,071 neighboring starts. At $H=16$ it finds 40,295 disjoint shortcut pairs in the shell of 65,536 starts, exactly matching the counted failures.

#pagebreak()
= Why three additional ordinary steps are possible

Write $H=floor(log_2 n)$ and now allow ordinary clocks through $H+3$. We prove the result for $H>=18$ and give the finite check below that threshold. Pad both paths by a halving if their shared state is even and at least four, as on the preceding page. The resulting shortcut meeting is at a common $y$ with clocks $j,k$ and counts $p,q$. If these clocks and counts agree, so do the original ones. Otherwise their slopes are different. We have $j+p,k+q<=H+4$. Put $R=max(p,q)$.

Since the path of grade $R$ starts at least at $2^H$, its common endpoint obeys $y>=6^R/16$. Also $n>=4^R/16$, since a shortcut clock is at least its odd count. The additive correction on either path is between zero and $(3/2)^R-1$. If $U$ is the larger homogeneous slope divided by the smaller, comparison with the common endpoint gives, whenever the denominator is positive,
$ U <= frac(1+1/n,1-((3/2)^R-1)/y). $
Every unequal ratio satisfies $U>=1+3^(-R)$. Indeed, a ratio near one compares a power of two with a power of three of exponent at most $R$, and their positive integer difference is at least one. Ratios with the two factors on the same side are at least two.

For $R>=16$ the upper bound is at most $(1+16/4^R)/(1-16/4^R)<1+3^(-R)$, since $4^R>16(2 dot 3^R+1)$. For $4<=R<=15$ compare $(1+min(1/64,16/4^R))/(1-16/4^R)$ with the minimum unequal ratio of $2^a$ and $3^b$, $b<=R$. In each of these twelve cases the minimum is strictly greater. Only $a<=2R+1$ need be checked, and the replay uses exact fractions. Thus $R<=3$. Its minimum unequal ratio is at least $9/8$. If $y>=25$, the upper bound would be at most $(65/64)25/(25-19/8)<9/8$. We conclude $y<=24$.

Both shortcut clocks are consequently at least $H-4>=14$, since reaching $y$ from at least $2^H$ takes at least $H-log_2 y$ steps. In every one of the 8,192 binary residues, two adjacent starts whose first thirteen shortcut steps each use at most three odd departures have the same state and count at step thirteen. This exact finite test transfers to every integer lift: adding $2^13 z$ adds $3^p z$ to the endpoint when the count is $p$ and preserves all thirteen bits.

Thus the two paths have already merged in ordinary time with equal counts before or at the earlier original meeting clock. They had at least one odd departure when they merged, since adjacent integers cannot both begin with even steps. The following page excludes an unequal-clock repeat this early.

#pagebreak()
= Ruling out a repeat, and the sharp example

For any positive state $z$ returning to itself after $l>0$ ordinary steps,
$ z < (3/4) 2^l. $
To see this, let $r$ be its odd count, $e=l-r$ its halving count and $s_i$ the number of halvings before its $i$th odd step. A positive cycle has $r>=1$, and $s_i<=e-r+i$ since successive odd departures have a halving between them. The ordinary affine equation reads
$ (2^e-3^r)z=sum_(i=1)^r 3^(r-i) 2^(s_i) <= 2^(e-r+1)(3^r-2^r). $
Here $e>=r$ because the word returns to its starting state and odd departures cannot be adjacent even around its boundary. The positive integer factor on the left is at least one. Divide by $2^l$. The resulting upper bound $2((3/4)^r-(1/2)^r)$ is strictly below $3/4$, by direct calculation for $r=1,2,3$ and by $2(3/4)^4<3/4$ for $r>=4$.

Now let $z$ be the original shared state. If the ordinary clocks agree, their odd counts agree because the paths had already merged with equal counts. If they differ by $l>=1$, the common future gives a return of length $l$ at $z$. The earlier occurrence is by ordinary time $h<=H+3-l$, and it has at least one odd departure. The multiplicative part of its path gives
$ z>=6 n/2^h >= 6 dot 2^(l-3)=(3/4)2^l, $
where $2^(l-3)$ here denotes a real power, including for $l=1,2$. This contradicts the return bound.

For $1<=n<2^18$ the replay directly compares all pairs of ordinary clocks through $H+3$. Exactly the starting positions 1, 4 and 5 admit a meeting with different clocks or counts. For example, 1 and 2 meet at clocks 0 and 1, and the ordinary paths $5 -> 16 -> 8 -> 4$ and $6 -> 3 -> 10 -> 5$ give the other two exceptions. This finite check and the preceding argument together prove the extension.

*Four additional steps.* For any odd $s>=3$ put $r=(2^s-2)/3$ and $n=8r+4$. Both $n$ and $n+1$ reach $3r+2=2^s$ after four ordinary steps. Here $H=s+1$. Both reach 4 on step $H+1$, and the cycle $4 -> 2 -> 1 -> 4$ returns them to 4 on step $H+4$. Comparing the first occurrence on one path with the second on the other gives unequal clocks for unbounded $n$. This establishes sharpness for the assertion about *every* intersection. These two starts were already on a common path.

The proof of the extension through $H+3$ uses the written argument and the exact finite replay. The original $H$ theorem and this infinite sharpness family are also checked in Lean.

#pagebreak()
= Where a smaller starting value could meet the orbit

One way to disprove minimality of a hypothetical counterexample $n$ is to find a smaller positive $m$ whose path meets its path. At a first descent one already has a smaller state. The following restriction concerns meetings at or above $n$ and applies to genuine paths regardless of their eventual fate.

Choose an integer clock budget $M$, and let $e$ be the least nonnegative integer with $3^(M-e)<=2^M$, taking $e<=M$. Equivalently $e=ceil((1-log_3 2)M)$. Write $W=2^e$ and assume $2W<=n$. For any path of at most $M$ steps from $x<=n$ to $y>=n$, the number of even departures is at most $e$. Indeed, if its length and odd count are $j,p$ and $j-p>=e+1$, then $(3/2)^p<=(3/2)^(M-e)<=W$. Its multiplier is $3^p/2^j<=1/2$, and its additive correction is at most $(3/2)^p-1$. This would give $y<=n/2+W-1<n$.

Suppose $n$ and $m<=n$ reach the same $y>=n$ at clocks $j,k<=M$, with odd counts $p,q$. Dividing the path numerators by their respective powers of three gives source corrections $0<=u,v<W$. Hence
$ m+v=lambda(n+u), quad lambda=2^(k-j) 3^(p-q), $
$ lambda n<m+W, quad m<lambda(n+W). $
There are at most $(2M+1)^2$ possible ratios, and $lambda<1+W/n<=3/2$. Every candidate $m$ therefore lies within $2W$ of one of these explicit centers $lambda n$. When $lambda=1$ both clocks and counts agree and $n-m<W$. For $M=floor(log_2 n)$ this confines a search over smaller inputs to $O((log n)^2 n^(1-log_3 2))$ integer positions, regardless of whether any candidate actually works.

*A finite example.* Take $M=70$ and $n>=2^70$. Here $e=26$. Across the nonidentical ratios the nearest multiplicative factor to one, using the larger over the smaller, is $2^65/3^41>1011/1000$. Exhaustion of the 5,040 nonzero exponent pairs $0<=a,b<=70$ verifies it using integer arithmetic. Powers with exponents of the same sign in $lambda$ are at least a factor two apart from one. If $n-m<=n/100$ the source bounds put both $lambda$ and $1/lambda$ below $(n+W)/(0.99n)<1011/1000$. This forces $lambda=1$. Consequently the entire range
$ 67,108,864 <= n-m <= n/100 $
is excluded, with *either* choice of the two clocks through step 70.

More generally, for fixed $0<gamma<1/(1-log_3 2)$ and $M=floor(gamma log_2 n)$, Rhin’s bound separates the distinct ratios from one by at least a constant times $M^(-14)$. Thus for large $n$ a meeting above $n$ cannot have $2n^(gamma(1-log_3 2))<=n-m<=c_gamma n/(log n)^14$ for a suitable $c_gamma>0$.

A proof of Collatz still requires a descent or a successful meeting for every possible least counterexample. Even 8 and 9 have disjoint ordinary paths through their three-step deadline. Both eventually reach 1.
