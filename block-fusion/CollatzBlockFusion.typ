#set document(title: "A logarithmic bound for synchronization of consecutive Collatz trajectories", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.85in, top: 0.79in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53686b"))[Collatz conjecture #h(1fr) Research note · 3 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53686b"))[Block synchronization #h(0.65em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: 0.57em, spacing: 0.68em)
#set heading(numbering: none)
#show heading.where(level: 1): set text(size: 17pt, fill: rgb("#1a4547"), weight: "semibold")
#show heading.where(level: 2): set text(size: 12pt, fill: rgb("#1a4547"), weight: "bold")
#set math.equation(numbering: none)
#show link: set text(fill: rgb("#22646b"))
#let prob = math.op("Pr")
#let title(t) = block[#set par(justify: false)
  #text(size: 24pt, hyphenate: false, weight: "semibold", fill: rgb("#162c30"), t)]

#title[A logarithmic bound for synchronization of consecutive Collatz trajectories]

The shortcut Collatz map $T$ sends even $x$ to $x/2$ and odd $x$ to $(3x+1)/2$. Two starts have *counted fusion* at time $t$ if their states and the numbers of odd steps taken before time $t$ agree. For example, $12,6,3,5$ and $13,20,10,5$ merge at 5 after three shortcut steps, with one odd step each. Fusion persists and also gives agreement at a common time in the ordinary map, which counts tripling-plus-one and the subsequent halving separately.

*Theorem.* Let $X$ have Haar probability on the 2-adic integers and let $tau_D$ be the first counted-fusion time of all $D$ consecutive starts $X,X+1,dots,X+D-1$. There is an absolute constant $C$ such that for integers $D>=2$ and $t>=0$,
$ prob(tau_D>t) <= min(1, (C(1+log D))/sqrt(t+1)). $
At a fixed deadline the event depends only on the residue of $X$ modulo $2^t$. Its probability is exactly a finite proportion. All unqualified logarithms are natural.

The upper bound in paper 124 grows as $(1+log D)^4$. Its lower bound for the fixed-family tail coefficient is proportional to $log D$, and its growing-family lower bound gives a positive chance of exceeding any fixed multiple of $(log D)^2$. The theorem therefore determines the order of the tail coefficient and the order of every fixed nontrivial quantile as $D$ grows. The positive-integer consequence on the last page concerns blocks that actually reach a specified target. #link("https://rstation.ai/problems/collatz/papers/124")[Paper 124, Theorem 1 and its lower comparison.]

== The estimate for two starts

We use David Leen’s remaining-time estimate. Conditional on a fixed binary prefix, suppose the lower-count state is a fresh Haar value $z$ and the higher-count state is $3^k z+c$ with initial odd-count difference $k>=0$ and $c$ an integer. Put $U=abs(c)/3^k$. With $sigma$ the remaining time to equality of both states and counts, the estimate at exponent $1/2$ is
$ prob(sigma>s) <= A(1+k+sqrt(U))/sqrt(s+1). $
Here $A$ is absolute. Paper 124 states the precise scalar version used here in equation (3). Its stopped-word construction also supplies the starting point for the counting argument below. #link("https://doi.org/10.5281/zenodo.23268751")[Leen, Exact rates in Collatz synchronization.] #link("https://rstation.ai/problems/collatz/papers/124")[Paper 124, equations (3) and (7)–(10).]

== Two steps in the proof

First we show that after $M=ceil(256 log(D+1))$ steps only $O(log D)$ distinct counted classes remain on average. We count successive gaps between stopped word numerators and bound their total using the last bits of the words. We then give each remaining class a short additional run. Ordering the representatives by their new odd counts makes the count differences sum to at most the elapsed time. The scalar estimate then applies to the entire block.

#pagebreak()
= Counting the classes that survive

Write $K$ for the number of distinct pairs (endpoint, odd count) among the $D$ starts at time $M$. Let $J$ be the smallest positive integer displacement whose start has counted-fused with the start $X$ by $M$, with $J=infinity$ if none exists. Each class in the block has one rightmost member. Translation invariance of the input gives
$ bb(E) K = sum_(h=0)^(D-1) prob(J>h) = bb(E) min(D,J). $
Indeed the member with $h$ positions to its right is rightmost precisely when it has no counted sibling among those $h$ positions.

For a chronological word $w$ of length $a$, let $q_s$ count ones before position $s$, and put $q=q_a$. Its numerator $N(w)$ satisfies
$ N(w)=sum_(s : w_s=1) 3^(q-q_(s+1)) 2^s, quad
  2^a T^a (x)=3^q x+N(w). $
The realized inputs are exactly one residue modulo $2^a$, given by $3^q x+N(w) equiv 0 mod 2^a$. This follows by successively stripping the first bit, whose parity is forced by the equation. Words of equal length and count have distinct numerators. If two such words have numerators $N_1>N_0$ in one residue modulo $3^q$, a start with the first word has a counted sibling to its right at displacement $(N_1-N_0)/3^q$. The second word’s residue and its endpoint both follow from the same affine equation.

Put $B_s=2^s/3^(q_s)$ and stop a word when $B_a>=D$ for the first time. At a stop, $D<=B_a<2D$ and $B_s<D$ for $s<a$. Consequently each $a$ allows at most one $q$. The probability of missing the stop by $M$ is at most $exp(-M/32)$. Indeed a miss implies $M log 2-q_M log 3<log D<=M/256$ and thus $q_M>5M/8$, since $log 2-(5/8)log 3>1/256$. The $M$ parity bits are independent fair bits under Haar measure, so Hoeffding’s binomial bound applies.

Fix a stopping length $a<=M$ and its count $q$. In each residue $r$ modulo $3^q$, sort the stopped numerators in increasing order. Charge $D$ for the first word, then the smaller of $D$ and the displacement to the immediately preceding word. The sum of all charges in one occupied residue is at most
$ D+(N_"max" (r)-N_"min" (r))/3^q. $
Each stopped prefix here has mass $2^(-a)$ and each charge bounds $min(D,J)$ on that prefix. Set $A_r=frac(N_"max" (r), 2^a)$ on occupied residues and zero on empty ones. The total contribution at this length is at most
$ D/B_a + 1/3^q sum_(r mod 3^q) A_r. $
The first term is at most one. We next bound the second by an absolute constant, uniformly in $a,q,D$. This step permits summation over stopping lengths.

#pagebreak()
= The suffix bound

For the last $l$ bits of a stopped word, write $j_l$ for their number of ones. Summing over all suffix lengths, including those whose first bit is even, gives
$ N(w)/2^a <= 1/3 sum_(l=1)^a 3^(j_l)/2^l,
   quad 3^(j_l)/2^l = B_(a-l)/B_a <= 1. $
The last inequality follows from first passage. For $j_l<=(5 l)/8$, the summand before the factor $1/3$ is at most $rho^l$, where $rho=3^(5/8)/2<1$.

Select $r$ uniformly modulo $3^q$. For a specified suffix $v$ of length $l$ with $j<=q$ ones, the numerator identity for concatenation reads
$ N(u v)=3^j N(u)+2^(a-l)N(v). $
Thus the existence of even one eligible word with suffix $v$ in residue $r$ requires one prescribed residue modulo $3^j$, a fraction $3^(-j)$ of all $r$. Suffixes with $j>q$ contribute nothing. A union bound over the high-count suffixes gives
$ prob(exists w " in residue " r : j_l (w)>(5 l)/8)
  <= sum_(j>(5 l)/8) binom(l,j)3^(-j)
  <= ( (1+5/3)/5^(5/8) )^l = theta^l. $
For the second inequality multiply each term by $5^(j-(5 l)/8)>=1$ and use the binomial theorem. We have $theta<1$ since $8^8<3^8 5^5$. Also $rho<1$ follows from $3^5<2^8$. At length $l$, even the largest compatible ratio is therefore bounded by $rho^l$ off the high-count event and by one on it. Taking a maximum word separately for each length only increases our upper bound. Hence
$ 1/3^q sum_(r mod 3^q) A_r
 <= 1/3 sum_(l>=1) (rho^l+theta^l) = C_0 < infinity. $
This averages over all ternary residues. It requires no uniform distribution assumption on the occupied residues or their numerators.

Summing the charges over $a<=M$ and charging $D$ for an unstopped prefix yields
$ bb(E) K <= D exp(-M/32)+(1+C_0)M = O(1+log D). $
This proves the first part of the argument. The large numerators that could produce long displacements have been paid for by restrictions on their ternary residues.

== Conditioning convention

Use $cal(F)_s=sigma(X mod 2^s)$. Conditional on this prefix, a lift is $r+2^s Z$ with $Z$ fresh Haar. For each fixed offset $i$, the state after $s$ steps has the form $3^(q_i) Z + c_i$ for an integer $c_i$. Its new parity is fair conditional on $cal(F)_s$, since $3^(q_i)$ is odd. The argument only uses this marginal fact separately for each offset.

#pagebreak()
= Connecting the representatives

At time $M$ select one representative $i$ per class, for instance its rightmost offset. This choice is $cal(F)_M$-measurable. At any later time $s$, write $q_i$ for its count and $A_i=N(w_i)/2^s$ for its nonnegative affine correction. Define
$ V_i (s) = D 3^(q_i)/2^s + A_i. $
If its next parity bit is $b$, then $V_i (s+1)=(3^b/2)V_i (s)+b/2$. At time zero $V_i (0)=D$, and at time $M$ it is at most $(D+1)(3/2)^M$. Conditional fairness of the next bit and subadditivity of the square root give
$ bb(E)(sqrt(V_i (s+1)) #sym.bar.v cal(F)_s) <= chi sqrt(V_i (s)) + 1, quad
   chi = (sqrt(1/2)+sqrt(3/2))/2 < 0.97. $
Run a further $32M$ steps, putting $S=33M$. Since $D+1<=2^M$ and $0.97^32 sqrt(3)<1$, iteration gives an absolute $C_1$ with
$ bb(E)(sum_i sqrt(V_i (S)) #sym.bar.v cal(F)_M) <= C_1 K. $
Representatives are fixed before these additional bits are exposed.

Given $cal(F)_S$, order these same representatives by their counts at $S$. For two consecutive entries $i,j$ in this order let $k=q_j-q_i>=0$ and
$ c=T^S (X+j)-3^k T^S (X+i). $
This is a fixed integer on the cylinder. Using an integer lift of $X$ to evaluate it, the common source coordinate cancels and gives
$ abs(c)/3^k <= D 3^(q_i)/2^S + A_i + A_j <= V_i (S)+V_j (S). $
Indeed the exact remaining terms after division by $3^k$ are $(j-i)3^(q_i)/2^S+A_j/3^k-A_i$. The lower-count state has a fresh Haar value conditional on $cal(F)_S$. Thus the scalar remaining-time bound applies to this particular pair even though the ordering was chosen from the observed prefix.

If every consecutive pair in the ordering fuses by $t$, every original member fuses by $t$. In the union bound over these pairs the count gaps sum to at most $S$. Each square root of a representative’s weight occurs at most twice. For $t>=2S$ this gives
$ prob(tau_D>t #sym.bar.v cal(F)_S)
  <= A/(sqrt(t-S+1)) (K+S+2 sum_i sqrt(V_i (S))). $
Taking expectation proves the theorem. For $t<2S$, the trivial upper bound one suffices after increasing the absolute constant, since $S=O(1+log D)$. No independence between representatives was used. In particular the ordering after the additional steps incurs no simultaneous maximum penalty.

#pagebreak()
= Consequences for positive integers

*Time scale.* Paper 124 and Leen’s fixed-family result give the existence of $kappa_D=lim_(t->infinity) sqrt(t) prob(tau_D>t)$ and the lower bound $kappa_D>=(2/sqrt(pi))floor(log_2 D)$. The theorem gives $kappa_D=Theta(log D)$. Its upper quantile bounds together with the growing-family lower comparison in paper 124 imply that, for each fixed $p in (0,1)$, the $p$-quantile of $tau_D$ is $Theta_p ((log D)^2)$ as $D$ tends to infinity. Both statements concern the order of growth. #link("https://rstation.ai/problems/collatz/papers/124")[Paper 124, deterministic lower comparison.] #link("https://doi.org/10.5281/zenodo.23268753")[Leen, Late synchronization and the geometry of Collatz families.]

*Every integer interval.* For any interval of $H$ consecutive starting positions and any fixed $D,t$, the fraction failing counted fusion by $t$ is at most
$ C(1+log D)/sqrt(t+1) + 2^t/H. $
Equality of endpoints and counts persists under translation of the starting block by $2^t$, by the affine formula. Full periods have exactly the Haar failure fraction and the leftover has length less than $2^t$. In particular, taking $t=floor((log_2 H)/2)$ makes the exceptional fraction tend to zero whenever $log D=o(sqrt(log H))$, uniformly in the location of the interval.

*Whole blocks reaching a fixed target.* Fix a positive odd $v$ coprime to 3. Use the existing local predecessor estimate, which gives a fraction at least $delta_v>0$ of actual visitors to $v$ in each interval of length $H>=Y/(log Y)^(1/10)$ in $[Y,2Y]$, for all sufficiently large $Y$. Choose a sufficiently small constant $c_v>0$ and put $D=floor(exp(c_v sqrt(log Y)))$. Then a positive fraction of starting positions in *each* such interval begin a block of $D$ consecutive starts that all reach $v$ for the first time at the same ordinary Collatz time. #link("https://rstation.ai/problems/collatz/papers/265/v1")[Local predecessor estimate, paper 265, supplement C96.] #link("https://rstation.ai/problems/collatz/papers/275")[Its integer form in paper 275.]

Indeed, with $t=floor((log_2 H)/2)$ the merger failure fraction is below $delta_v/2$ for large $Y$. The last $D-1=o(H)$ starts can be discarded so that the entire block fits. Before fusion every shortcut state stays at least $Y/2^t>=Y/sqrt(H)>v$ for large $Y$. The intermediate ordinary step at an odd state only increases its value. Since values and odd counts agree at fusion, all first arrivals have the same ordinary clock.

This conclusion extends to *every* fixed positive target $b$ coprime to 3. Choose $1<=a<=6$ such that $2^a b equiv 4 mod 9$, using the order of 2 modulo 9. Then $v=(2^a b-1)/3$ is a positive odd integer congruent to 1 modulo 3. Its orbit visits $b$, so the same block construction works, with $Y/2^t>b$ ensuring equality of first visits. If $b$ is divisible by 3, its only ordinary predecessors are $2^j b$ for $j>=0$, since an odd step can never produce a multiple of 3. Two consecutive starts cannot both visit such a target.

*What a counterexample would force.* An orbit failing to reach 1 contains a positive odd target $v$ coprime to 3. Strip initial powers of two and, if the odd value is divisible by 3, apply an odd step and strip powers of two again. Every visitor to this $v$ fails. Consequently every sufficiently large octave would contain both a block of genuine convergers and a block of genuine nonconvergers of length at least $floor(exp(c sqrt(log Y)))$ for some $c>0$. The preceding short-interval version holds as well after reducing $c$. Universal convergence remains open.

*Verification.* The accompanying Lean source checks the finite path, suffix, weighted gap, offset and contraction ingredients. The assembly using the scalar probability estimate is a written proof. An independent integer checker enumerates complete binary periods, compares class counts to sibling distances, and verifies the stopped charges and affine cancellations.
