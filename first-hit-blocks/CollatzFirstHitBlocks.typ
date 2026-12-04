#set document(title: "One additional odd step prescribes the target and the clock", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.85in, top: 0.79in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53686b"))[Collatz conjecture #h(1fr) Research note · 3 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53686b"))[Prescribed first arrivals #h(0.65em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: 0.60em, spacing: 0.72em)
#show heading.where(level: 1): set text(size: 17pt, fill: rgb("#1a4547"), weight: "semibold")
#show heading.where(level: 2): set text(size: 12pt, fill: rgb("#1a4547"), weight: "bold")
#show link: set text(fill: rgb("#22646b"))
#let title(t) = block[#set par(justify: false)
  #text(size: 24pt, hyphenate: false, weight: "semibold", fill: rgb("#162c30"), t)]

#title[One additional odd step prescribes the target and the clock]

Take the ordinary Collatz map $C$, which halves an even input and sends an odd input $x$ to $3x+1$. A block of width $D$ consists of $D$ consecutive positive starting integers. A *first arrival from above* at target $b$ and clock $h$ means that every path is strictly above $b$ at times $0,dots,h-1$, then equals $b$ at time $h$. The clock counts ordinary steps throughout the stated conclusions.

*The extra odd step.* Suppose some block of width $D>=2$ merges at a common shortcut time with $g$ odd departures on every path. Then for *every* positive $b$ coprime to 3 and *every* sufficiently large prescribed $h$, another block of the same width has its first arrival from above at $b$ on step $h$, with exactly $g+1$ odd departures per start. The onset can be chosen independently of $b$. For fixed $D$ and a fixed odd count, the exact eventual clock residues are decidable by a finite calculation.

*A sharp five-integer result.* For every positive target coprime to 3 and every $h>=68$, four odd departures suffice. Three suffice exactly when
$ 2^(h-11)b equiv 11 quad ("mod" 27). $
On those clocks the three-odd block is unique. For $b=1$, this means $h equiv 6$ modulo 18. For example the five integers beginning at $227737581156904802$ first reach 1 at step 68 with four odd steps each. At step 78 the block beginning at $1399219698628043026274$ uses three.

*Growing width.* There are absolute constants such that every $D>=2$ admits one odd count $g=O((1+log D)^2)$ and an onset $H_D=O((1+log D)^2)$ working for all targets coprime to 3 and all $h>=H_D$. Thus at every sufficiently large clock $h$, blocks of at least $floor(exp(c sqrt(h)))$ consecutive integers can first arrive from above at any prescribed such target. This quantitative claim uses the synchronization estimate in Left to Solve note 1163566 and the fixed-total inverse-routing theorem in paper 48. The elementary fixed-width construction and the five-integer classification have independent proofs below.

If $b$ is divisible by 3, every ordinary predecessor is a power of two times $b$. Two consecutive integers cannot both reach this target. For the other targets the constructions prescribe what happens up to the first visit to $b$. The forward orbit of $b$ after that visit is the remaining issue in the full conjecture.

Equal-height translates of arbitrary fixed finite patterns were established by Said Duran and independently by Valbuena. The added requirements here prescribe each sufficiently large clock, the target, and the odd-step budget together. #link("https://doi.org/10.5281/zenodo.23025885")[Valbuena’s equal-height proof.] #link("https://rstation.ai/problems/collatz/papers/124")[Background on counted fusion and the fixed-pattern result.]

#pagebreak()
= How to prescribe a clock with one extra odd step

Let $T$ be the shortcut map, with odd branch $(3x+1)/2$. A chronological parity word of length $t$ whose odd positions are $0<=p_1<dots<p_g<t$ has numerator
$ A=sum_(j=1)^g 3^(g-j) 2^(p_j), quad 2^t T^t (x)=3^g x+A. $
For given $x,y>=0$, the equality $2^t y=3^g x+A$ suffices to realize the word from $x$ to $y$. Its first bit is forced modulo 2. Removing the indicated first bit and dividing the equation by 2 gives the statement for the remaining word. Every shortcut word expands to exactly $t+g$ ordinary steps.

Write $cal(N)_g$ for the set of numerators obtained from any $g$ increasing nonnegative positions, without a length bound. For $D>=2$ define $R_(D,g)$ to consist of the residues $A mod 3^g$ for which
$ A, A-3^g, dots, A-(D-1)3^g in cal(N)_g. $
Each of these values must be in the set. For $g>=1$ every occupied residue is a unit modulo 3, as the last summand in a numerator is a power of two. With zero odd steps a width of two is already impossible.

*Exact eventual criterion.* For fixed $D,g>=1$, all sufficiently large $h$ and all $b>=1$, a block with $g$ odd steps first arrives from above at $b$ on ordinary step $h$ if and only if $2^(h-g)b mod 3^g$ belongs to $R_(D,g)$. For necessity, the final ordinary step is a halving because every earlier value is above $b$. Pair each odd step with its immediately following halving. The resulting $h-g$ shortcut steps give exactly the displayed progression of numerators.

For sufficiency choose one witnessing progression in each occupied residue and let $L$ exceed the largest odd position in it. Put $t=h-g$. Increase $t$ so that $t>=L$ and $2^t>A+2^L 3^g$. Then $n=(2^t b-A)/3^g$ is a positive integer larger than $2^L b$. For each $n+i$, extend its witnessing word by even bits to length $t$. The affine equation gives a path to $b$. During the first $L$ shortcut steps all states exceed $b$, since each step halves by at most a factor of two. Their intermediate ordinary odd images only increase. After $L$ the paths consist entirely of halvings down to $b$. There are finitely many residues, so the maximum onset is independent of $b$.

*One more mark fills every unit residue.* Given one witnessing progression at grade $g$, append one odd position $l>=L$ to each word. The new numerators are $3(A-i dot 3^g)+2^l$, spaced by $3^(g+1)$. For any unit residue $r$ modulo $3^(g+1)$, choose $l$ with $2^l equiv r-3A$ modulo $3^(g+1)$. Such $l$ exist arbitrarily far out since 2 generates the units modulo every positive power of 3. Indeed $v_3 (4^m-1)=1+v_3 (m)$ by lifting the exponent, and 2 has order two modulo 3. Consequently if the smallest feasible odd count for width $D$ is $g$, the smallest count working for all unit targets and all late clocks is either $g$ or $g+1$. The five-term example requires the extra step.

#pagebreak()
= Computing all eventual residues

The definition of $R_(D,g)$ appears to require a search over unbounded odd positions. The following finite graph decides it completely. Read the binary digits of $A$ from the least significant end. Row $i$, for $0<=i<D$, tests the number $A-i dot 3^g$. It starts with carry $c_i=-i dot 3^g$ and $s_i=g$ odd positions still to be used.

At a digit $d in {0,1}$ set $p_i=(d+c_i) mod 2$. If $p_i=1$ with $s_i=0$, discard this transition. Otherwise put
$ c'_i=(d+c_i-w_i)/2, quad s'_i=s_i-p_i, $
where $w_i=3^(s_i-1)$ if $p_i=1$, and $w_i=0$ otherwise. The bit is forced because the next unused coefficient is odd. After $k$ input digits the undecoded integer in row $i$ is $floor(A/2^k)+c_i$. Subtracting the required coefficient if odd, then halving, establishes this invariant at the next digit.

Track also the residue of the digits read modulo $3^g$ and the current place value $2^k mod 3^g$. Accept when every row has zero carry and zero remaining positions and the input ends. A finite accepting path encodes an actual nonnegative progression of numerators. Conversely every witnessing nonnegative $A$ has an accepting finite representation, allowing high zero digits. All carries satisfy
$ abs(c_i)<=max((D-1)3^g,3^g+1), $
by induction from the update. The remaining counts, residue and place value also range over finite sets. Exhaustive graph reachability therefore computes every feasible residue and gives a finite witness for each, including a clock onset by the preceding page. The number of states can grow rapidly with the parameters.

#align(center)[#table(columns: (auto,auto,auto,auto), inset: (x: 8pt,y: 4pt), stroke: 0.35pt+rgb("#c1cbcb"),
  [*Width*], [*Odd steps*], [*States reached*], [*Accepted residues*],
  [5],[2],[14],[none modulo 9],
  [5],[3],[55],[8 modulo 27],
  [6],[3],[40],[none modulo 27],
  [5],[4],[347],[all 54 units modulo 81])]

The table is reproducible with the supplied standard-library script. The five-integer result has a separate Lean proof that uses only nine initial shortcut steps and a small modular certificate. Caucal and Rispal previously proved regularity of the binary language for individual starts with a fixed number of odd operations before reaching 1. Here the carries enforce all the translations simultaneously, and the accepting residues determine the eventual clock phases for every target. #link("https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf")[Caucal and Rispal, On the powers of the Collatz function.]

#pagebreak()
= Five starts at every clock from 68 onward

The integers $98,99,100,101,102$ reach 11 in eight shortcut steps with three odd departures each. Translating the inputs by $256z$ translates the common landing by $27z$ and preserves every prefix bit. The ordinary clock at the landing is 11.

Fix $h>=68$, put $E=h-12$, and take a positive $b$ coprime to 3. Choose $0<=a<54$ so that
$ 2^a equiv 2^E b-33 quad ("mod" 81), quad z=(2^E b-2^a-33)/81. $
All 54 unit residues occur among those powers. Since $E>=56$ and $a<=53$, $z>b$. Start at $98+256z+i$ for $0<=i<5$. The first 11 ordinary steps end at $F=11+27z$, and all states in that prefix exceed $b$. Put $f=E-a>=3$. The identity
$ 3F+2^a=2^(a+f)b $
implies $F=2^a u$ with $3u+1=2^f b$. Indeed 3 divides $2^f b-1$ because it is coprime to $2^a$. The odd $u=(2^f b-1)/3$ exceeds $b$. From $F$ take $a$ halvings, one odd step, then $f$ halvings. These supply exactly $E+1$ ordinary steps and the fourth odd departure. The last halving first reaches $b$.

== Why three odd steps work on just one clock phase

For each of the 512 residues $r$ modulo $2^9$, count the odd departures among the first nine shortcut steps from each of $r,dots,r+4$. The only $r$ for which all five counts are at most three is 354. This finite test applies to every lift since nine prefix bits depend only on the input modulo 512. Nine shortcut steps take at most 18 ordinary steps. Thus at any $h>=18$ a five-term block using at most three odd departures throughout must begin at $n equiv 354$ modulo 512, hence at $98+256z$.

All three available departures have already occurred by ordinary time 11. If the five paths arrive at $b$ on step $h$, the remaining moves must all halve. Thus $2^(h-11)b=11+27z$, which fixes $n$ uniquely. Conversely, at $h>=68$ the congruence $2^(h-11)b equiv 11$ modulo 27 makes this $z$ integral and larger than $b$, so the same prefix and final halvings give a first arrival from above. For $b=1$, 2 has order 18 modulo 27 and $2^13 equiv 11$ modulo 27, giving precisely $h equiv 6$ modulo 18.

Lean 4.33.1 verifies the general one-extra-odd-step theorem starting from any supplied fusion template, including the modular lifting and strict first-arrival checks. It also verifies necessity, sufficiency and the common counts in the five-start case, and the obstruction for targets divisible by 3. The independent replay checked 30,240 ordinary paths step by step. The numerical examples do not enter the universal proofs.

#pagebreak()
= How the width grows with the prescribed time

Fix $D>=2$. The block merger estimate in note 1163566 supplies a binary cylinder on which $D$ consecutive starts fuse at shortcut time $t=O((1+log D)^2)$ with a common count $q<=t$. Indeed take $t$ large enough that the estimated probability of failure is strictly less than one. Write $r<2^t$ for its representative and $y$ for the common endpoint at this representative. Then $q>=1$, $3$ does not divide $y$, and $0<y<=3^t$. An odd step enters a unit class modulo 3 and all later shortcut steps preserve that property. The size bound follows from $T(x)+1<=(3/2)(x+1)$. A lift by $2^t z$ changes the endpoint to $y+3^q z$. #link("https://github.com/Jivatmanx/open-math-agents/blob/97b2ab58b7db420004ed376868d7b82eb26b26a1/block-fusion/CollatzBlockFusion.pdf")[The block merger estimate and its proof.]

Use Theorem 8 of paper 48 at precision $q$. It supplies a common length $N=O(q+1)$ such that every positive odd unit $u$ admits an inverse sequence ending in any specified unit residue modulo $3^q$. Each inverse step is $I_d (x)=(2^d x-1)/3$, all states are positive odd units, and the sum of the $N$ exponents is exactly $2N$. This fixed total allows the ordinary arrival time to be set in advance. #link("https://rstation.ai/problems/collatz/papers/48/v1")[Hierarchical Syracuse renewal and linear valuation budgets for modular routing, Theorem 8.]

Choose a deadline $h=t+q+3N+1+E$. For the supplied target $b$ choose $0<=e<=5$ so that $2^(E-e)b equiv 4$ modulo 9. For $E>=9$ this gives an odd unit $u=(2^(E-e)b-1)/3$. Apply the router from $u$ to a state $w equiv 2^(-e)y$ modulo $3^q$. Here the negative power is the modular inverse. Set $2^e w=y+3^q z$.

Each inverse step from $x>=1$ produces a value at least $x/3$. Every odd state along the route is at least $u/3^N$. Choose $E$ large enough that $2^(E-6)>=3^(N+1)(y+2 dot 3^q)$. Then $u/3^N>=b(y+2 dot 3^q)$, so $z>=b+1$ and all intermediate odd states exceed $b$. This lower bound for $E$ costs only $O(1+t+N)$.

The lifted block now follows its common prefix, takes $e$ halvings to $w$, follows the route forward to $u$ in $3N$ ordinary steps, and takes one odd step followed by $E-e$ halvings to $b$. Every earlier state exceeds $b$. The clock is exactly $h$ and there are exactly $g=q+N+1$ odd steps, with $g$ independent of $h$ and $b$. Every odd position in the shortcut word occurs by index $t+5+2N$. For each member $x$ the numerator formula therefore also gives
$ 0 < frac(2^h b,6^g) - x < 2^(t+2N+5). $
The bound follows by summing $2^(p_j)/3^j$ over the odd positions. For prescribed $k$ low binary digits use a fused block of width $D+2^k-1$, choose $t>=k$, then select the appropriate subblock. The same proof costs $O((1+k+log D)^2)$.

The growing-width deduction is a written proof using the two cited inputs. Choosing the destination before choosing the starts leaves the original convergence question intact. If a positive unit $b$ never reaches 1, every block constructed for it follows the same verified first-arrival pattern and then continues along the orbit of $b$.
