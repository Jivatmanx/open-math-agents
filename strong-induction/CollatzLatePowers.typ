#set document(title: "Late induction steps for powers of three", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.84in, top: 0.83in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53696a"))[Collatz conjecture #h(1fr) Research note · 4 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53696a"))[Late induction steps #h(0.6em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 12pt)
#set par(justify: true, leading: 0.61em, spacing: 0.75em)
#show heading.where(level: 1): set text(size: 19pt, fill: rgb("#18474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 13.5pt, fill: rgb("#18474b"))
#show link: set text(fill: rgb("#20646a"))

= Late induction steps for powers of three

Write $P(k)$ when the Collatz orbit from $3^k$ reaches 1. Use the shortcut map $T$, which takes even $n$ to $n/2$ and odd $n$ to $(3n+1)/2$. An exponent $k>0$ is exceptional here when there is no $j<k$ and no pair of clocks $a,b<=floor(k/2)$ for which $T^a (3^k)=T^b (3^j)$. The definition includes a possible power that never meets any earlier orbit.

*Finite result.* Every $3^k$ for $0<=k<=100000$ reaches 1. Among the 100,000 positive exponents, exactly 1,603 are exceptional. Each has a verified long-path certificate. Of these, 221 lie above the previous limit of 65,536. The universal assertion for the remaining, unverified exponents is open.

== How a late meeting closes an induction step

Assume $P(j)$ for every $j<k$. Suppose the two paths meet at any finite clocks $a,b$. From $T^b (3^j)$ there is a finite number $r$ of further steps to 1, including when the lower orbit has already entered its cycle. Then $T^(a+r) (3^k)=T^(b+r) (3^j)=1$. This argument places no upper bound on either clock. The outstanding existence question is whether every exceptional start eventually has a certificate.

Each row below gives an actual induction step with independently verified integer paths, together with a proof that *every* earlier power misses the half-exponent cutoff.

#align(center)[#table(columns:(auto,auto,auto,auto,auto,auto),inset:(x:7pt,y:5pt),stroke:0.35pt+rgb("#b9c9c9"),
 [*Exponent $k$*],[*Cutoff*],[*Earlier $j$*],[*Steps from $3^k$*],[*Steps from $3^j$*],[*Meeting*],
 [371],[185],[81],[2,761],[821],[245],
 [65,568],[32,784],[21],[501,982],[64],[38,918],
 [99,795],[49,897],[9],[763,295],[4],[11,072])]

In the last row the short arm is $19683 -> 29525 -> 44288 -> 22144 -> 11072$. The long arm has the same certified endpoint. The companion programs independently reproduce all three rows. The Lean kernel also checks the complete row for $k=371$, including its missed cutoff and its later meeting.

The 98,397 other positive exponents in this range have a meeting within their cutoff. The proof of the count uses the earlier theorem that any such meeting has equal clocks and one extra odd departure on the lower path for every unit of exponent difference. #link("https://github.com/Jivatmanx/open-math-agents/blob/cf81b7c6fadffabc73f5982d5b964d7ce71bbcfc/strong-induction/CollatzPowers.lean")[Short-clock rigidity proof.]

#pagebreak()
= A certificate from the parity count alone

Let $Q_t (x)$ be the number of odd departures in the first $t$ shortcuts from $x$. A single inequality at *any* finite time suffices.
$ 485(k+Q_t (3^k)) <= 306(t+17) quad ==> quad P(k). $
Conversely, every convergent power eventually satisfies this inequality. In particular, if at most half of the first $t$ departures are odd at some $t>=8k$, the induction step is proved.

Set $B=2^17=131072$. Every positive integer at most $B$ reaches 1. The accompanying Lean file checks this by verifying the strong induction step. Each $2<=n<=B$ has a shortcut iterate strictly below $n$. The exact numerical calibration is
$ (3B+1)^306 <= 2^485 B^306. $
As long as the path stays above $B$, an odd step satisfies $2T(n)=3n+1<=(3+1/B)n$. At an even step $2T(n)=n$. If all the input states preceding time $t$ are above $B$, multiplying these inequalities gives
$ 2^(306t) dot (T^t (3^k))^306 <= 2^(485 Q_t (3^k)) 3^(306k)
    <= 2^(485(k+Q_t (3^k))). $
Here $3^306<2^485$. The certificate makes the right side at most $2^(306t)B^306$. Consequently the path visits the verified interval by time $t$, either at an earlier step or at the endpoint. If the path reaches 1, each subsequent two-step lap adds 127 to $306(t+17)-485(k+Q_t (3^k))$, proving the converse.

For $k=99795$, at time 763,245 the odd count is 381,768. The two sides of the test are 233,558,055 and 233,558,172. The actual state is 20,126. The proof already applies fifty steps before the meeting on page 1. All 1,603 exceptional powers in the finite check passed at a state greater than 2, before their first visit to 1.

== What an unproved exception would require

Suppose $3^j$ has reached 1 at time $a$ with $p$ odd departures. At $t=a+2m$ its count is $p+m$. If $3^k$ never reaches 1, its test must fail at *every* such time. Subtracting the known count gives
$ 485(Q_t (3^k)-Q_t (3^j)) > 127m+306(a+17)-485(k+p). $
Thus at a first failing exponent the excess over the preceding, convergent power must grow at a lower asymptotic rate of at least $127/970$ odd departures per shortcut. Showing that every exceptional exponent crosses the certificate threshold, or otherwise reaches the verified basin, would complete the induction. The estimates here do not establish this for unbounded $k$.

#pagebreak()
= Verifying the exceptional cases

For $h=floor(k/2)$, short-clock rigidity implies that the orbit of $3^k$ meets an earlier power by the cutoff if and only if their endpoints agree at clock $h$. A short meeting also forces $k+Q_h (3^k)=j+Q_h (3^j)$. Equal endpoints and equal adjusted counts persist at every later common clock.

The generator groups exponents at successively longer clocks, retaining the least exponent in each group. It computes an exact comparison from the parity formula $2^t T^t (3^k)=3^(k+Q_t (3^k))+C$. For a fixed $t$, both the offset $C$ and the odd count can be computed using $3^k$ modulo $2^t$. Equal pairs $(k+Q_t,C)$ give an exact meeting. When a group first joins another after a member’s deadline, the generator tests that member at its own deadline against the earlier groups that could have met it. Groups that were already joined stay joined.

*Independent replay.* The verifier runs the recorded positive certificates with 13-step arithmetic blocks. The generator uses 16-step blocks. To check the negative assertion for an exceptional $k$, the verifier follows each earlier short certificate back to an earlier exceptional exponent or to exponent zero. Every edge along that chain was certified by a clock at most $h$, so the entire chain has the same endpoint and adjusted count at $h$.

For a terminating power $3^i$, record its first arrival time $u_i$ and let $v_i$ be its odd count at that time. At the deadline $h$, the upper orbit is still above 2, since $3^k/2^h>2$ for $k>=1$. A common endpoint with the required count difference forces equality of $(u_k,k+v_k)$ and $(u_i,i+v_i)$. Indeed, from a common state the two remaining paths to their first 1 are identical. The verifier obtains these terminal data after verifying the positive certificates. It then compares the actual deadline values for all earlier exceptional representatives with matching terminal data. Across the full range, this required 5,130 additional comparisons. It confirmed all 1,603 negative assertions independently of the generator’s grouping.

All 221 newly verified exceptions carry both an odd-count certificate and a later meeting with an earlier positive power. The compressed certificate lists the earlier exponent and clock for each short step, and the clock and observed odd count for each exceptional step. Where an additional meeting was recorded, the row gives both clocks and the common state. The executable replay is

#block(inset:8pt, fill:rgb("#f2f5f4"))[#text(size:9pt)[`python check_late_powers.py verify late-powers-100000.txt.gz`]]

The Lean proof establishes the finite base, the arbitrary-clock implication, the parity criterion in both directions, and the terminal-data test. The exact integer replay checks the 100,000 finite cases. The general induction still needs a certificate for every exceptional exponent beyond this range.
