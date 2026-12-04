#set document(title: "When z and 9z + 2 meet", author: "Jivatmanx")
#set page(paper: "us-letter", margin: (x: 0.83in, top: 0.85in, bottom: 0.73in),
  header: context text(size: 8pt, fill: rgb("#53696a"))[Collatz conjecture #h(1fr) Research note · 3 December 2026],
  footer: context align(right, text(size: 8pt, fill: rgb("#53696a"))[The directed implication #h(0.6em) #counter(page).display()]))
#set text(font: "Libertinus Serif", size: 12pt)
#set par(justify: true, leading: 0.63em, spacing: 0.74em)
#show heading.where(level: 1): set text(size: 19pt, fill: rgb("#18474b"), weight: "semibold")
#show heading.where(level: 2): set text(size: 13.5pt, fill: rgb("#18474b"))
#show link: set text(fill: rgb("#20646a"))

= When $z$ and $9z+2$ meet

Write $G(z)$ when the ordinary positive Collatz orbit from $z$ visits 1. The shortcut map $T$ takes even $n$ to $n/2$ and odd $n$ to $(3n+1)/2$. It has the same reach-one property. Put $R(z)=9z+2$. Strong induction reduces the full conjecture to the implication $G(z) ==> G(R(z))$ for $z equiv 2$ modulo 3. This note proves the implication on an infinite family and identifies an equivalent statement about tripling. The universal implication is open. #link("https://github.com/Jivatmanx/open-math-agents/tree/e051a86b4e9c4dda19878da004978e55ba120f38/strong-induction")[Previous induction proof.]

== A family with an exact first meeting

If $v_2 (55z-2)=12j+5$, the first time at which $T^t (z)=T^t (R(z))$ is $t=12j+6$. Here $v_2 (n)$ denotes the exponent of 2 dividing a nonzero integer. In particular, either both orbits reach 1 or neither does. Every $j>=0$ occurs for infinitely many $z equiv 2$ modulo 3. For example, $110$ and $992$ first meet at $47$ after six steps.

For any fixed $t$, the parity sequence of the first $t$ steps is fixed on a residue class modulo $2^t$. Increasing the input by $2^t k$ increases the endpoint by $3^p k$ where $p$ is the number of odd departures. This follows by applying the two definitions of $T$ successively. The following identities result from evaluating two short paths and extending them by this formula.

#align(center)[#table(columns:(auto,auto,auto,auto),inset:(x:7pt,y:5pt),stroke:0.35pt+rgb("#b9c9c9"),
  [*Input $z$*],[*Steps*],[*From $z$*],[*From $R(z)$*],
  [$46+64k$],[5],[$40+54k$],[$13+18k$],
  [$46+64k$],[6],[$20+27k$],[$20+27k$],
  [$2830+4096k$],[12],[$w=56+81k$],[$9w+2$])]

If $v_2 (55z-2)=5$, then $z equiv 46$ modulo 64. The first two rows prove both the meeting and its exact time, since equality at an earlier time would persist at time five. If $v_2 (55z-2)>=12$, then $z equiv 2830$ modulo 4096. The third row advances both paths and preserves their relation. Its endpoint satisfies
$ 55w-2=81(55z-2)/4096. $
Each twelve-step block therefore lowers the valuation by exactly twelve. Repeating it $j$ times reduces the problem to the six-step case, with the paths still distinct one step before the final meeting.

For each $j$, the valuation condition specifies a single class modulo $2^(12j+6)$ because 55 is odd. Combining it with $z equiv 2$ modulo 3 gives a single class modulo $3 dot 2^(12j+6)$. The classes for distinct $j$ are disjoint.

#pagebreak()
= The relation to multiplication by three

Let the tripling assertion be that $G(a) ==> G(3a)$ for every positive odd $a$. It implies $G(z) ==> G(R(z))$ for *every* positive $z$. In fact, at a given $z$ it suffices to know the tripling assertion for odd $a<=12z+3$. Conversely, universal Collatz convergence implies the tripling assertion. Together with the previous induction, this gives an equivalence.

*Odd $z$.* For every odd $x$, the ordinary orbits of $x$ and $S(x)=4x+1$ meet, since $3S(x)+1=4(3x+1)$. If $G(z)$ holds, so does $G(S(z))$. Apply the tripling assertion first at $S(z)$ and then at $3S(z)$. This proves $G(9S(z))$, and $9S(z)=S(R(z))$. The odd-sibling identity gives $G(R(z))$. The larger input to the tripling assertion is $3S(z)=12z+3$.

*Even $z$.* Strip the powers of two from $z$ to obtain its odd part $u$. We know $G(u)$. Set $p=3^(s+1)u$ where $s$ is chosen by the form of $z$ in the table. Tripling $u$ repeatedly $s+1$ times proves $G(p)$.

#align(center)[#table(columns:(auto,auto),inset:(x:10pt,y:6pt),stroke:0.35pt+rgb("#b9c9c9"),
  [*Form of $z$, with $u$ odd*],[*Ordinary orbit relation*],
  [$2 dot 4^s u$],[$G(R(z)) <==> G(p)$],
  [$4^(s+1)u$],[$G(R(z)) <==> G(R(p))$])]

For the first row, $R(z)$ halves to $4^s dot (9u)+1$. Each pair of shortcut steps sends $4v+1$ to $3v+1$. After $s$ pairs the value is $3^(s+2)u+1=3p+1$, the ordinary odd image of $p$. In the second row, the half is $4^s dot (18u)+1$. After $s$ pairs it reaches $6p+1$, whose next shortcut is $9p+2$. Apply the odd case to $p$. In row one the last input tripled is $3^s u<=z$. In row two $p<=z$, so all extra inputs are at most $12z+3$.

It follows that a failed transfer at $z$ would give an odd $a<=12z+3$ with $G(a)$ true and $G(3a)$ false. Whether such an $a$ can exist is the remaining mathematical question.

*Why powers of two require care.* Put $u=1$ in the first row. The low start $z=2 dot 4^s$ certainly reaches 1 and is 2 modulo 3. Its requested implication is equivalent to $G(3^(s+1))$. A smaller partner in an induction on the original start supplies a conditional induction step. A direct proof from the halving path of $z$ must still establish that the corresponding power of three reaches 1.

#pagebreak()
= What can happen at the end of a known path

Suppose $T^t (z)=1$ and $t>=3$. Then
$ T^t (R(z)) <= 3^(t+1)-1, $
with equality exactly when $3z+1=2^t$. Among the requested inputs $z equiv 2$ modulo 3, equality occurs for every $t=6j+4$ and for no other $t$. It can therefore be attained at arbitrarily long first visits to 1.

To see the extremal example directly, take $t=6j+4$ and $z=(2^t-1)/3$. Since $2^t equiv 7$ modulo 9, $z$ is an odd integer congruent to 2 modulo 3. Its first shortcut gives $2^(t-1)$, followed by $t-1$ halvings to 1. Meanwhile $R(z)=3 dot 2^t-1$. An odd step sends $2v-1$ to $3v-1$, so $t$ consecutive odd steps give
$ T^t (3 dot 2^t-1)=3^(t+1)-1. $
For $t=4$, this is the pair $5$ and $47$. Their positions at time four are $1$ and $242$.

For the upper bound, a path of length $t$ from $z$ to 1 either consists solely of even steps, giving $z=2^t$, or satisfies $3z+1<=2^t$. Indeed, clearing the denominator $2^t$ in the endpoint formula gives $3^p z+A$, with $p>=1$ and positive $A$ when the path has an odd step. At any positive $x$ one has $T(x)+1<=(3/2)(x+1)$. In the second case this gives
$ T^t (R(z))+1 <= (3/2)^t (9z+3) <= 3^(t+1). $
The second inequality is strict unless $3z+1=2^t$, and the odd-run calculation proves equality in that case. For the all-even case put $k=t-3$. After three steps the upper start is $27 dot 2^k+1$. The same bound for the remaining $k$ steps gives at most $29 dot 3^k$ for the final value plus one, strictly less than $3^(t+1)$.

If the extremal upper start reaches 1 after $t+d$ steps, then $2^d>=3^(t+1)-1$ because a shortcut decreases its input by at most a factor of two. Its first visit cannot precede $t$, since any subsequent value would be either 1 or 2. Consequently a proof that lifts a known stopping path needs to handle an unbounded number of additional steps, even on this family of known convergent low inputs.

The Lean companion proves the first meeting and its minimality, existence at each depth in the required residue class, the bounded tripling reduction, and the sharp stopping-path bound. The general assertion that tripling preserves convergence remains unproved. #link("https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture")[Left to Solve problem and reductions.]
