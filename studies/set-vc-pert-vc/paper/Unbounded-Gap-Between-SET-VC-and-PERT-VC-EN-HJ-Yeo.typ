#let ko = false
#let title = "An unbounded gap between SET-VC and PERT-VC"
#set document(author: "HyeongJun Yeo", title: title)
#set page(paper: "a4", margin: (x: 23mm, top: 24mm, bottom: 23mm),
  header: context [
    #set text(size: 8.5pt, fill: rgb("#245565"))
    *LEARNING THEORY* #h(1fr) SET-VC  /  PERT-VC
    #v(-3pt)
    #line(length: 100%, stroke: 0.6pt + rgb("#98b6bc"))
  ],
  footer: context [
    #set text(size: 8.5pt, fill: rgb("#405960"))
    #if ko [심사 전 연구 초안] else [Research draft before peer review] #h(1fr) #counter(page).display("1 / 1", both: true)
  ])
#set text(font: if ko {("Pretendard","Libertinus Serif")} else {("Libertinus Serif","Pretendard")}, size: if ko {10.2pt} else {11.3pt}, lang: if ko {"ko"} else {"en"}, fill: rgb("#172b38"))
#set par(leading: if ko {0.68em} else {0.61em}, justify: false, spacing: 0.83em)
#show heading: it => block(above: 1.1em, below: 0.63em, text(size: 13.5pt, fill: rgb("#006760"),weight: "bold",it.body))
#let theorem(body) = block(width: 100%, inset: 10pt, radius: 3pt, fill: rgb("#eef6f5"),body)
#text(size: if ko {19pt} else {18.6pt}, weight: "bold", title)
#v(3pt)
#text(size: 10pt)[HyeongJun Yeo, College of Pharmacy, Yonsei University]
#v(5pt)

#theorem[
*Theorem 1.* For every integer $d >= 2$ there is a countable class $C$ on a countable domain with
$ "SET-VC"(C) = 1, quad "PERT-VC"(C) = "VC"(C) = d. $
This answers Open Question 1.4 of Ben-David, Hanneke, Mansouri and Shaeiri [1] affirmatively. The gap persists even if each concept can be edited separately.
]

= Two measurements of a class

Identify a binary concept with its set of positive points. A class shatters a finite set if its intersections with that set run through all subsets. Its VC dimension is the supremum of the sizes of shattered sets. We use [1, Definitions 2.6–2.8].

*SET-VC* is the supremum of the integers $s$ such that, for every positive integer $m$, there are $s$ disjoint groups of at least $m$ points each on which all $2^s$ assignments of a constant bit to each group occur. Disjointness is forced by opposite bits.

*PERT-VC* is the least VC dimension of a class $B$ on the same domain such that for some finite integer $k$, every $A in C$ has a representative $B_A in B$ with $|A Delta B_A| <= k$. Here $Delta$ denotes symmetric difference. Both deletions and additions count. Representatives may coincide. The budget is uniform over the class.

= A counting lemma

Let $d>=2$ and let $F$ be a family of sets of size at most $b$ on an $N$-point domain, $N>0$. Sample $d$ points independently and uniformly, allowing repeats. If $"VC"(F)<d$, then
$ Pr("some member contains the entire tuple") <= (d 2^(d-1) b)/N. $

*Proof.* For each proper subset $S$ of the $d$ positions, expose only the points in $S$. If possible choose, by a fixed ordering, a member containing them all. Otherwise skip $S$. The chance that this chosen member also contains some point in the remaining positions is at most $(d-|S|) b/N$, by independence and a union bound.

Suppose the tuple is covered and none of these collisions occurs. Every choice is then possible, and each chosen member realizes exactly its prescribed positions. A covering member supplies the full pattern. Singleton patterns force distinct points for $d>=2$, so the tuple is shattered. This contradiction proves the bound by summing over $S$, since each position is omitted $2^(d-1)$ times. #h(1fr) $square$

#pagebreak()
= A finite family resistant to edits

Fix an integer $d>=2$ and a prime $q>=d$. In the plane of pairs of residues modulo $q$, take all graphs
$ G_f = { (x,f(x)) : x in bb(F)_q }, quad f(x) = sum_(j=0)^(d-1) a_j x^j, quad a_j in bb(F)_q. $
All arithmetic is modulo $q$. Every nonzero residue has an inverse. Indeed the least positive integer linear combination of its integer representative and $q$ divides both by division with remainder, hence equals one. A root $a$ gives a factor $x-a$ by subtracting $f(a)$ term by term, since $x^j-a^j$ is divisible by $x-a$. Induction then bounds the number of roots of any nonzero polynomial by its degree. Thus distinct coefficient vectors give graphs meeting in at most $d-1$ points. There are $q^d$ graphs, each of size $q$.

#theorem[
*Finite bound.* Replace each graph by any set of the plane at symmetric difference at most $k$ from it, with $0<=k<=q-d$. If the resulting family has VC dimension below $d$, then
$ ((q-k-d+1)/q)^d <= (d 2^d)/q. $
]

*Proof.* Each representative contains at least $q-k$ points of its own graph and has size at most $2q$, even with additions. Count ordered tuples of $d$ distinct retained points on each graph. No tuple is counted twice, since two graphs share fewer than $d$ points. Thus among the $q^(2d)$ equally likely tuples, the fraction covered is at least
$ (q^d (q-k-d+1)^d)/(q^(2d)). $
Applying the counting lemma with $N=q^2$ and $b=2q$ gives the claimed inequality. #h(1fr) $square$

For fixed $d$, lowering the dimension therefore requires a worst-case budget satisfying
$ k>=q-d+1-(d 2^d)^(1/d) q^(1-1/d). $
This also holds trivially when $k>q-d$. Deleting every point costs $q$ per graph. The minimum budget divided by $q$ tends to one as primes $q$ grow.

#v(4pt)
#align(center, image("figure.svg",width:88%))
#text(size: 9.8pt)[*Two individual points.* On the five-by-five grid, the rings mark $(1,1)$ and $(3,3)$, in that order. The green points give four graphs before edits. Each binary pair tells which marked points belong to that graph.]

#pagebreak()
= Proof of Theorem 1

Take disjoint copies of the planes for all primes $q>=d$. Each concept is a single graph in a single plane and is zero elsewhere. Primes are unbounded since a prime divisor of one plus the product of any finite list of primes is outside that list. Such a divisor exists by taking the least divisor greater than one. Both domain and class are countable unions of finite sets. Give the domain the discrete sigma-algebra.

Graph sizes are unbounded, and a graph in another plane misses the whole group. Thus one arbitrarily large group can be labeled both ways. Two groups of size $d$ or more cannot be set-shattered, since patterns $11$ and $10$ require distinct graphs sharing the first group. Likewise shattering $d+1$ points would require two distinct graphs sharing $d$. Hence SET-VC is one and VC is at most $d$.

Now consider any candidate class $B$ with uniform finite edit budget $k$. Choose a prime $q$ so large that $q >= k+d$ and the finite inequality fails. This is possible because its left side tends to one and its right side tends to zero. For each graph in this plane, restrict its chosen representative to the plane. Restriction cannot increase the edit distance, so the finite bound forces a shattered $d$-set there. The same points are shattered by $B$ on the full domain. Thus PERT-VC is at least $d$. Taking $B=C$ with zero edits gives the reverse inequality and also forces VC to equal $d$. #h(1fr) $square$

= Example and scope

For $d=2$ the graphs are the lines $y=a_0+a_1 x$. No two share two points. Two large groups would require two lines to share every point of one group. Yet even after bounded edits there is a pair of individual points on which all four patterns occur.

For example, take $q=101$ and $k=50$. The edited lines retain at least 51 original points each. The lower bound on the covered fraction is $(50/101)^2$, while a family of dimension below two would have covered fraction at most $8/101$. The contradiction holds even if every edit is chosen jointly with all other edits.

A finite domain alone cannot give the stated separation. Its entire size is an admissible uniform edit budget. The unbounded sequence of planes turns the finite obstruction into a statement about PERT-VC.

The theorem separates two parameters used in lower and upper bounds for learning from deterministic labels. Neither the optimal sample complexity of these classes nor a general characterization of that complexity follows from the separation.

= Reference

[1] Shai Ben-David, Steve Hanneke, Farnam Mansouri and Amirreza Shaeiri. #emph[Near-Optimal Sample Complexity of Deterministic Agnostic PAC Learning.] #link("https://arxiv.org/abs/2611.13210v1")[arXiv:2611.13210v1], 9 November 2026. Preprint. Open Question 1.4, p. 4, and Definitions 2.6–2.8, p. 7. The proof uses the definitions only and invokes no external theorem.

[2] Shai Ben-David and Ruth Urner. #emph[The sample complexity of agnostic learning under deterministic labels.] #link("https://proceedings.mlr.press/v35/ben-david14.html")[COLT 2014, PMLR 35], pp. 527–542. Peer-reviewed conference paper credited in [1] for the set-shattering notion.

#v(9pt)
#text(size: 9.5pt, fill: rgb("#435b64"))[AI generated the construction and proof under the author's direction. Human expert review: None yet.]
