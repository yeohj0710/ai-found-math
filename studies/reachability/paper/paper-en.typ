#set document(title:"Representing strings in space proportional to their smallest attractor",author:"H. J. Yeo")
#let ko = false
#let tr(e,k) = if ko {k} else {e}
#let running = [Strings in space proportional to their smallest attractor]
#let status = [AI-assisted research draft, not peer reviewed.]
// House style for research manuscripts, 22 December 2026
#let roman = if ko { ("New Computer Modern","Site Noto Serif KR","Noto Serif KR") } else { ("New Computer Modern","Site Noto Serif KR") }
#let ink = black
#let green = ink
#let accent = ink
#let dim = rgb("#333333")
#let hair = rgb("#8a8a8a")
#let pale = rgb("#f4f4f4")
#let sans = roman
#set page(paper:"a4",margin:(x:28mm,top:31mm,bottom:29mm),header-ascent:9mm,footer-descent:10mm,
  header:context if counter(page).get().first()>1 [
    #set text(font:roman,size:9pt,fill:ink)
    #tr[H. J. Yeo][여형준] #h(1fr) #running
    #v(-5.5pt)#line(length:100%,stroke:.4pt+ink)],
  footer:context [
    #set text(font:roman,size:9pt,fill:ink)
    #if counter(page).get().first()==1 {place(top,dy:-19pt)[#line(length:32%,stroke:.4pt+ink)#v(-5pt)#text(size:8.6pt,status)]}
    #align(center,counter(page).display())])
#set text(font:roman,lang:tr("en","ko"),size:tr(11pt,10.4pt),fill:ink)
#set par(leading:tr(.72em,.94em),spacing:tr(1.08em,1.34em),justify:true,linebreaks:"optimized")
#show math.equation: set text(font:("New Computer Modern Math","Site Noto Serif KR"),size:tr(1em,1.04em))
#show math.equation.where(block:true): set block(above:1.5em,below:1.5em)
// Line breaks: Korean only between words, short formulas and citations stay in one piece, no one-word last line.
#let wj = sym.wj
#show regex("[0-9A-Za-z.,%(‘“-]*[가-힣]+[가-힣0-9A-Za-z,.!?)~%’”-]*"): it => box(it)
#show math.equation.where(block:false): it => if repr(it.body).len() < 420 { box(it) } else { it }
#set text(costs:(runt:400%,widow:400%,orphan:400%,hyphenation:250%))
#show raw: set text(font:("Consolas","DejaVu Sans Mono"),size:.92em)
#show heading: it => it.body
#show heading: set text(font:roman)
#let section(n,body) = heading(level:1,numbering:none)[#block(above:tr(24pt,25pt),below:tr(13pt,14.5pt),sticky:true,breakable:false)[
  #set par(justify:false,leading:.55em)
  #text(size:tr(14pt,13.4pt),weight:700)[#if n!=none [#n#h(.75em)]#body]]]
#let subsection(body) = block(above:tr(17pt,18pt),below:tr(10.5pt,12pt),sticky:true)[#set par(justify:false,leading:.5em)
  #text(size:tr(11.6pt,11pt),weight:700,body)]
#let boxnote(body) = block(width:100%,inset:(x:tr(1.4em,1.4em)),above:1.6em,below:1.6em,body)
#let localnote(body) = block(above:1.2em)[#set text(size:.93em)
#body]
#let step(x) = [#text(weight:700,x)#h(.5em)]
#let ref(n) = box[\[#n\]]
#let url(u,t) = link(u,t)
#let titleblock(title,subtitle,date,mail:none) = {
  set align(center);set par(justify:false,leading:.6em)
  v(5mm)
  block(below:tr(12pt,13pt),text(size:tr(20pt,19pt),weight:700,title))
  if subtitle!=none {block(below:20pt,text(size:tr(12pt,11.4pt),subtitle))} else {v(7pt)}
  block(below:7pt,text(size:12pt,tr[HyeongJun Yeo][여형준]))
  block(below:7pt,text(size:tr(10pt,9.6pt),tr[College of Pharmacy, Yonsei University][연세대학교 약학대학]))
  if mail!=none {block(below:7pt,text(size:tr(10pt,9.6pt),link("mailto:"+mail,mail)))}
  block(below:24pt,text(size:tr(10pt,9.6pt),date))
}
#let abstract(body) = block(width:100%,inset:(x:9mm),below:22pt)[#set text(size:.94em)
  #align(center,text(weight:700,tr[Abstract][초록]))
  #v(-1pt)#body]
// Prelude for manuscripts written with real headings and numbered statements
#set heading(numbering:"1.1")
#show heading: it => {
  let one = it.level==1
  block(above:if one {tr(2em,2.1em)} else {1.75em},below:if one {1.05em} else {.95em},sticky:true,breakable:false)[
    #set par(justify:false,leading:.55em)
    #text(size:if one {tr(14pt,13.4pt)} else {tr(11.8pt,11.2pt)},weight:700)[#if it.numbering!=none [#counter(heading).display(it.numbering)#h(.75em)]#it.body]]}
#set list(marker:none,indent:.6em,body-indent:0em,spacing:tr(1em,1.3em))
#set enum(indent:.6em,spacing:tr(1em,1.3em))
#set math.equation(numbering:none)
#let lg = math.op("lg")
#let lgp = $op("lg")^+$
#let Fac = math.op("Fac")
#let EE = $bold(upright(E))$
#let floor(x) = $lr(⌊ #x ⌋)$
#let ceil(x) = $lr(⌈ #x ⌉)$
#let qed = [#h(1fr)#box[$square$]]
#let thmc = counter("thm")
#show heading.where(level:1): it => { thmc.update(0); it }
#let env(kind,body,name:none,lab:none) = {
  thmc.step()
  block(width:100%,above:tr(1.7em,1.8em),below:tr(1.3em,1.4em))[#if lab!=none [#metadata(kind)#label(lab)]*#kind #context { str(counter(heading).get().first())+"."+str(thmc.get().first()) }*#if name!=none [ (#name)]*.*#h(.4em)#if ko {body} else {emph(body)}]
}
#let R(l) = context {
  let e = query(label(l)).first()
  let h = counter(heading).at(e.location()).first()
  let t = thmc.at(e.location()).first()
  link(e.location(),box[#e.value #h.#t])
}
#let lemma = env.with(tr("Lemma","보조정리"))
#let theorem = env.with(tr("Theorem","정리"))
#let prop = env.with(tr("Proposition","명제"))
#let cor = env.with(tr("Corollary","따름정리"))
#let defn = env.with(tr("Definition","정의"))
#let proof(..a) = { let b = a.pos(); block(above:tr(1.2em,1.3em),below:tr(1.6em,1.7em))[#if ko [*#if b.len()>1 [#b.first() ]증명.*] else [_Proof#if b.len()>1 [ #b.first()]._]#h(.4em)#b.last()#qed] }
#let cond(n) = [(#n)]
#titleblock([Representing strings in space proportional \ to their smallest attractor],none,[22 December 2026])
#abstract[A string attractor of a string $T$ is a set of positions such that every distinct substring of $T$ has an occurrence containing one of them. Let $gamma$ be the smallest size of an attractor. Every known dictionary compressor produces an attractor of comparable size, but it has been open since 2018 whether $O(gamma)$ words suffice to represent $T$. We show that they do. Every string of length $n$ over ${1, dots, n}$ has a lossless representation of $O(gamma_f log n)$ bits, where $gamma_f <= gamma$ is the value of the natural linear relaxation. Compression and full decompression are deterministic and take $n log^(O(1)) n$ time, and neither needs an attractor. As a consequence, for $sigma >= 2$ and $n$ large, the number of strings of length $n$ over $sigma$ letters with smallest attractor size exactly $g$ is $2^(Theta(g log n))$, uniformly for $2 <= g <= floor(n \/ ceil(log_sigma n))$. The representation does not support fast random access, and its constants are large.]

= Introduction

Let $T$ be a string of length $n$ over ${1, dots, n}$, with positions $0, dots, n-1$. For a nonempty substring $x$ of $T$ let $A(x)$ be the union of the position sets of all occurrences of $x$. A _string attractor_ @KP is a set of positions that meets $A(x)$ for every $x$, and $gamma = gamma(T)$ is the smallest size of one. Attractors were introduced by Kempa and Prezza as a common lower bound for dictionary compressors. Up to constants, $gamma$ is at most the number $z$ of Lempel-Ziv phrases, the size $b$ of the smallest bidirectional macro scheme, the size of the smallest grammar, and the number of runs of the Burrows-Wheeler transform.

A measure is called _reachable_ if every string can be represented in a number of $Theta(log n)$-bit words proportional to it. The best general bound in terms of $gamma$ has been $O(gamma log(n \/ gamma))$ words @KP. Prezza asked in 2018 whether $o(gamma log(n\/gamma) log n)$ bits are possible, and how many strings have a given $gamma$ (@Prezza, Problems 5 and 8). Kociumaka, Navarro and Prezza @KNP leave the reachability of $gamma$ open and note that no family of strings is known to need $omega(gamma)$ words. Shibata and Bannai @SB, who recently proved that the larger measure $chi$ is reachable, again state that the question for $gamma$ is open.

== Results

Let $gamma_f$ be the optimum of the linear relaxation
$ gamma_f = min sum_p mu_p quad "subject to" quad sum_(p in A(x)) mu_p >= 1 "for every nonempty substring" x, quad 0 <= mu_p <= 1. $
Clearly $1 <= gamma_f <= gamma$. We write $lg$ for the binary logarithm.

#theorem(lab: "thm:main")[Every string of length $n$ over ${1, dots, n}$ has a lossless representation of $O(gamma_f lg(n+2))$ bits. It can be computed from the string, and the string can be recovered from it, by deterministic algorithms that take $n lg^(O(1))(n+2)$ time on a word RAM. Neither algorithm is given an attractor or a solution of the linear program.]

In particular $O(gamma)$ words suffice, so $gamma$ is reachable. To our knowledge, this is the first proof of this fact. The bound improves $O(gamma log(n\/gamma))$ words by an unbounded factor whenever $n\/gamma -> infinity$, which answers the first part of Prezza's Problem 5 in that range.

#theorem(lab: "thm:count")[There are absolute constants $n_0$ and $0 < c < C$ such that the following holds for all $n >= n_0$ and $2 <= sigma <= n$. Let $ell = ceil(log_sigma n)$ and consider strings of length $n$ over a fixed alphabet of $sigma$ letters.
+ For $2 <= g <= floor(n\/ell)$ the binary logarithm of the number of strings with $gamma = g$ lies between $c g lg n$ and $C g lg n$.
+ For $2 <= g <= n$ the binary logarithm of the number of strings with $gamma <= g$, and also of those with $gamma_f <= g$, lies between $c min(g lg n, n lg sigma)$ and $C min(g lg n, n lg sigma)$.]

This answers Problem 8 up to a constant factor in the exponent, in the stated range. It does not give exact counts.

== Why the bound is not immediate <sec:overview>

*The representation.* Pad $T$ with zeros and let $S_m$ be the set of its distinct length-$m$ substrings. We transmit $S_24$ and then grow $S_m$ to $S_(m')$, with $m'$ larger by a constant factor, until the length reaches $n$. At a scale $u = Theta(m)$ the encoder and decoder agree on a sparse set of _centers_ in $T$. A center has a core $U$ of length $8u$. Both sides know, from $S_m$, the possible left contexts $L$ and right contexts $R$ of each core. What is missing is which pairs $(L, R)$ occur together. This is a sparse binary relation, and the representation is the sequence of these relations, each sent as a quadtree. Runs of short period have no centers and are treated separately, with their number of repetitions as a third coordinate.

*The obstacle.* Each step has $O(gamma_f)$ contexts, and a relation on $G$ left and $G$ right contexts may cost $Theta(G lg G)$ bits. There are $Theta(lg n)$ steps, so the direct bound is $O(G lg G lg n)$ bits, which loses a factor $lg G$. One must show that a relation can be this expensive only rarely.

*The idea.* A context pair is costly to specify when the contexts of a marked position become much more specific from one scale to the next. Suppose first that we could assign to each marked position $p$ and length $d$ a quantity $z(p,d)$, a "number of marks whose surroundings of radius $d$ look alike", that decreases with $d$ from at most $G$ to at least $1$. If the cost caused by $p$ at scale $u$ were $lg(z(p,u) \/ z(p,128u))$, the costs over all scales would telescope to $O(lg G)$ per mark, for a total of $O(G lg n)$.

*Two difficulties.* First, a substring that proves the existence of a relation cell need only have a marked occurrence _somewhere_, at an offset unrelated to the place where the cell was seen. Counting marks with equal surroundings is not stable under such shifts. We define $z(p,d)$ by an optimization problem instead: we distribute mass $G$ over long substrings so as to maximize the total log-mass seen by the marks (#R("lem:master")). The optimality condition gives an inequality that is valid for containment at any offset, and it also controls the increases of $z$ from one length to the next, since monotonicity is lost (#R("lem:tele")). Second, when the marked occurrence reaches only part of the core $U$, other occurrences of the same surroundings may have a different core. We therefore organize the left contexts of _all_ cores in one trie and never let the bookkeeping refer to the core (#R("lem:level") and #R("lem:regular")).

*Relation to macro schemes.* The Thue-Morse words have $gamma = 4$ @Kut but $b = Theta(log n)$ @BF, and $b$ is within a constant factor of the size of the smallest system of substring equations @SB. A representation in $O(gamma)$ words can therefore not consist of $O(gamma)$ copy instructions or substring equalities. Ours stores relations between contexts and does not yield such a system.

== Status of this draft

The proof was found by an AI system (GPT-6.3 Astra) working for the author. A second AI system (Claude Opus 5.6) checked every step independently, wrote separate programs, and prepared this exposition. No human expert has verified the argument yet. The size bound is proved first and does not depend on the derandomization. A reader who wants to test the main claim needs only Sections 2 to 4.

= Preliminaries

== Padding and spectra

Intervals of positions are half open. Extend $T$ by the new letter $0$ in both directions to a bi-infinite string, also called $T$. For $m >= 1$ let $S_m$ be the set of distinct length-$m$ substrings of the extended string. It includes the word $0^m$.

Fix an optimal solution $mu$ of the linear program. Change it to $mu_(-1) = mu_n = 1$ and put $mu_p = 0$ at the other padding positions. Let $P = {p : mu_p > 0}$ and $G = sum_p mu_p = gamma_f + 2$. These objects occur only in the analysis. Since $gamma_f >= 1$, $G <= 3 gamma_f$.

#lemma(lab: "lem:mass")[For every nonempty substring $x$ of the extended string the union of its occurrences has $mu$-mass at least $1$. Consequently $|S_m| <= min(m G, n+m)$.]
#proof[If $x$ has no zero this is the constraint of the linear program. If $x$ contains both zero and nonzero letters, each occurrence contains $-1$ or $n$. If $x$ is a power of $0$ it has an occurrence containing $-1$. For the first bound sum the mass over $x in S_m$ and note that a position lies in occurrences of at most $m$ distinct length-$m$ words. For the second, count the $n+m-1$ starts of windows that meet $[0,n)$ and add the word $0^m$.]

== Short periods

Fix a scale $u >= 1$. A start $t$ is _short_ if $T[t, t+4u)$ has a period at most $u$. A _template_ is a bi-infinite periodic string with its alignment. Its period is its least period.

#lemma(name: "overlap rule, a form of the Fine-Wilf theorem", lab: "lem:overlap")[Two templates with periods $v$ and $w$ that agree on $v + w$ consecutive positions are equal.]
#proof[In the first template, equality at distance $w$ holds for $v$ consecutive positions, hence everywhere by its own periodicity. Both templates then have period $w$ and agree on a full period.]

A _run_ at scale $u$ is a maximal interval, of length at least $4u$ and possibly infinite, on which $T$ agrees with a template of period at most $u$.

#lemma(lab: "lem:runs")[Two distinct runs at scale $u$ overlap in fewer than $2u$ positions. Their finite left ends differ by more than $2u$, and so do their finite right ends. Consecutive short starts belong to one run. A start $t$ is a _transition_ if exactly one of $t-1, t$ is short. Every interval of length $O(u)$ contains $O(1)$ transitions.]
#proof[An overlap of $2u$ positions would make the templates equal by #R("lem:overlap"), and then the maximal intervals coincide. If two left ends were at distance at most $2u$, the overlap would have length at least $2u$. The windows of $t$ and $t+1$ share $4u-1 >= 2u$ positions. The transitions are determined by the ends of the runs.]

== Selection rules

#defn(lab: "def:sel")[A _selection rule_ at a step $(m,u)$ with $m >= 24u$ has a random index $omega$ and selects a set of starts such that
- #cond("S1") every transition is selected, and no other short start is;
- #cond("S2") whether $t$ is selected depends only on $S_m$, $omega$ and the _patch_ $T[t-u, t+5u)$;
- #cond("S3") any $2u$ consecutive nonshort starts include a selected one;
- #cond("S4") a fixed start that is not a transition is selected with probability $O(1\/u)$.]

A selected start $t$ gives the _center_ $j = t + 2u$. Its patch is $T[j-3u, j+3u)$.

#lemma(name: "random priorities", lab: "lem:rand")[Let $omega$ be a uniformly random order of all words of length $4u$. Select the transitions, and every nonshort $t$ whose word $T[t, t+4u)$ comes first among the words starting in $[t, t+u)$ or among those starting in $(t-u, t]$, provided that all starts in the interval concerned are nonshort. This is a selection rule.]
#proof[(S1) holds by definition, and (S2) because the starts and windows used lie in the patch. If two starts at distance $s < u$ had the same word of length $4u$, that word would have period $s$. So $u$ consecutive nonshort starts have distinct words, and (S4) holds with probability at most $2\/u$. For (S3), take a start $t$ whose word comes first among the $2u$ given ones. An interval of $u$ starts with $t$ at one end lies inside the given stretch, and $t$ wins there.]

Section 5 replaces the random order by a deterministic construction with a short index.

= The representation

If $n <= 24$ we send $T$ verbatim. Otherwise we send $n$, the index $omega$ and the list $S_24$, which takes $O(G lg(n+2))$ bits by #R("lem:mass"). The cost of $omega$ is discussed in Sections 4.6 and 5. For $u = 1, 2, 4, dots$ and
$ m in {24u, 30u, 36u, 42u}, quad m' = m + 6u, quad h = 8u, quad b = m - h >= 16u, $
one step turns $S_m$ into $S_(m')$. As $48u = 24(2u)$, the lengths follow each other without gaps. We stop at the first available length at least $n$, where $T$ is the unique length-$n$ substring without a zero. Each scale $u$ has at most four steps, every used step has $m < n$, and there are $O(lg n)$ steps.

== Joins at centers

For a center $j$ let $U = T[j-4u, j+4u)$ be its _core_, and let $L$ and $R$ be the $b$ letters before and after $U$. The core contains the patch. By (S2) the decoder can decide from a core whether it belongs to a center, and from $S_m$ it can list
$ cal(L)_U = {L : L U in S_m}, quad cal(R)_U = {R : U R in S_m} $
for each such core. We order $cal(L)_U$ by the reversed words and $cal(R)_U$ lexicographically. The encoder sends the relation
$ E_U = {(L, R) : L U R in S_(2m-h)}. $
Every element of either list occurs in some pair, since its occurrences extend in the padded text. For each pair the decoder adds $L U R$ to a pool.

#lemma(lab: "lem:cover")[Consider an occurrence of a word $x in S_(m')$, with offsets counted from its start. If there is a center at an offset $j$ with $10u <= j <= m - 4u$, then $x$ is a substring of the word $L U R$ at that center. Otherwise there is a run whose intersection with the occurrence has length at least $14u$ and leaves at most $8u$ letters of $x$ on either side.]
#proof[The word at $j$ covers the offsets from $j - (m-4u) <= 0$ to $j + (m-4u) >= m'$. The range for $j$ contains at least $10u+1$ integers. If none of them is a center, the corresponding starts $j-2u$ include no transition, so all are short or all are nonshort. The second case contradicts (S3). In the first case all their windows lie in one run by #R("lem:runs"), and these windows cover the offsets from $8u$ to $m-2u$.]

== Runs

Consider the runs of length at least $h = 8u$. Write the least period of such a run as its lexicographically least rotation $C$, of length $v <= u$. This is the _class_ of the run. Position $q$ of the run has _phase_ $i$ if its letter is $C[i]$ in the alignment of the template. A finite left end of phase $i$ preceded by the $b$ letters $L$ has the _left label_ $(i, L)$. A finite right end has the _right label_ $(e, R)$, where $e$ is the phase just after the end and $R$ the next $b$ letters. By #R("lem:overlap") the class and the phases can be read from any $h$ letters of the run.

The decoder knows the lists of labels of each class. Indeed a left label is a word $L w in S_m$ such that $w$ has length $h$ and period at most $u$ and the last letter of $L$ differs from the letter that would continue the period to the left. Such a word forces a left end. Right labels are symmetric.

Call a run _long_ if its length is at least $m' + v$ or infinite, and _medium_ if its length $r$ satisfies $h <= r < m' + v$. For each label the encoder sends two flags, telling whether it occurs at a long run and whether it occurs at a medium run. For a long run the decoder adds to the pool the word consisting of $L$ and the next $m'+v$ letters of the template, or its mirror image for a right label. For the medium runs of a class the encoder sends the set of triples
$ ((i, L), (e, R), q), quad q = floor(r\/v), quad "where" quad r = q v + ((e - i) mod v), $
using only labels whose second flag is set. If this set is nonempty, it is preceded by the largest quotient $q_*$ in a self-delimiting code of $O(1 + lg q_*)$ bits. Each triple determines a word $L w R$ with $|w| = r$, which is added to the pool, as is $0^(m')$.

== Quadtrees and octrees

Let $D subset.eq [0, a_1) times [0, a_2)$ or $D subset.eq [0, a_1) times [0, a_2) times [0, q_* + 1)$ be a nonempty relation between ranks. For a power of two $k$, the _cell_ of side $k$ of an element is obtained by dividing its coordinates by $k$ and rounding down. Start with the smallest $k$ that is at least every side. While $k >= 2$, send for each occupied cell of side $k$ a mask of $4$ or $8$ bits that tells which of its subcells of side $k\/2$ are occupied. The decoder knows the side lengths, hence can parse the masks and recovers $D$.

#lemma(lab: "lem:cells")[Let $a <= c$ be the sizes of the two lists. The number of occupied cells with $k >= 2$, not counting those with $k < a$ or with a quotient $q >= k$, is $O(c)$ for a relation at a core and $O(c + lg(q_* + 1))$ for a relation of a class.]
#proof[For $a <= k$ there are at most $ceil(c\/k)$ occupied cells with quotient coordinate $0$. This sums to $O(c)$ over powers of two $k <= c$. For larger $k$ there is one such cell per level.]

#prop(name: "correctness", lab: "prop:correct")[After each step the set of length-$m'$ substrings of the pool words is $S_(m')$.]
#proof[Every pool word occurs in the extended text. Conversely, consider an occurrence of $x in S_(m')$. If the first case of #R("lem:cover") applies, $x$ is a substring of $L U R$ for a pair in $E_U$. Otherwise there is a run that covers at least $14u >= h$ letters of $x$ and leaves at most $8u <= b$ on each side. If this run is medium, $x$ is a substring of $L w R$. If it is long, $x$ cannot contain letters on both sides of it. If $x$ meets an end of the run, it is a substring of the word added for that label. If $x$ lies inside a long run with a finite end, it occurs in the $m'+v$ template letters added there, which contain all $v$ phases. A run without a finite end consists of zeros.]

= The size of the representation

Throughout this section the selection rule has a random index and we bound the expected number of bits. Put $D = 128u$ at scale $u$.

== A potential for shifted occurrences

For $p in P$ and $d >= 1$ consider the words
$ T[p+1, p+d+1), quad T[p-d, p), quad T[p-d, p+d+1), $
which we call _forward_, _backward_ and _centered_. Fix one of the three directions and write $V(p,d)$ for the corresponding word. For a word $J$ let $Fac(J)$ be its set of substrings. Give each $J in S_(64d)$ a mass $x_J >= 0$ with $sum_J x_J = G$, and put
$ z(p,d) = sum_(J : V(p,d) in Fac(J)) x_J, quad Phi_d = sum_(p in P) mu_p ln z(p,d). $
Choose masses that maximize $Phi_d$, separately for each $d$ and each direction. A maximum exists: the masses range over a compact set, uniform masses give a finite value, and $Phi_d -> -infinity$ when some $z(p,d) -> 0$. The masses do not depend on the selection index.

#lemma(lab: "lem:master")[For every $J in S_(64d)$ we have $ sum_(p : V(p,d) in Fac(J)) mu_p / z(p,d) <= 1. $ Moreover $mu_p <= z(p,d) <= G$ for all $p in P$.]
#proof[Replace the masses $x$ by $(1-t) x + t G e_J$, where $e_J$ is the unit mass on $J$. The derivative of $Phi_d$ at $t = 0^+$ is
$ sum_(p : V(p,d) in Fac(J)) mu_p G / z(p,d) - sum_(p in P) mu_p = G (sum_(p : V(p,d) in Fac(J)) mu_p / z(p,d) - 1). $
It is at most $0$ by optimality. The word $V(p,d)$ has length at most $3d$ and occurs in some $J in S_(64d)$. The inequality for this $J$ gives $mu_p <= z(p,d)$.]

Let $lgp x = max(0, lg x)$.

#lemma(name: "telescoping", lab: "lem:tele")[For each direction, summing over all steps,
$ sum_"steps" sum_(p in P) mu_p lgp (z(p,u) / z(p,128u)) = O(G lg(n+2)). $]
#proof[It suffices to sum once over each power of two $u$ up to the largest scale used, since a scale has at most four steps. Consider first the sum with $lg$ in place of $lgp$. Split the exponents of $u$ into seven residue classes modulo $7$. In each class the sum telescopes, and by #R("lem:master") it is at most
$ sum_(p in P) mu_p lg (G \/ mu_p) <= G lg |P| <= G lg(n+2), $
where the first inequality is the entropy bound for the distribution $mu_p \/ G$.

It remains to bound the negative terms. Let $J in S_(64D)$, where $D = 128u$. A constant number of length-$64u$ windows of $J$, for instance with stride $32u$ and including the last window, contain every substring of $J$ of length at most $3u$. If $V(p,D) in Fac(J)$, then $V(p,u) in Fac(J)$, and so $V(p,u)$ lies in one of these windows. Each window is a word of $S_(64u)$. Applying #R("lem:master") to the windows, and using the masses at scale $D$,
$ sum_(p in P) mu_p z(p,D) / z(p,u) = sum_(J in S_(64D)) x_J sum_(p : V(p,D) in Fac(J)) mu_p / z(p,u) <= O(1) sum_J x_J = O(G). $
As $lgp y <= y \/ ln 2$, the absolute sum of the negative terms is $O(G)$ per scale. Adding it to the signed sum gives the claim.]

== Witnesses

Fix a step and a power of two $k >= 2$. By #R("lem:cells") it remains to count the occupied cells of side $k$ with $k < min(a_1, a_2)$ or with quotient $q >= k$. Call them _critical_. In each critical cell choose one element of the relation.

For a pair $(L, R)$ at a core $U$, let $A$ be the shortest suffix of $L$ that is a suffix of at most $k$ words of $cal(L)_U$, and let $B$ be the shortest prefix of $R$ that is a prefix of at most $k$ words of $cal(R)_U$. Both are nonempty because $k < min(a_1, a_2)$. Let $x = A U B$. For a triple $((i,L),(e,R),q)$ of a class, define $A$ and $B$ in the same way, but compare only with labels of medium runs that have the same phase, and require $A$ and $B$ to be nonempty. Let $x = A w B$, where $w$ is the whole run.

By #R("lem:mass") the occurrences of $x$ cover $mu$-mass at least $1$. So we can distribute one unit of charge for the cell over positions $p in P$ in $A(x)$, giving at most $mu_p$ to $p$. For each $p$ that receives charge fix an occurrence of $x$ that contains $p$. This occurrence has a center $j$, or a run, and actual labels $L'$ and $R'$ around it. We call the position $p$ with this center or run a _witness_ of the cell.

#lemma(lab: "lem:reuse")[The witness occurrence is at a center with core $U$, respectively at a medium run with the same class, phases and length. For fixed $k$, a pair of a position and a center or run is a witness for at most nine cells.]
#proof[The first claim holds by (S2) for centers. For runs, the last letter of $A$ and the first letter of $B$ are mismatches that fix both ends of the run. The words of $cal(L)_U$ with suffix $A$ are consecutive in the list and number at most $k$. They contain $L$ and $L'$, so the ranks of $L$ and $L'$ lie in the same or in neighboring blocks of length $k$. The same holds for $R$ and $R'$, and the quotient is determined by the run. So the center or run determines the cell up to $3 dot 3$ possibilities.]

== The cost of one level

The following lemma does the bookkeeping for all types of witnesses. One side of the relation is called the first side.

#lemma(name: "one level", lab: "lem:level")[Fix a step, a side length $k$ and a direction. Consider some charges $lambda_1, lambda_2, dots$, where $lambda_i <= mu_(p_i)$ is placed by a cell on the position $p_i$, and the total charge placed by a cell is at most $1$. Suppose there is a rooted forest whose $N$ leaves are the first-side labels of all groups (cores or classes), each leaf $X$ having a word $w(X)$ of length $m$ in $S_m$. Suppose every charge $i$ is assigned a node $a_i$ and a key $y_i$ such that
- #cond("C1") the leaves of a group below any node are consecutive in the list of that group. The actual first-side label of witness $i$ is below $a_i$, and at least $k$ leaves of its group are below $a_i$. Within the group, $y_i$ determines the actual opposite label and the quotient block;
- #cond("C2") $V(p_i,u) in Fac(w(X))$ for every leaf $X$ below $a_i$. For any leaf $X$ and position $p$, at most $K$ charges have $p_i = p$ and $X$ below $a_i$;
- #cond("C3") there are nonnegative weights on pairs (leaf, key) with total $W_0$ such that $z(p_i, 128u) <= W(a_i, y_i)$, where $W(a,y)$ is the sum of the weights of the pairs $(X,y)$ with $X$ below $a$.
Then the charges with $z(p_i,u) <= k^(1\/3) z(p_i,128u)$ sum to at most $(15 W_0 + K N) k^(-1\/3)$.]
#proof[Let $s(a)$ be the number of leaves below $a$, $f(a) = s(a)\/k$ and $Q = k^(1\/3)$.

_Exceptional nodes._ For a key $y$ call a node $a$ exceptional if $s(a) >= k$ and $W(a,y) > Q f(a)$, and keep only the highest exceptional nodes, whose subtrees are disjoint. We count the cells with a charge $i$ such that $y_i = y$ and $a_i$ lies in the subtree of a kept node $a$. Consider a group containing such cells and let $s'$ be the number of its leaves below $a$. By (C1), $s' >= k$, these leaves form an interval, and the interval meets at most $s'\/k + 2$ blocks of length $k$. By the proof of #R("lem:reuse") the first coordinate of the cell is one of these blocks or a neighbor, which leaves $s'\/k + 4 <= 5 s'\/k$ choices. The key leaves at most three choices for the opposite block and one for the quotient. Summing over the groups, at most $15 f(a) < 15 W(a,y)\/Q$ cells are counted at $a$. Summing over disjoint subtrees and all keys gives at most $15 W_0\/Q$ cells. Their total charge is at most $15 W_0\/Q$.

_Other charges._ If $a_i$ is in no kept subtree for $y_i$, then $W(a_i,y_i) <= Q f(a_i)$, because $s(a_i) >= k$. If also $z(p_i,u) <= Q z(p_i,128u)$, then $z(p_i,u) <= Q^2 f(a_i)$ by (C3). These charges sum to at most
$ Q^2 sum_i lambda_i f(a_i) / z(p_i,u) = Q^2 / k sum_X sum_(i : X "below" a_i) lambda_i / z(p_i,u) <= Q^2 / k dot K N. $
In the last step we used (C2) and #R("lem:master") for a word of $S_(64u)$ containing $w(X)$, which exists since $m <= 42u$.]

The remaining charges have $lg k < 3 lgp (z(p_i,u)\/z(p_i,128u))$. For a fixed witness and direction this holds for at most $3 lgp (z(p,u)\/z(p,128u))$ powers of two $k >= 2$, and by #R("lem:reuse") each contributes at most $9 mu_p$. Hence:

#cor(lab: "cor:rest")[Suppose that in every step each $p in P$ is, in expectation over the index, in witnesses with $O(1)$ centers or runs. Then the charges not covered by the bound of #R("lem:level") have total expectation $O(G lg(n+2))$ over all steps, levels and directions.]
#proof[The masses defining $z$ are independent of the index. The expected total is at most a constant times the sum in #R("lem:tele").]

== Witnesses at centers

#lemma(lab: "lem:regular")[The witnesses at centers can be split among the three directions so that (C1) to (C3) hold with $K = O(1)$ and $EE N, EE W_0 = O(G)$.]
#proof[Let $p$ and $j$ form a witness with actual labels $L', R'$. We use the forward direction if $p < j - 3u$, the backward direction if $p >= j + 3u$, and the centered direction otherwise.

_Forest, nodes and keys._ For the forward and centered directions the leaves are the words $L U$ for all cores $U$ of centers and all $L in cal(L)_U$. The core is a suffix of $L U$, so each leaf belongs to one group. The forest is the trie of the reversed words, with a node for each suffix. The key is $R'$. A forward witness is assigned the suffix $a = T[p+1, j+4u)$ of $L' U$, and a centered witness the suffix $a = U$. The backward direction is the mirror image: the leaves are the words $U R$, the nodes are prefixes, the key is $L'$, and $a = T[j-4u, p)$.

_(C1)._ Leaves $L U$ with a common suffix are consecutive in the order by reversed words. In the forward case, if $p$ lies in the part $A$ of the witness occurrence, the part of $a$ before $U$ is a proper suffix of $A$. By the choice of $A$ it is a suffix of more than $k$ words of $cal(L)_U$. If $p$ lies in $U$, then $a$ is a suffix of $U$ and all $|cal(L)_U| > k$ leaves of the group are below it. This also covers the centered case. The backward case is symmetric.

_(C2)._ In the forward case $V(p,u) = T[p+1, p+u+1)$ is contained in $a$, as $p < j - 3u$. In the centered case $T[p-u, p+u+1)$ is contained in $U$. For the second part, fix a leaf $X$ and a position $p$, and consider the centers $j$ of the charges in question. In all three cases $a$ contains the patch of $j$, at a fixed distance from the end of $a$ (the beginning in the backward case). So all these centers have the same patch. They lie within $128u$ of $p$. Those from transitions number $O(1)$ by #R("lem:runs"). The others come from starts with the same nonshort word of length $4u$. Such starts are more than $u$ apart, since a smaller distance would be a period of the word. So there are $O(1)$ centers, with at most nine charges each.

_(C3)._ Consider the forward and centered directions. For every $J in S_(64D)$ fix one occurrence of $J$, independently of the index. For every center whose patch lies inside this occurrence, let $X$ be its leaf and $y$ the $b$ letters after its core, read in the padded text even where they leave the occurrence of $J$, and add $x_J$ to the weight of $(X, y)$. Here $x_J$ is the mass defining $z(dot, D)$. An interval of length $64D = O(u)$ contains $O(1)$ centers in expectation by #R("lem:runs") and (S4), so $EE W_0 = O(sum_J x_J) = O(G)$.
To compare $W$ with $z(p,D)$, note that $V(p,D)$ contains $a R' = T[p+1, j+4u+b)$ in the forward case, because this word has length at most $2b + 8u <= 76u < D$. In the centered case it contains $U R'$. Let $J$ be a word with $V(p,D) in Fac(J)$. The fixed occurrence of $J$ then contains a copy of $a R'$. The patch lies inside $a$, so by (S2) this copy has a center at the corresponding place. The leaf of that center ends with $a$, and its opposite label is $R'$. So $J$ contributes $x_J$ to $W(a, R')$, and $z(p,D) <= W(a,R')$. The core at the copy may differ from $U$ when $a$ is shorter than $U$. This is harmless since neither the forest nor the key refers to it.

_Number of leaves._ Distribute a unit charge for each leaf over the marked positions in the occurrences of its word of length $m$. An occurrence containing $p$ determines a center within $128u$ of $p$, and that center determines the leaf. As $p$ has $O(1)$ such centers in expectation, $EE N = O(G)$.]

== Witnesses at runs

#lemma(lab: "lem:labels")[In every step the number of labels of runs is $O(G)$.]
#proof[Distribute a unit charge for each label over the marked positions in the occurrences of its word of length $m$. An occurrence containing $p$ determines an end of a run within distance $m$ of $p$. By #R("lem:runs") there are $O(1)$ such ends, and each determines its label.]

#lemma(lab: "lem:touch")[For a finite maximal run $I$ with least period $v$ and length $r >= 8v$, let $I^+$ be $I$ extended by one position at each end. For every position $p$,
$ sum_(I : p in I^+) (1 + lg(r\/v)) = O(lg(n+2)). $]
#proof[Count $I$ once for each power of two $t$ in $[v, r\/4]$. There are $Omega(1 + lg(r\/v))$ such powers since $r\/4 >= 2v$. Fix $t$. By #R("lem:overlap") two of the runs counted at $t$ cannot share $2t$ positions. Each has length at least $4t$, so it contains one of the four intervals $[p, p+2t)$, $[p+1, p+1+2t)$, $[p-2t, p)$ and $[p-2t+1, p+1)$. So $O(1)$ runs are counted at $t$. A finite run contains fewer than $v$ padding letters at each end, since $v$ consecutive zeros would make its template zero. Hence $r <= n + 2v <= n + r\/4$ and $t = O(n)$.]

#lemma(lab: "lem:qcost")[Over all steps, the codes of the quotients $q_*$, the terms $lg(q_*+1)$ in #R("lem:cells"), and the charges on positions $p in I^+$ from cells with $q >= k$ and witness run $I$ total $O(G lg(n+2))$.]
#proof[A medium run has $8u <= r < 49u$, so it is used in $O(1)$ steps. For the quotient $q_*$ of a class take a run attaining it, extended by the two mismatching letters, and distribute one unit over the occurrences of this word. Every occurrence is a run $I$ of the same class and length with $p in I^+$. So the cost is at most $sum_p mu_p sum_(I : p in I^+) O(1 + lg(r\/v))$. For the cells with $q >= k$, a witness run $I$ with $p in I^+$ has at most nine cells for each of $O(1 + lg q)$ levels. Apply #R("lem:touch").]

#lemma(lab: "lem:periodic")[The other charges from critical cells of classes can be split among four families, each satisfying (C1) to (C3) with $K = O(1)$, $N = O(G)$ and $W_0 = O(G)$ for every index. For $p in P$, only $O(1)$ runs occur in witnesses with $p$ in a given step.]
#proof[Let the actual run of a witness be $[s, s+r)$, with $8u <= r < m' + v <= 49u$. The last claim holds since all relevant positions are within $128u$ of an end of the run. The forest has one root for each class with a medium run, then branches by the phase, then by the letters of the reversed left flank $L$. Its leaves are the left labels of medium runs. The word of a leaf is $L$ followed by $h$ letters of the run. The key consists of the right label and the quotient block. We describe the two families with first side left. The other two are mirror images.

_Outside, $p < s-1$._ Use the forward direction. Assign the node $a$ given by the phase of $s$ and the suffix $T[p+1, s)$ of $L'$. This suffix is nonempty. It is a proper suffix of $A$, so more than $k$ medium labels of the class with this phase share it by the choice of $A$. This gives (C1). Every leaf below $a$ has a word ending in $T[p+1, s+h)$, which contains $V(p,u)$. With the bound on the number of runs this gives (C2). For (C3), fix an occurrence of each $J in S_(64D)$, and for every medium run in it for which both mismatching neighbors are visible add $x_J$ to its label and key. By #R("lem:runs") there are $O(1)$ such runs, so $W_0 = O(G)$. The word $V(p,D)$ contains $T[p+1, s+r+b)$, whose length is at most $2b + 49u <= 117u < D$. A copy of it shows both mismatches, hence has the same class, phases, length and right label, and a left label below $a$.

_Inside or adjacent, $s-1 <= p < s + floor(r\/2)$._ By #R("lem:qcost") we may assume $q < k$. The cell is critical, so $k$ is smaller than both lists of the class. Use the forward direction and assign the root of the class. Then (C1) holds. At least $ceil(r\/2) >= 4u$ letters of the run lie strictly after $p$. So $V(p,u)$ is a word of length $u$ of the template. It occurs in every segment of $h = 8u$ letters of the template, whatever its phase, since $v + u - 1 <= 2u$. This gives (C2). The word $V(p,D)$ contains the last $4u$ letters of the run and $R'$, because $49u + b <= 83u < D$. For (C3) use new weights. In the fixed occurrence of $J$ consider every place where $4u$ letters of period at most $u$ are followed by a mismatch. By #R("lem:overlap") the template, the class and the end phase are determined there. Read the $b$ letters $R$ after the $4u$ letters in the padded text. If the resulting right label is the label of a medium run of its class, add $x_J$ to the pair formed by an arbitrary leaf below the root of the class and the key consisting of this right label and quotient block $0$. There are $O(1)$ such places by #R("lem:runs"), so $W_0 = O(G)$, and $z(p,D)$ is at most the weight at the root with the key of the witness. The run inside $J$ may be cut off and shorter than $h$. This does not matter, as only its last $4u$ letters are used.

By #R("lem:labels"), $N = O(G)$ in both families.]

== Total size

#prop(lab: "prop:size")[With any selection rule at each step, the expected length of the representation without the index is $O(G lg(n+2)) = O(gamma_f lg(n+2))$ bits.]
#proof[The initial data cost $O(G lg(n+2))$ bits. In each step the lists have expected total size $O(G)$ by #R("lem:regular") and #R("lem:labels"). This bounds the flags and, with #R("lem:qcost"), the noncritical cells of #R("lem:cells"). The number of critical cells equals their total charge. For each $k$ the charges covered by #R("lem:level") have expectation $O(G k^(-1\/3))$, which sums to $O(G)$ over powers of two. There are $O(lg n)$ steps. The remaining charges are bounded by #R("cor:rest") and #R("lem:qcost").]

#theorem(name: "size bound, nonuniform", lab: "thm:exist")[For every $n$ there is a code for the strings of length $n$ over ${1, dots, n}$ that uses $O(gamma_f lg(n+2))$ bits for each string.]
#proof[Let $n >= 2$ and use the rule of #R("lem:rand") at every step. By Markov's inequality, for each string $T$ a random index gives at most twice the expected length with probability at least $1\/2$. Draw $M = ceil(n lg n) + 1$ independent indices. The probability that all of them fail for $T$ is at most $2^(-M) < n^(-n)$. As there are $n^n$ strings, some fixed list of $M$ indices contains a good one for every string. Fix this list as part of the code, and send the position of a good index in $O(lg n)$ bits.]

This proves the space bound of #R("thm:main") and the reachability of $gamma$. The next section makes the code explicit and efficient.

= A deterministic and efficient code

We construct, from $S_m$ alone, a selection rule at each step whose index is common to all steps and has $O(lg n)$ bits. Call the distinct nonshort words of length $4u$ in $S_(4u)$ _names_. A _list_ is a sequence of $u$ consecutive nonshort starts, together with their names, which are distinct by the proof of #R("lem:rand"). Put
$ lambda = ceil(lg(n+2)), quad rho = min(u, lambda), quad beta = max(1, 2^floor(lg(u \/ (64 lambda)))). $
We color the names with $beta$ colors so that every list has at least $rho$ names of each color, and then construct few orders of the names in which no name wins too often. Note that $u <= 128 beta rho$.

#lemma(lab: "lem:retain")[From $S_m$ one can determine at most $n\/u$ words of $S_m$ that together contain every word of $S_(5u)$, and hence every list.]
#proof[Go through the words $H in S_(5u)$ in lexicographic order. If $H$ is not yet covered, retain the first word of $S_m$ that has $H$ at offset $5u$, and mark all its substrings of length $5u$ as covered. Such a word exists because of the padding and $m >= 24u$. Fix an occurrence of each retained word and consider the designated copies of the words $H$ in them. If a later copy met an earlier one, it would lie inside the occurrence of the earlier retained word, since that word extends by at least $5u$ on both sides of its designated copy. So the later $H$ would have been covered. The copies are thus disjoint intervals of length $5u$, and all but at most one meet $[0,n)$. Their number is at most $n\/(5u) + 3 <= n\/u$, as $n > m >= 24u$. A list spans $5u-1$ letters.]

The retained words have total length at most $42n$.

#lemma(lab: "lem:color")[One can determine a coloring of the names with $beta$ colors such that every list has at least $rho$ names of each color.]
#proof[If $beta = 1$ this is clear, since a list has $u >= rho$ names. Let $beta > 1$. Then $rho = lambda$ and $u\/(2 beta) >= 32 lambda$. Cut the sequence of starts in each retained word into tiles of $u\/2$ consecutive starts, dropping an incomplete last tile. Every list in a retained word contains a tile, so it suffices to treat the at most $84n\/u$ tiles all of whose starts are nonshort. For a uniformly random coloring let $X_(I,c)$ be the number of names of color $c$ in tile $I$. Then
$ EE sum_(I,c) 2^(-X_(I,c)) <= 84 n / u dot beta (1 - 1/(2 beta))^(u\/2) <= 84 n e^(-16 lambda). $
Fix the bits of the colors one after another, from the most to the least significant bit and in lexicographic order of the names within each bit, always choosing the value with the smaller conditional expectation. When a bit is being fixed, consider a tile and a prefix of color bits that leaves $c$ possible colors. If $a_0$ and $a_1$ names of the tile with this prefix have received the bit $0$ and $1$, and $f$ are undecided, the contribution is
$ c/2 ((1 - 1/c)^(a_0) + (1 - 1/c)^(a_1)) (1 - 1/(2c))^f. $
We compute the powers with rounding to multiples of $2^(-32 lambda)$. Each contribution then has error at most $2 n^2 2^(-32 lambda)$, and at most $42 n lambda$ contributions change. The final sum is less than $2^(-lambda)$, so every $X_(I,c)$ exceeds $lambda$.]

For each list and each of its two ends form a _record_: the name at that end, called its _head_, and the $rho - 1$ nearest other names of the same color in the list. By #R("lem:color") these exist. By #R("lem:retain") there are at most $84n$ distinct records.

#lemma(lab: "lem:orders")[Let $M_0$ be the least power of two with $M_0 >= rho lambda$. One can determine $M_0$ orders of the names such that every record has its head first in at most $O(M_0 \/ rho)$ of them.]
#proof[Construct the orders in rounds. In a round, a record $E$ whose head has been first in $w$ earlier rounds has weight $2^w$. All records are live at the start of the round. Repeatedly append to the order the lexicographically first unused name $x$ for which
$ rho sum_(E "live, head" x) 2^(w(E)) <= sum_(E "live," x in E) 2^(w(E)), $
and then retire all live records that contain $x$. Those with head $x$ have their head first in this round. Such a name exists: a live record has all its $rho$ names unused, so both sides have the same sum over the unused names. When no record is live, append the remaining names. Summing the inequalities, the records won in a round have at most a fraction $1\/rho$ of the total weight. So the total weight after all rounds is at most $84n (1 + 1\/rho)^(M_0)$, and a record is won at most $lg(84n) + M_0 \/ (rho ln 2) = O(M_0\/rho)$ times.]

#lemma(lab: "lem:detsel")[Let $omega = (omega_1, omega_2)$ be uniform, where $omega_1$ ranges over ${0, dots, beta_max - 1}$, $beta_max$ is the largest value of $beta$ in the schedule, and $omega_2$ ranges over ${0, dots, M_max - 1}$, where $M_max$ is the least power of two at least $lambda^2$. At each step use the color $omega_1 mod beta$ and the order numbered $omega_2 mod M_0$. Select all transitions, and every nonshort start whose name has the chosen color and is first in one of its records, as the head for a list that ends or begins at this start. This is a selection rule with an index of $O(lg n)$ bits.]
#proof[All ranges are powers of two, so at each step the color and the order are uniform and independent. (S1) is clear. For (S2), the two lists with the start at an end lie in the patch, and coloring and orders depend only on $S_m$. For (S4), a nontransition is selected with probability at most $1\/beta dot O(1\/rho) = O(1\/u)$. For (S3), consider $2u$ consecutive nonshort starts. By #R("lem:color") the chosen color occurs. Take a start whose name comes first among the names of this color in the stretch. It is an end of a list inside the stretch, and it is first in the corresponding record.]

#lemma(lab: "lem:index")[There is an index for which the representation has $O(gamma_f lg(n+2))$ bits and all pools together have total length $O(n lg n)$. The encoder can find it in $n lg^(O(1)) n$ time.]
#proof[The masks and pool words belonging to a core $U$ do not depend on the index, except that they are present only if $U$ is the core of a center. The contribution of the runs does not depend on it at all. At a step there are $O(n)$ distinct words $L U R$, each of length $O(u)$. Those at nontransitions are present with probability $O(1\/u)$, and there are $O(1 + n\/u)$ transitions. So the expected pool length per step is $O(n)$. The runs contribute $O(n)$, since their ends are more than $2u$ apart. Let $Lambda$ be the total pool length. At least half of the indices satisfy $Lambda <= 2 EE Lambda = O(n lg n)$. The cheapest of these has at most twice the expected number of bits, which is $O(gamma_f lg(n+2))$ by #R("prop:size").

To find it, compute the cost and the pool length of every core once. At each step make a table indexed by color and order. A core at a nontransition contributes to one color and to the orders in which it wins, and the transitions contribute a common term. Add these tables, extended periodically to the common index range, which has $O(n lambda^2)$ elements.]

#proof[of #R("thm:main")][The size follows from #R("lem:index") and correctness from #R("prop:correct"). It remains to bound the time. Let $M$ be the total length of the current pool, or $O(n)$ in the encoder, which works on $T$ with $O(u)$ zeros on each side.

_Naming._ Rank all substrings of the pool words of a fixed length by prefix doubling with sorting, also for the reversed words. For $O(1)$ lengths per step this takes $O(M lg^2 n)$ time. All ranks refer to the sorted order of distinct words, so the encoder and the decoder obtain the same results.

_Periods._ For a start $t$, let $w <= u$ be the distance to the next occurrence of the word $T[t, t+2u)$, if there is one within distance $u$. Test with ranks whether $w$ is a period of $T[t, t+4u)$. If this window has a period $v <= u$, then $w <= v$. The window then agrees on $2u + w >= v + w$ positions with a template of period $v$ and one of period $w$, so $w$ is a period by #R("lem:overlap"), and it is the least one. This finds the short starts, the runs, and, by ranking rotations of a doubled period, their classes and phases. In a pool word we use an end of a run only if the mismatch and the flank of length $b$ are visible. No label is lost since the pool contains every word of $S_m$.

_Selection._ #R("lem:retain") needs one scan for the first word of $S_m$ around each word of length $5u$. #R("lem:color") updates $O(n lambda)$ counters, with arithmetic on numbers of $O(lg n)$ bits. In #R("lem:orders") each of the $O(lambda^2)$ rounds retires $O(n)$ records of $rho <= lambda$ names. A heap of the names that satisfy the inequality supports each update in $O(lg n)$ time.

_Relations._ The encoder sorts $O(n)$ rank triples per step and computes the occupied cells level by level. The decoder parses the masks and writes the pool words of the selected index. All this takes $(M + n) lg^(O(1)) n$ time per step. The sum of $M$ over all steps is $O(n lg n)$ by #R("lem:index").]

= Counting strings by attractor size

We prove #R("thm:count"). In this section $0$ is one of the $sigma$ letters and there is no padding. The upper bounds follow from #R("thm:main"), which gives an injective code, and from the total number $sigma^n$ of strings. For the lower bounds we need strings whose $gamma$ is exactly $g$.

#lemma(name: "contraction", lab: "lem:contract")[Let $0^R$ with $R >= 2$ be the unique longest run of zeros in $T$. Shortening this run by one letter does not increase $gamma$. Appending a letter to a string increases $gamma$ by at most $1$.]
#proof[For the second claim, add the last position to an attractor. For the first, let $Gamma$ be an attractor of $T$. It contains a position in the run, because $0^R$ occurs only once. Number the positions of the run $0, dots, R-1$, map position $i$ to $min(i, R-2)$ in the shortened run, and keep the marks outside the run at their letters. Let $x$ be a substring of the new string $T'$.

If $x = 0^l$, then $l <= R-1$, and $x$ has an occurrence in the shortened run that contains a given mark. If some occurrence of $x$ in $T'$ contains the whole shortened run, it contains a mark. Otherwise $x$ contains a nonzero letter and occurs in $T'$ either outside the run or with only a proper initial or final part of it. So $x$ occurs in $T$, and it does not contain $0^R$. Take an occurrence in $T$ that contains a mark. If it avoids the run, it survives. If it uses the first $l <= R-1$ zeros of the run, a mark among them is at $i <= l-1 <= R-2$ and is fixed by the map. If it uses the last $l <= R-1$ zeros, a mark among them has $i >= R-l$ and is mapped to a position at least $R-1-l$, which is among the last $l$ zeros of the shortened run. So the corresponding occurrence in $T'$ contains a mark.]

Let $X, Y$ be fixed and $T_j = X 0^(n-|X|-j) Y[0,j)$. The string $T_(j+1)$ arises from $T_j$ by a contraction and an appended letter. So $gamma(T_(j+1)) <= gamma(T_j) + 1$ as long as the middle block lies in the unique longest run of zeros of $T_j$. If $gamma(T_0) <= g$ and $gamma(T_j) >= g$ for some later $j$, then some $T_j$ has $gamma = g$ exactly. For fixed $|X|$, different $X$ give different strings. A string with at least $g l$ distinct substrings of length $l$ has $gamma >= g$, since a position lies in at most $l$ of them.

*Small $g$.* Let $2 <= g <= sqrt(n)$. For $g = 2$ the strings $1^a 0^(n-a)$ with $0 < a < n$ suffice. Let $g >= 3$. Let $X$ range over the binary strings of length $floor(n\/4)$ that start with $1$ and have $g-1$ runs of equal letters. There are $binom(floor(n\/4)-1, g-2) = 2^(Omega(g lg n))$ of them. The last positions of the runs form an attractor of $T_0$, so $gamma(T_0) <= g$. Let $Y$ be $(g+1) ell - 1$ consecutive letters of a de Bruijn cycle of order $ell$. It has $g ell$ distinct substrings of length $ell$, and $|Y| = o(n)$, so the middle block remains the longest run and $gamma >= g$ at the end.

*Large $g$.* Let $sqrt(n) < g <= floor(n\/ell)$. Put $t = 1 + floor(log_sigma (g\/8))$ and $m_0 = floor(g t \/ 2)$. For large $n$, $1 <= t <= ell$ and $m_0 <= n\/2$. Every string of length $m_0$ has an attractor of size at most $g\/2 + g\/4 <= g-1$: take every $t$-th position, and one position for each shorter substring, of which there are at most $sum_(i=1)^(t-1) sigma^i <= g\/4$. Moreover $m_0 lg sigma = Omega(g lg n)$.

#lemma(lab: "lem:cont")[In the de Bruijn cycles of order $ell$ over $sigma$ letters, the block $0^ell$ can be followed by $sigma^(Omega(m_0))$ different strings of length $m_0$.]
#proof[Consider the graph whose vertices are the words of length $ell-1$ and whose edges are the words of length $ell$. The root is $0^(ell-1)$. Order the exits of each vertex, the loop being first at the root. If the last exits of the other vertices lead to the root along paths, then always leaving by the first unused exit gives an Euler tour: the walk can stop only at the root, and if a vertex had an unused exit, following last exits would lead to an unused exit at the root.

Let $sigma >= 3$. Put the exit $0$ last at each vertex other than the root and permute the other exits uniformly and independently. Fix a string of length $m_0$. If the corresponding walk leaves a vertex $d$ times, the number of choices available at these times is $sigma-1, sigma-2, dots, 1$ and finally $1$. This sequence is decreasing, so the product of its first $d$ terms is at least $((sigma-1)!)^(d\/sigma)$. So the string has probability at most $((sigma-1)!)^(-m_0\/sigma) = sigma^(-Omega(m_0))$, uniformly in $sigma >= 3$.

Let $sigma = 2$. At each vertex other than the root that begins with $0$, put the exit $0$ last. Group the vertices into rotation classes. When the walk first visits a vertex beginning with $1$, choose the order of its exits by a fair coin, unless it is the last unvisited vertex beginning with $1$ in its class. In that case put the exit $0$ last. Do the same at vertices never visited. A last exit never increases the number of ones, and it preserves this number only if it rotates the word. So a cycle of last exits away from the root would be a whole rotation class. But in every class some vertex beginning with $1$ has $0$ last, which reduces the number of ones. So the walk is an Euler tour.
Consider the first $m_0$ edges after the loop. They are distinct words of length $ell$, and at most $16^(ell\/32) (17\/16)^ell < 2^(ell\/3) = o(m_0)$ words have at most $ell\/32$ ones. So the ones in these words sum to $Omega(m_0 ell)$, and $Omega(m_0)$ of the edges start with a $1$. As each vertex has two exits, $Omega(m_0)$ distinct vertices beginning with $1$ are visited. At most half of those in a class with at least two such vertices had a forced order. Only $O(ell)$ classes have exactly one, as they come from primitive words with a single $1$. So every walk uses $Omega(m_0)$ fair coins, and a fixed string has probability $2^(-Omega(m_0))$.]

Reverse the cycles. Then $sigma^(Omega(m_0))$ strings $X$ of length $m_0$ can precede $0^ell$. Let $Y$ be the $n - m_0 - ell$ letters after this block in the cycle for $X$, which is possible as $n <= sigma^ell$. In $X 0^ell Y$ all $n - ell + 1$ substrings of length $ell$ are distinct, so
$ gamma(X 0^ell Y) >= ceil((n - ell + 1)\/ell) = floor(n\/ell) >= g. $
The block $0^ell$ occurs once, so its neighbors are nonzero, and $X$ and $Y$ contain only shorter runs of zeros. Hence the middle block is the unique longest run of zeros in every $T_j$ that has to be contracted. Finally $gamma(T_0) <= g$, using the attractor of $X$ and the first zero of the block. So each $X$ gives a string with $gamma = g$, and the number of these strings is $2^(Omega(m_0 lg sigma)) = 2^(Omega(g lg n))$. This proves part 1.

For part 2, note that $gamma = g$ implies $gamma <= g$ and $gamma_f <= g$. This gives the lower bound for $g <= g_0 = floor(n\/ell)$. For larger $g$ use the strings with $gamma = g_0$. The logarithm of their number is $Omega(g_0 lg n) = Omega(n lg sigma)$ because $ell <= 2 log_sigma n$. #qed

= Checks and open questions

*Finite checks.* The accompanying programs contain two implementations of the code written independently of each other. Decoding from the bit string alone recovered all intermediate sets $S_m$ on all strings over two, three and four letters up to lengths 11, 7 and 5 and on about $1600$ longer structured strings. The conditions of #R("lem:regular") and #R("lem:periodic") were tested on about $1.5$ million witnesses, including copies with a changed core. For Fibonacci and Thue-Morse words up to length $2^19$ the size without $S_24$ grows by a nearly constant amount when $n$ is multiplied by $4$. For small random instances $gamma_f$ was computed exactly by linear programming. #R("lem:contract") was tested exhaustively on short strings. Such tests can refute the statements but do not prove them, and they say nothing about large $n$. In these experiments the size was up to about $1000 gamma lg n$ bits, so the code is of theoretical interest only.

*Open questions.*
+ Is there a data structure of $O(gamma)$ words that returns any letter of $T$ in polylogarithmic time? With $O(gamma log(n\/gamma))$ words this is known @KP.
+ Can the representation be computed from a compressed form of $T$ in time that depends on the compressed size?
+ How large can $gamma \/ gamma_f$ be?
+ What is the exact order of the number of strings with $gamma = g$ for $g > floor(n\/ceil(log_sigma n))$?

#set heading(numbering: none)
#bibliography("refs.yml", title: "References", style: "association-for-computing-machinery")
