#set document(title:"A sublogarithmic approximation for the smallest grammar",author:"H. J. Yeo")
#let ko = false
#let tr(e,k) = if ko {k} else {e}
#let running = [A sublogarithmic approximation for the smallest grammar]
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
#let Pr = math.op("Pr")
#titleblock([A sublogarithmic approximation \ for the smallest grammar],none,[22 December 2026])
#abstract[The smallest grammar problem asks for a shortest context-free grammar that generates exactly one given string $T$ of length $n$. Let $g$ be the optimal size. The best approximation ratio known to us is $O(log(n\/g))$, from the early 2000s. We give a deterministic linear-time algorithm with ratio $O(log(n\/g) \/ log log(n\/g))$. By a reduction of Charikar et al., a ratio of $o(log n \/ log log n)$ would improve the classical method of Yao for computing a set of powers, so our ratio reaches a known barrier. The same algorithm gives bounds on $g$ in terms of the substring complexity $delta$ and the smallest string attractor size $gamma$. We show that the joint bound is tight up to a constant factor for all pairs of orders of magnitude of $delta$ and $gamma$ in a natural range. Whether a constant ratio is possible remains open.]

= Introduction

A _grammar_ for a nonempty string $T$ is a sequence of rules. Each rule defines a new variable by a nonempty sequence of letters and earlier variables, and the last variable generates $T$. The _size_ of the grammar is the sum of the lengths of all right-hand sides. Let $g = g(T)$ be the smallest size. For example $A -> a a$, $B -> A A$, $S -> B B b$ has size $7$ and generates $a^8 b$.

Computing $g$ is NP-hard, and so is approximating it within some constant larger than one @CLL. Rytter @Ryt and Charikar et al. @CLL gave polynomial-time algorithms with ratio $O(log(n\/g))$, and Jeż @Jez gave simpler ones. We are not aware of a better ratio.

There is a reason to expect difficulties below a certain point. Generating a set of powers $a^(k_1), dots, a^(k_q)$ is a special case, related to addition chains. Yao's method @Yao has ratio $O(log n \/ log log n)$ there. Charikar et al. (@CLL, Section V-B; see also @Hucke) show that a grammar compressor with ratio $o(log n \/ log log n)$ would improve on it. This is a statement about powers. It does not give an algorithm of that ratio for arbitrary strings, although a recent survey table @Bien lists the order $log n \/ log log n$ without a construction.

== Results

Put $ell(x) = 1 + ln(n\/x)$ for $1 <= x <= n$.

#theorem(lab: "thm:main")[There is a deterministic algorithm that constructs, for every string $T$ of length $n$, a grammar of size
$ O(g dot ell(g)/ln(2 + ell(g))). $
It takes $O(n)$ time on a word RAM for polynomially bounded integer alphabets. If $T$ is given by a grammar of size $m$, a second implementation takes $m (1 + log n)^(O(1))$ time.]

To our knowledge, this is the first improvement on the order $log(n\/g)$ for arbitrary strings.

Let $d_k$ be the number of distinct substrings of length $k$ of $T$ and $delta = max_k d_k \/ k$. A _string attractor_ @KP is a set of positions such that every nonempty substring has an occurrence containing one of them. Let $gamma$ be the smallest size of an attractor.

#theorem(lab: "thm:joint")[The grammar of #R("thm:main") also has size
$ O((gamma ell(gamma))/ln(2 + gamma\/delta)) quad "and" quad O((delta ell(delta)^2)/ln(2 + ell(delta))). $
The first bound is tight: for all integers $r, d >= 1$ and $n >= d dot 4^(r+2)$ there is a string of length $n$ with $delta = Theta(d)$, $gamma = Theta(d r)$ and $g = Omega(gamma ell(gamma) \/ ln(2 + gamma\/delta))$.]

The second bound matches a lower bound of Kociumaka, Navarro and Prezza @KNP.

== Ideas

*Skipping levels.* Parse $T$ into blocks by locally consistent rounds, where round $j$ merges blocks of length up to about $(3\/2)^j$. This is the restricted block compression of Kociumaka, Navarro and Olivares @KNO. A string has $O(gamma)$ distinct blocks at every level, which gives a grammar of size about $gamma ell(gamma)$. To gain a factor $b$ we write rules only for every $b$-th level. A block of one written level is then a row of up to about $B^2$ blocks of the previous one, where $B = (3\/2)^b$, and the question is how to write these rows cheaply.

*A hidden list.* The optimal grammar implies that the short rows are not arbitrary. There is a list of $O(g)$ strings, summed over all scales, such that each short row consists of two pieces of listed strings and $O(1)$ further blocks (#R("lem:gcover") and #R("lem:short")). We do not know the list. The algorithm keeps a dictionary and factors each row into as few dictionary words as possible. If too many are needed, it puts all substrings of the row into the dictionary. Every such failure reveals at least one new member of the hidden family, so there are few failures. All of them together cost $O(g B^8)$, which is small if $B$ is a small power of $ell(g)$.

*Powers.* Long rows come from long groups, which are rare for a suitable order of the blocks, and from runs $X^k$. The exponent $k$ is written in base about $B$, which takes about $log_B k$ symbols. A long run stays a single block on about $log_B k$ later written levels. Hence the digits can be charged to blocks that are counted anyway (#R("lem:digits")).

== Status of this draft

The proof was found by an AI system (GPT-6.3 Astra) working for the author. A second AI system (Claude Opus 5.6) checked the proof step by step, wrote separate test programs, and prepared this exposition. No human expert has verified the argument yet. The size bounds are proved in Sections 2 to 4 and do not depend on the implementation in Section 5.

= Preliminaries

== Measures

Positions are $0, dots, n-1$ and intervals are half open. Put $F(x) = x ell(x)$. Both $F$ and $x\/ln(2+x)$ are increasing on $[1,n]$ and $[0, infinity)$. We use
$ delta <= gamma <= g <= n. $
The first inequality holds since one position lies in at most $k$ distinct substrings of length $k$. The second is due to Kempa and Prezza @KP. Throughout,
$ A = F(gamma), quad D = F(delta), quad h = min(g, D). $

Fix a smallest grammar and split its right-hand sides into binary rules, sharing equal letters. This gives a directed acyclic graph with $O(g)$ vertices and $O(g)$ child references. Each vertex $v$ expands to a substring of $T$, for which we fix an occurrence. Its length is $|v|$. We call this the _optimal graph_. It is used only in the analysis.

== Covers

Let $1 <= s <= H$. A list of substrings of $T$ of length at most $2H$, each with a fixed occurrence, is an _$(s,H)$-cover_ if every substring of $T$ of length at most $H$ can be split into at most two pieces such that each piece, after removing fewer than $s$ letters from one of its ends, is empty or occurs in a listed string.

#lemma(lab: "lem:gcover")[Let $B >= 2$, and let $H = C B^a s$ with a constant $C >= 1$ and a constant integer $a >= 0$. For the scales $s = B^i <= n$ there are $(s,H)$-covers of total size $O(g)$. The constant does not depend on $B$.]
#proof[At scale $s$ list the expansions of all vertices of the optimal graph with length in $[s,H]$. A vertex is listed at $O(1)$ scales.

Next we list prefixes of long vertices. From each vertex $v$ with $|v| > H$ draw an edge to its first child longer than $H$, if there is one. The weight $w$ of the edge is the number of letters before that child, so $w <= H$. We get a forest whose sinks have length in $(H, 2H]$. Mark the sinks. Go through the other vertices by decreasing distance to their sink. If no marked vertex lies on the path from $v$ to the sink at distance less than $s$ from $v$, mark the furthest vertex $u$ on the path at distance less than $s$, and charge the part of the path from $v$ through the edge leaving $u$. The sum of $min(1, w\/s)$ over the charged edges is at least $1$. The charged paths are disjoint: if a later vertex $v'$ shares a charged edge, its path passes through $u$, and its distance to $u$ is at most that of $v$, so $v'$ is not marked. For every marked vertex list its prefix of length $floor(H)$. By construction, a prefix of length at most $H$ of any long vertex lies in a listed prefix after removing fewer than $s$ initial letters. Treat suffixes symmetrically.

A vertex is a sink at $O(1)$ scales. An edge of weight $w > 0$ contributes $O(1)$ in total from the scales with $s <= w <= H$, and at most $sum_(s > w) w\/s <= 2$ from the others. So the total size is $O(g)$.

Now take a substring of length at most $H$, fix an occurrence, and descend in the derivation tree to the lowest node that contains it. If the node has length at most $H$, its expansion is listed or shorter than $s$. Otherwise the substring is a suffix of the left child followed by a prefix of the right child. Each part is covered by a listed suffix or prefix if the child is longer than $H$, by the listed child if its length is in $[s,H]$, and is removed if the child is shorter than $s$.]

#lemma(lab: "lem:dcover")[In the setting of #R("lem:gcover") there are also $(s,H)$-covers of total size $O(D)$.]
#proof[Put $m = floor(H)$. If $2m >= n$ list $T$. Otherwise let $U$ be the union of the leftmost occurrences of all substrings of length $m$. If $i in U$ has distance at least $m$ from both ends, then $T[i-m, i+m)$ is a leftmost occurrence, because an earlier copy would contain an earlier copy of the chosen interval through $i$. So $|U| <= 2m + d_(2m) <= 2m(1+delta)$. Cut $T$ into cells of length $m$. For each cell in which a leftmost occurrence starts, list the cell together with the next one. Occurrences chosen from cells of the same parity are disjoint, so at most $2|U|\/m = O(delta)$ strings are listed. Clearly at most $1 + n\/m$ are listed. Every substring of length at most $H$ extends to one of length $m$, or $T$ itself is listed. The sum of $min(delta, 1 + n\/H)$ over the scales is $O(delta ell(delta))$.]

For each family of scales we use the smaller of the two covers. Its total size is $O(h)$.

#lemma(lab: "lem:params")[We have $gamma = O(h)$, $h <= A$ and $A\/h = O(ell(delta))$.]
#proof[Use the lists of #R("lem:dcover") for $H = 1, 2, 4, dots$ up to the first power of two that is at least $n$. In each listed string mark every $ceil(H\/4)$-th letter. Every substring with length in $(H\/2, H]$ lies in a listed string and contains a mark there. So $gamma = O(D)$, and $gamma <= g$. Next, $h <= D = F(delta) <= F(gamma) = A$. Finally $A\/D = gamma ell(gamma) \/ (delta ell(delta)) <= gamma\/delta = O(ell(delta))$ and $A\/g <= ell(gamma) <= ell(delta)$.]

== The main bound

#prop(lab: "prop:master")[There is a grammar for $T$ of size $O(display(A/ln(2 + A\/h)))$.]

Sections 3 and 4 prove this. It implies the upper bounds in both theorems. For #R("thm:main") use $h <= g$ and $A = F(gamma) <= g ell(g)$, together with the monotonicity of $x\/ln(2 + x\/g)$. For the first bound of #R("thm:joint") use $h <= D$ and $A\/D = Theta(gamma\/delta)$. The last relation holds because $gamma\/delta = O(ell(delta))$ by #R("lem:params"), hence $ell(gamma) = ell(delta) - ln(gamma\/delta) = Theta(ell(delta))$. For the second bound insert $A = O(delta ell(delta)^2)$ and $h <= D$.

= Block partitions

== Definition and density

Put $s_j = (3\/2)^j$ and $u_j = floor(s_j)$. We define partitions $P_0, I_0, P_1, I_1, dots$ of $T$ into blocks. Each block carries a _label_, which records its list of child labels, also when there is only one child. So equal labels have equal expansions and equal histories. The blocks of $P_0$ are the letters. At step $j$ a block is _active_ if its length is at most $u_j$.

- *Run pass* $P_j -> I_j$. Merge every maximal run of equal active labels. Afterwards neighboring active labels are different.
- *Group pass* $I_j -> P_(j+1)$. Fix an order of the active labels of $I_j$. In each maximal stretch of active blocks, cut before every block that is a strict local minimum and has active neighbors on both sides. Merge the blocks between consecutive cuts. Inactive blocks stay alone.

#lemma(lab: "lem:density")[An interval of $x >= 1$ letters meets at most $9(1 + x\/s_j)$ blocks of $P_j$, and the same holds for $I_j$.]
#proof[This is clear for $P_0$, and the run pass does not increase the number. Let $N$ blocks of $I_j$ meet the interval, $f$ of them inactive. Inactive blocks are longer than $s_j$, so $f <= 2 + x\/s_j$. The active ones form at most $f+1$ stretches. In a stretch of $t$ blocks cuts are not adjacent, so it yields at most $t\/2 + 1$ groups. The new number is at most
$ f + (N-f)/2 + f + 1 <= N/2 + 4 + (3x)/(2 s_j), $
and the claim follows by induction because $s_(j+1) = 3 s_j \/ 2$.]

== Locality

Put $r_0 = 0$, $r'_j = r_j + u_j$ and $r_(j+1) = r_j + 3 u_j$. Then $r_j <= 6 s_j$ and $r'_j <= 7 s_j$.

#lemma(lab: "lem:local")[Consider two occurrences of the same substring of $T$. At distance at least $r_j$ from both ends, the cuts of $P_j$ and of all earlier partitions are at the same places in both. For $I_j$ this holds at distance at least $r'_j$. Blocks inside these regions have equal labels.]
#proof[Labels are determined by the letters and the earlier cuts inside a block, so it suffices to treat cuts. Let $c$ be a cut of $P_j$ at distance at least $r'_j$ from the ends. Its left neighbor is active exactly if $P_j$ has a cut in $[c - u_j, c)$, and similarly on the right. If a neighbor is active, its extent and its label can be read in the region of agreement. The run pass removes $c$ exactly if both neighbors are active and equal. This gives the claim for $I_j$. In the group pass, whether a cut stays depends on the block to its left and the two blocks to its right, and on each of them only if it is active. A margin of $r'_j + 2 u_j = r_(j+1)$ suffices.]

#lemma(lab: "lem:windows")[There is a constant $C$ such that for all $j >= 0$ and $k >= 1$ the number of distinct sequences of $k$ consecutive labels in $P_j$, and in $I_j$, is at most $C min((k+1)gamma, 1 + n\/s_j)$.]
#proof[The second bound follows from #R("lem:density"). For the first, extend an occurrence of the sequence by $7 s_j$ letters on both sides. If this crosses an end of $T$, the first or last cut of the sequence is within $7 s_j$ of that end, and there are $O(1)$ such cuts by #R("lem:density"). Otherwise the extended substring has an occurrence that contains a position $p$ of a smallest attractor. By #R("lem:local") the same sequence appears there. If $p$ lies in the sequence itself, there are $k$ possibilities for its place. If $p$ lies in the added margin, the first or last cut is within $7 s_j$ of $p$, and there are $O(1)$ possibilities.]

Let $J$ be the first index with $s_J >= n$. With $k = 1$, splitting the sum at $s_j = n\/gamma$ gives
$ sum_(j <= J) |{"labels of" P_j}| = O(A), quad sum_(j <= J, thin b | j) |{"labels of" P_j}| = O(gamma + A/b) #h(1.2em) (b >= 1). $

== Long groups are rare

Put $U = 1 + ceil(log_2(n \/ ceil(delta)))$ and $w = 4U + 4$. Then $U = Theta(ell(delta))$ and $n <= 2^(U-1) ceil(delta)$. We build $O(ln U)$ levels beyond $J$, which changes the sums above by $O(ln U) = O(A)$ and is ignored from now on.

#lemma(lab: "lem:groups")[The orders in the group passes can be chosen such that
$ sum_("groups") t thin min(t, w)^2 = O(A), $
where the sum is over all steps and, at each step, over the distinct groups with $t >= 3$ blocks.]
#proof[Choose the order at each step uniformly at random. Consider a sequence of $k$ consecutive active labels of $I_j$ that has no strict local minimum in its interior. Neighboring labels differ, so the ranks first increase and then decrease. Hence the first $ceil(k\/2)$ ranks increase or the last $ceil(k\/2)$ ranks decrease. For fixed labels each of the two events has probability at most $1\/ceil(k\/2)!$. For $3 <= k < w$ give both events weight $k^3$, once for each distinct sequence. For $k = w$ give them weight $w^3$ for each occurrence. By #R("lem:windows") the expected weight of the events that happen, summed over all steps, is at most
$ sum_(3 <= k < w) (2 k^3)/(ceil(k\/2)!) dot O((k+1) A) + (2 w^3)/((w\/2)!) dot O(n) = O(A), $
where the last term is $O(delta)$ because $n <= 2^U ceil(delta)$ and $w\/2 = 2U + 2$.

A group of $t$ blocks has no strict local minimum in its interior. If $t < w$, it is a sequence counted with weight at least $t^3$. If $t >= w$, one occurrence of it contains $t - w + 1$ counted sequences of length $w$, and different groups use different ones. Their weight is $w^3 (t - w + 1) >= t w^2$. So some choice of orders satisfies the claim. Section 5 finds one deterministically.]

For $2 < B <= w$ the lemma gives
$ sum_("groups with" t > B) t B <= 1/B sum_("groups") t thin min(t,w)^2 = O(A/B). $

= The grammar

== One transition

Fix an integer $b >= 2$ and put $B = (3\/2)^b$, so $B >= 9\/4$. We assume $B <= w$. The _written levels_ are $P_0, P_b, P_(2b), dots$ up to the first one with scale at least $n$. Consider a transition from the written level of scale $s$ to the next one, of scale $R = B s$, and put $H = B R = B^2 s$. Blocks of the two levels are called _fine_ and _coarse_. By induction every fine label has a grammar symbol. Every coarse label is a fixed _row_ of fine labels. If the row has one entry, we reuse its symbol. All other rows are written once per distinct coarse label. At the last level there are at most $18$ blocks by #R("lem:density"), and the start rule concatenates them.

== Short rows

A row is _short_ if its expansion has length at most $H$. It then has at most $9(1 + B^2)$ entries.

*Procedure.* Start each transition with a dictionary that contains only the fine labels. Take the short rows one by one. Compute a shortest factorization of the row into dictionary words. If it has at most $300$ factors, write it as a rule. Otherwise add all contiguous parts of the row to the dictionary. Each new part of length at least two is an earlier part plus one label, so it costs two symbols.

#lemma(lab: "lem:short")[Over all transitions the short rows cost $O(gamma + A\/b + h B^8)$.]
#proof[Rows written with at most $300$ factors cost $O(1)$ per coarse label, in total $O(gamma + A\/b)$. A failure costs $O(B^4)$. We bound the number of failures.

Take an $(s,H)$-cover with $m_s$ strings, where $sum_s m_s = O(h)$. For each listed string look at its fixed occurrence and read the sequence of fine labels contained in it. By #R("lem:density") the sequence has $O(B^2)$ entries. Let $cal(H)_s$ be the set of all contiguous parts of these sequences. Then $|cal(H)_s| = O(m_s B^4)$.

We claim that every short row consists of at most two members of $cal(H)_s$ and at most $274$ single labels. Split the expansion of the row by the cover. From one piece remove fewer than $s$ letters at one end, so that the rest occurs in a listed string. Then remove $6s$ letters at both ends. By #R("lem:local") the fine blocks inside the remaining part also appear, with the same labels, at the listed occurrence, so they form a member of $cal(H)_s$ or there are none. The removed ends have at most $7s$ and $6s$ letters and meet at most $9 dot 8$ and $9 dot 7$ blocks. At most two further blocks cross the borders. This is $137$ blocks per piece.

If a row fails, one of its at most two members of $cal(H)_s$ was not in the dictionary, since otherwise the row would have at most $276$ factors. This member is a contiguous part of the row and is added now. So there are at most $|cal(H)_s|$ failures at scale $s$, and their total cost is $O(sum_s m_s B^4 dot B^4) = O(h B^8)$.]

== Long rows

Let the coarse label have length $L > H$ and more than one fine block. Trace its history back to the last merge of at least two blocks, at a step $j$ with $s <= s_j < R$. The merged blocks were active, so their length is at most $s_j$. Hence at least $L\/s_j > H\/R = B$ blocks were merged. They form either a group or a run.

*Groups.* Write the row of a group of $t > B$ blocks directly. Its length is at most $t s_j$, so by #R("lem:density") it has at most $9(1 + t s_j\/s) = O(t B)$ fine blocks. A group determines its coarse label. By #R("lem:groups") the total cost is $O(A\/B)$.

*Runs.* Let the run be $X^k$, where $X$ is a label of $P_j$ of length $p <= s_j$. For each pair $(j,X)$ let $e = e(j,X)$ be the largest exponent that is requested.

#lemma(lab: "lem:exponents")[We have $display(sum_((j,X) : e >= 2^14) log_2 e = O(h))$.]
#proof[For $e >= 18$, #R("lem:density") applied to the run gives $e <= 9(1 + e p\/s_j)$ and therefore $p <= s_j <= 18p$. Let $t$ be a power of two with $8 s_j <= t <= e p\/16$. Take a part of length $16t$ of the run $X^e$ and a cover for $(t, 16t)$. One of the two pieces keeps at least $7t$ letters, and these occur in a listed string. At the listed occurrence remove $r'_j <= 7 s_j$ letters at both ends and then incomplete blocks of $P_j$. An interval of length at least $7t - 16 s_j >= 5t$ remains. By #R("lem:local") it is a sequence of blocks with label $X$, and $I_j$ has no cut inside it.

Suppose that two pairs give intervals in the same listed occurrence that overlap in at least $t$ letters. If their steps are equal, the overlap contains a full block of both, so the pairs are equal. If the second step is later, its blocks have length at most $t\/8$, so it has a cut inside the overlap. As its partition is coarser than $I_j$, this is also a cut of $I_j$, a contradiction. So intervals of different pairs overlap in fewer than $t$ letters. A listed string has length at most $32t$ and therefore serves $O(1)$ pairs. The covers for all powers of two $t$ have total size $O(h)$. Each pair is served for at least $log_2 e - 13 >= (log_2 e)\/14$ values of $t$, because $128 s_j\/p <= 2304$.]

*Tables.* For each pair $(j,X)$ write one copy of $X$ as a row of $O(B)$ fine labels. Put $K = ceil(B)$. For all $i$ with $K^i <= e$ form the powers $X^(a K^i)$ for $1 <= a <= min(K, floor(e\/K^i))$, each from the previous one by appending $X^(K^i)$. If $e >= 2^14$, this costs $O(B log e)$, in total $O(h B)$ by #R("lem:exponents"). If $e < 2^14$, then $B < k <= e$ is bounded, and we charge a constant to each request. There are $O(gamma + A\/b)$ requests.

#lemma(lab: "lem:digits")[Writing each requested $X^k$ as a product of table entries, one for each nonzero digit of $k$ in base $K$, costs $O(gamma + A\/b)$ in total.]
#proof[Only $e >= 2^14$ needs an argument. The cost is $O(1 + log_B k)$. We have $k = L\/p$ and $R\/p <= B s_j\/p <= 18B$. So the cost is $O(1 + log_B (L\/R))$. Charge it to the written levels with scales $R, R B, R B^2, dots$ below $L$. There are $ceil(log_B (L\/R)) >= 1$ of them, as $L > B R$. On these levels the run is still one block, because a block longer than the current scale is inactive. Its label determines the step $j$, the base $X$ and the exponent $k$. So different requests are charged to different labels, and the number of labels on written levels is $O(gamma + A\/b)$.]

== Total size and choice of $b$

Adding up, the grammar has size
$ O(gamma + A/b + A/B + h B^8). $
As $gamma = O(h)$ and $B >= b$, this is $O(A\/b + h B^8)$. Put $x = A\/h$, so $1 <= x = O(U)$ by #R("lem:params"). If $x$ is bounded, take $b = 2$. Otherwise take $b$ with $B = Theta(x^(1\/10))$. Then $b = Theta(ln x)$ and $h B^8 = O(A\/x^(1\/5))$, so the size is $O(A\/ln x)$. We have $B <= w$ for this choice. This proves #R("prop:master"). The algorithm does not know $x$. It tries all $b$ from $2$ to
$ b^* = max(4, floor((ln U)/(10 ln(3\/2)))) $
on the same partitions and keeps the smallest grammar. #h(1fr) $square$

= Algorithms

== Choosing the orders

At each step of #R("lem:groups") build the order from the smallest label to the largest. The score is the conditional expectation of the weight. An event whose monotone half contains a label twice cannot happen, so we discard it. This is decided for each half separately. For any other increasing event with $r$ labels not yet chosen, the conditional probability is $1\/r!$ if the chosen labels are exactly its first ones in the right order, and $0$ otherwise. Decreasing events are read backwards. If the next label is the first missing one of an event with current value $q$, the value grows by $(r-1)q$. If it is another missing label, the value drops by $q$. These changes sum to zero over all candidates, so there is always a label that does not increase the score. We store the change for each label and a stack of labels with nonpositive change.

== Linear time

We use a word RAM with words of $Theta(log n)$ bits. The suffix array and the array of longest common prefixes of an integer string take linear time @KSB. They give all $d_k$ and hence $ceil(delta)$, because $d_k$ is $n-k+1$ minus the number of adjacent suffixes with common prefix at least $k$.

By #R("lem:density") all partitions together have $O(n)$ blocks. Runs are named by sorting pairs. Groups are named with the suffix array of the concatenation of their label strings. For each $I_j$, the suffix tree lists the distinct sequences of length $k <= w$ with their multiplicities. This is linear in the number of blocks plus the number of distinct sequences.

All remaining work concerns distinct labels, distinct sequences and rows. By #R("lem:windows") and #R("lem:density") their number and total length are at most $A$ times a polynomial in $U$. The numbers in the scores have $O(log n + w log w)$ bits. The $b^* = O(1 + ln U)$ values of $b$ share the partitions, and all dictionary operations on rows with $O(B^2)$ entries are polynomial in $B = O(U)$. Since $A = O(delta U^2)$ and $n > 2^(U-2) ceil(delta)$, we have $A U^c = O(n)$ for every constant $c$. So the total time is $O(n)$.

== Compressed input

Let $T$ be given by a grammar of size $m$. We compute the partitions by recompression @JezR. The current grammar generates the sequence of labels after each pass.

*Short groups.* Replace $U$ by $1 + ceil(log_2 n)$ in $b^*$. Let $w >= 8$ be the smallest even number with $w >= (3\/2)^(b^*)$ and $(w\/2)! >= 64 n^2 w^4$. Then $w = O(1 + log n)$. In #R("lem:groups") give the events with $k = w$ the weight $P = 4 n w^4$ per occurrence. At one step the expected weight is below $2 n w^4$ from the events with $k < w$ and at most $2 n P\/(w\/2)! <= 1\/8$ from the others, which is less than $P$ in total. So no event with $k = w$ happens for the chosen order, and every group has fewer than $w$ blocks. The additional $O(log n)$ in the sum is $O(A)$, so the size analysis does not change.

*Statistics.* Store for each variable its length, its number of occurrences in the derivation tree, and its first and last $w + 3$ symbols. Every sequence of length $k <= w$ is counted at the lowest node that contains it, at the first border between children that it crosses.

*Passes.* Before a run pass, remove from each nonstart variable the maximal run of an active label at either end and put it explicitly into the rules that use the variable. After that no run crosses the border of a variable, and explicit neighbors can be merged. Before a group pass, call a cut inside a variable _stable_ if it touches an inactive block, or if the block to its right is a strict local minimum whose two neighbors are active and also belong to the variable. A stable cut is a cut in every context. Keep the part between the first and the last stable cut, and move the two ends to the rules that use the variable. If there are fewer than two stable cuts, move everything. The ends have $O(w)$ blocks, since every active sequence of length $w$ has a strict local minimum in its interior. Stable cuts of a child are stable in its parent, so a parent never has to open the kept part of a child. The explicit parts are bounded by cuts, and the decision at their last cut needs one more symbol, which is stored.

Each pass adds $O(m w)$ explicit symbols, and there are $O(log n)$ passes. So all rules have size $m(1 + log n)^(O(1))$ at all times, which also bounds the running time. By $A <= g ell(g) <= m(1 + ln n)$, writing the final grammar is within the same bound. This completes the proof of #R("thm:main"). #h(1fr) $square$

= The joint lower bound

We prove the second part of #R("thm:joint"). The difficulty is to choose $gamma\/delta$ freely while the grammar has to pay for the same information again at every level of a hierarchy.

== A binary substitution

Let $r, H >= 1$ and $M = 4^(r+2)$. Consider the strings of length $M$ of the form
$ a^4 thin b b thin a^(q_1) b thin a^(q_2) b dots.c a^(q_r) b thin a^t, quad 4^i <= q_i < 2 dot 4^i. $
Here $t >= M\/2$, because the part before $a^t$ has length $6 + r + sum q_i <= M\/2$. There are $2^(r(r+1))$ such strings. A grammar of size $x$ over two letters can be described with $O(x ln(2 + x))$ bits. So one of the strings, $W_a$, satisfies
$ g(W_a) = Omega(r^2 / ln(2+r)). $
Let $W_b$ be the string obtained by changing the last bit of $q_1$ and adjusting $t$. Define the substitution $tau(a) = W_a$, $tau(b) = W_b$, and $T = tau^H (a)$. For $p = M^i$, the string $T$ is a sequence of _$p$-tiles_ $tau^i (a)$ and $tau^i (b)$, which are different. The sequence of their types is $tau^(H-i)(a)$. In this sequence $b b$ occurs only at offset $4$ of a block of $M$ types.

#lemma(lab: "lem:lowdelta")[We have $delta(T) = O(1)$, uniformly in $r$ and $H$.]
#proof[First consider a sequence of types and its substrings of length $k <= M + 1$. Such a substring meets at most two blocks of $M$ types. There are at most $4(k-1)$ that cross a border between blocks. Inside a block, at most $k + 1$ have at most one $b$. The others contain two consecutive letters $b$ of the block. Either this is the pair $b b$ near the beginning, or $q_i < k$, and then the substring starts at a position $O(4^i) = O(k)$. So there are $O(k)$ in total.

For $l < |T|$ choose $p = M^i$ with $p <= l < M p$. A substring of length $l$ is determined by its offset in a $p$-tile and a sequence of at most $ceil(l\/p) + 1 <= M + 1$ types. This gives $p dot O(1 + l\/p) = O(l)$ possibilities.]

#lemma(lab: "lem:lowgamma")[We have $r\/2 <= gamma(T) = O(r)$.]
#proof[_Lower bound._ The $r$ substrings $b a^(q_i) b$ are different, and a position lies in at most two occurrences of substrings $b a^q b$ with $q >= 1$.

_Upper bound._ Put $Q = 64(r+1)$. We send $6Q$ paths from the root of the tile hierarchy down to single letters. In each step a path goes from a tile to one of its $M$ children. In every sequence of types below the root exactly the triples $a a a$, $a a b$, $a b a$, $a b b$, $b a a$, $b b a$ occur, and every tile contains all of them in its interior. We maintain that $Q$ paths are at centers of each triple.

Consider the step from tiles of length $M p$ to tiles of length $p$. We select children so that every substring $x$ of $T$ with $2p <= |x| < 2 M p$ has an occurrence that contains a selected child completely. The final position of the path through this child then lies in that occurrence.

- If $x$ lies in one parent, select in each type of parent all children $b$, their neighbors, and the second child of every run of $a$. If $x$ touches a child $b$, it contains this child or its neighbor. Otherwise $x$ lies in a run of $a$ and can be shifted by whole tiles so that it starts in the first one. Then it contains the second.
- If $x$ meets two parents, it contains the last child of the left one or the first child of the right one. Select these for each of the four pairs of types.
- If $x$ meets three parents, select one child in the middle one for each of the six triples.

These are at most $2 dot 4(r+2) + 8 + 6 < Q$ children. For each of them we use a different path that is at a parent with the required neighbors. This is possible by the invariant, and at the root there is nothing to require. Every selected child has some triple. Send the unused paths to interior children of their tiles so that each triple again has exactly $Q$ paths. At the end, the positions reached meet all substrings of length at least $2$, and also both single letters.]

#lemma(lab: "lem:align")[Two occurrences of the same substring of length at least $3p$, where $p = M^i$, start at positions that are congruent modulo $p$.]
#proof[For $p = 1$ there is nothing to show. By induction the positions are congruent modulo $p\/M$. So the $p\/M$-tiles in the two occurrences correspond and have equal types. The first occurrence contains a full $p$-tile and in it the pair $b b$ of types. This pair occurs only at offset $4$ of a $p$-tile, so the second occurrence is aligned in the same way.]

#lemma(lab: "lem:lowg")[We have $g(T) = Omega(H g(W_a)) = Omega(H r^2 \/ ln(2+r))$.]
#proof[Take the optimal graph of $T$ and $p = M^i$ with $0 <= i < H$. For each vertex $v$ with $3p <= |v| <= M p$ consider the sequence of types of the $p$-tiles inside $v$. By #R("lem:align") it does not depend on the occurrence. Write one rule for it. It uses the sequences of the children, at most two types for a child shorter than $3p$, and at most one type for a tile that crosses the border. This costs $O(1)$ per vertex.

The first $M p$ letters of $T$ have the sequence of types $W_a$. Follow the path in the derivation tree to the end of this prefix. The prefix is the concatenation of the left siblings that are skipped, and one last vertex. These are different child references of the graph, except when the prefix is all of $T$. A piece of length at least $p$ contributes $O(1)$ symbols for the tiles inside it and at most two tiles that it meets partly. The other tiles are covered by pieces shorter than $p$. Their number is at most the sum of the lengths of these pieces divided by $p$. Hence, with $|e|$ the length of the vertex to which a reference $e$ points,
$ g(W_a) = O(1 + |{v : 3p <= |v| <= M p}| + sum_(e : |e| <= M p) min(1, (|e|)/p)). $
Sum over $i$. Each vertex is counted once. Each reference contributes $O(1)$ in total, by a geometric sum. So $H g(W_a) = O(H + g(T))$. As $g(W_a)$ is at least a large constant for large $r$, this gives the claim for large $r$. For bounded $r$ it follows from $g(T) >= log_2 |T| >= H$, up to a constant.]

== All pairs of parameters

Let $r, d >= 1$ and $n >= d M$. Put $H = floor(log_M (n\/d)) >= 1$. Concatenate $d$ copies of $T$ over disjoint alphabets, and fill up to length $n$ with one new letter. Call the result $Z$.

Its substring complexity is $Theta(d)$: there are at least $2d$ letters, each copy contributes $O(k)$ substrings of length $k$, each border at most $k-1$, and the new letter at most one. Its attractor size is $Theta(d r)$: take the attractors of the copies and the first letter after each border. Conversely each copy needs $r\/2$ positions of its own. For the grammar, restrict the optimal graph of $Z$ to the letters of one copy, delete empty vertices and contract vertices with one child. A vertex that keeps two children has its border strictly inside this copy, so it survives for only one copy. Hence the sizes add up (compare @KNP, Lemma V.2), and
$ g(Z) = Omega(d H dot r^2/ln(2+r)). $
Since $M^H <= n\/d < M^(H+1)$, we have $ell(d) = Theta(H r)$, and $ell(gamma) = Theta(ell(delta)) = Theta(ell(d))$ by Section 2.3. So $g(Z) = Omega(d r ell(d) \/ ln(2+r)) = Omega(gamma ell(gamma) \/ ln(2 + gamma\/delta))$. #h(1fr) $square$

= Limits, checks and open questions

*The analysis of the algorithm is tight.* Let $r$ be large and $2^r <= q < 2^(r+1)$, and consider
$ T = b a^(q+1) thin b a^(q+2) dots.c b a^(q+r). $
Then $ln n = Theta(r)$ and $g = Theta(r)$: build $a^q$ by doubling, and append one letter for each next power. The algorithm writes every $a^(q+i)$ separately, in a base $K <= r$. For random $q$ the number of nonzero digits is $Omega(r\/ln r)$ for all $i <= r$ and all $K <= r$ at once, with probability tending to one. So for a suitable $q$ the output has size $Omega(r^2\/ln r) = Omega(g ell(g)\/ln ell(g))$ for every $b$. The loss comes from writing the exponents independently of each other, which is the situation of addition chains.

*Finite checks.* The accompanying programs contain two implementations written independently of each other. In one of them, $44,145$ compressed strings were decoded correctly, with $b$ from $2$ to $6$ and also with much smaller limits than $300$ so that failures occur. #R("lem:local") was tested at more than three million cuts, #R("lem:gcover") on six million substrings, and the attractors of #R("lem:lowgamma") on $13$ strings of length up to $262,144$. Such tests can refute the statements but do not prove them. For realistic lengths only $b <= 4$ is available, so the improvement is asymptotic and the algorithm is not a practical compressor.

*Open questions.*
+ Is there a polynomial-time algorithm with a constant ratio, or is this NP-hard?
+ Can the exponents in #R("lem:digits") share their digits? A ratio of $o(log n \/ log log n)$ would also improve on Yao's method for sets of powers.

#bibliography("refs.yml", title: "References", style: "association-for-computing-machinery")
