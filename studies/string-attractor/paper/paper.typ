#let ko = sys.inputs.at("lang", default:"en") == "ko"
#let tr(e,k) = if ko { k } else { e }
#let title-e = "Tight doubly logarithmic bounds for weighted string attractors"
#let title-k = "가중 문자열 어트랙터의 이중 로그 근사 상한과 하한"
#let running = tr(title-e,title-k)
#let status = tr[AI-assisted research draft, not peer reviewed.][AI를 활용한 연구 초안이며 외부 심사를 받지 않았다.]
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
#let hd(n,e,k) = section(n,tr(e,k))
#let sub(e,k) = subsection(tr(e,k))
#set document(author:"HyeongJun Yeo",title:tr(title-e,title-k))

#let ds = math.op("dist")
#let val = math.op("val")
#let wt = math.op("wt")



#titleblock(tr(title-e,title-k),[#tr[Deterministic approximation and hardness with three prices][결정적 근사 알고리즘과 세 가지 비용에서의 근사 난이도]],tr[22 December 2026][2026년 12월 22일])
#abstract(tr[
A string attractor marks positions of a word so that every distinct nonempty substring has an occurrence containing a mark. We study the version in which each position carries a nonnegative price. For words of length $n$ we give a deterministic algorithm whose cost is within $O(1+log log(n+2))$ of the fractional optimum. Conversely, for every fixed $0<alpha<1/2$⁠, an $alpha log_2 log_2 n$ approximation is NP-hard, even for binary words with three prices of polylogarithmic size. The same prices give an integrality gap of matching order. Whether the unit-price problem admits a constant-factor approximation remains open here.
][
문자열 어트랙터는 서로 다른 모든 부분문자열이 적어도 한 번은 표시를 포함해 나타나도록 고른 위치의 집합이다. 이 논문은 위치마다 0 이상의 비용이 있는 문제를 다룬다. 길이가 $n$⁠인 문자열에서 분수 최솟값의 $O(1+log log(n+2))$⁠배 이내인 해를 구하는 결정적 알고리즘을 제시한다. 반대로 고정된 $0<alpha<1/2$⁠마다 $alpha log_2 log_2 n$⁠배 근사는 NP-난해하다. 이진 문자열에서 비용을 로그의 거듭제곱 크기인 세 값으로 제한해도 성립한다. 같은 비용에서 정수성 간극도 같은 차수에 이른다. 모든 비용이 1인 문제의 상수배 근사 가능성은 여전히 남아 있다.
])
#section(none,tr[Main results][주요 결과])
#tr[
A string attractor marks positions of a word so that every distinct nonempty substring has at least one occurrence containing a mark. We allow a nonnegative price at each position. The usual problem minimizes the number of marks by setting all prices to one. Let $n$ be the length of the input and put $L=ceil(log_2(n+2))$⁠.
][
문자열의 몇 곳에 표시를 한다. 서로 다른 모든 비어 있지 않은 부분문자열이 적어도 한 번은 표시를 포함해 나타나면 표시한 위치의 집합을 *문자열 어트랙터*⁠라 한다. 위치마다 0 이상의 비용을 줄 수 있다. 모든 비용을 1로 두면 표시 수를 최소화하는 원래 문제가 된다. 입력 길이를 $n$⁠, $L=ceil(log_2(n+2))$⁠로 둔다.
]

#boxnote[
#step(tr[Theorem 1 (Approximation).][정리 1 (근사 상한).])#tr[
A deterministic algorithm returns an attractor of cost $O(1+ln L)$ times the minimum fractional cost. It also works for any prescribed family of substrings. For the full problem, with polynomially bounded integer prices and alphabet, time and space are $n L^(O(1))$⁠.
][
결정적 알고리즘으로 분수 최솟값의 $O(1+ln L)$⁠배 이내인 어트랙터를 구할 수 있다. 미리 지정한 부분문자열만 필요해도 성립한다. 전체 문제에서 위치 비용과 문자가 다항식 크기의 정수이면 시간과 공간은 $n L^(O(1))$⁠이다.
]]
#tr[
Geometric structure enters twice. A sparse choice of reference positions turns a substring into at most four queries on trees. A counting argument then controls the cost of repairing all remaining queries. We do not solve a linear program.
][
부분문자열마다 기준 위치를 골라 트리에서 처리할 수 있는 질의 네 개 이하로 바꾼다. 이후 남은 질의를 처리하는 데 드는 비용을 조합적으로 제한한다. 선형계획을 직접 풀 필요가 없다.
]

#boxnote[
#step(tr[Theorem 2 (Weighted hardness).][정리 2 (위치 비용이 다른 경우의 하한).])#tr[
For every fixed $0<alpha<1/2$⁠, an $alpha log_2 log_2 n$ approximation for the full weighted problem is NP-hard even on binary words with prices in $\{1,L^2,L^3\}$⁠.
][
고정된 $0<alpha<1/2$⁠마다 모든 길이를 다루는 가중 문제의 $alpha log_2 log_2 n$⁠배 근사는 NP-난해하다. 이진 문자열에서 비용을 $\{1,L^2,L^3\}$⁠로 제한해도 성립한다.
]]
#tr[
The same length-dependent prices give a matching integrality gap. A separate binary example uses unit prices with a length limit. Constant-factor approximation for the full unit-price problem remains open here.
][
길이에 따라 정한 같은 세 비용으로 정수성 간극도 같은 차수에 이른다. 비용이 모두 1인 예에는 길이 제한이 있다. 모든 길이를 다루는 단위 비용 문제의 상수배 근사 가능성은 남아 있다.
]
#localnote[#tr[Proposed proofs. No external verification or priority claim.][외부 검토 전인 증명 후보다. 최초성을 주장하지 않는다.]]

#hd[1][Problem and comparison][문제와 선행 연구]
#tr[
Index the letters of $T$ from $0$ to $n-1$⁠, with $n>=1$⁠. A factor is a contiguous substring. For each requested factor $x$⁠, let $A(x)$ be the union of the positions of *all* its occurrences. A position is counted there only once. Write $c_p$ for its price. Forbidden positions may be omitted. The fractional optimum is
][
길이 $n>=1$⁠인 문자열 $T$⁠의 위치를 $0$⁠부터 $n-1$⁠까지 센다. 부분문자열은 연속한 구간을 뜻한다. 요청한 부분문자열 $x$⁠가 나타나는 모든 구간의 합집합을 $A(x)$⁠라 한다. 한 위치는 여기에 한 번만 들어간다. 위치 $p$⁠의 비용은 $c_p$⁠이고 금지된 위치는 제외한다. 분수 최솟값은
]
$ C=min sum_p c_p z_p, quad 0<=z_p<=1, quad sum_(p in A(x)) z_p>=1 quad (forall x). $
#tr[
The integral problem requires each variable to be zero or one. The integrality gap is the ratio of integral to fractional optimum when $C>0$⁠. If any requested set is empty after restrictions, report infeasibility. With no requests the empty set suffices.
][
로 정의한다. 정수 문제에서는 변수마다 0과 1만 허용한다. $C>0$⁠일 때 정수 최솟값을 $C$⁠로 나눈 값이 정수성 간극이다. 금지 위치를 빼고 빈 집합이 생기면 불가능하다고 판정한다. 요청이 없으면 공집합을 쓴다.
]
#sub[The unweighted problem][위치 비용이 모두 1인 경우]
#tr[
Kempa and Prezza #ref(1) introduced string attractors in dictionary compression. For requests of length at most $k$⁠, the set-cover bound is $O(1+log k)$⁠, also in Kempa et al. #ref(2), Theorem 33 in the linked preprint. At $k=n$ this is logarithmic. Theorem 1 is doubly logarithmic in $n$ even when $k=n$⁠. The earlier guarantee can be preferable for small $k$⁠.
][
Kempa와 Prezza #ref(1)⁠는 사전 압축을 연구하며 문자열 어트랙터를 도입했다. 길이 $k$ 이하를 대상으로 할 때 집합 덮개를 이용한 근사비는 $O(1+log k)$⁠이다. Kempa 외 #ref(2)⁠의 연결된 판본 정리 33에도 나온다. $k=n$⁠이면 로그 차수다. 정리 1은 이때도 이중 로그 차수다. $k$⁠가 작으면 기존 보장이 더 나을 수 있다.
]

#tr[
Indeed one position can cover at most $k(k+1)/2$ words. Weighted greedy set cover gives the corresponding harmonic bound against $C$⁠. To see this, charge the price of a choice evenly to newly covered words. Within the set of any one position, when $a$ words remain the next charge per word is at most $c_p/a$⁠. Sum the charges and use the fractional inequalities.
][
한 위치가 덮는 단어는 최대 $k(k+1)/2$⁠개다. 가중 탐욕법은 $C$⁠를 기준으로도 이 수에 해당하는 조화수 이내의 근사비를 준다. 매번 선택한 비용을 새로 덮은 단어에 균등하게 나눈다. 한 위치로 덮을 수 있는 단어 중 $a$⁠개가 남았을 때 다음 단어 하나가 내는 비용은 $c_p/a$ 이하다. 이를 합산해 분수 조건을 쓰면 된다.
]

#tr[
The projected-set counting in Section 4 is related to shallow cell complexity for weighted set cover #ref(3). We give an elementary proof for the actual events created by the algorithm. Only the total price of the events will be bounded.
][
4절에서 일부 열만 남겨 집합 수를 세는 방법은 가중 집합 덮개에서 쓰는 얕은 셀 복잡도 #ref(3)⁠와 관련이 있다. 여기서는 알고리즘이 실제로 만든 항목으로 직접 증명한다. 항목에 매긴 비용의 총합만 제한하면 된다.
]

#hd[2][The two selections][두 차례의 선택]
#sub[First selection with repetitions][첫 선택에서 허용하는 중복]
#tr[
Merge requests for identical words first. Take all allowed positions of price zero and drop the requests they cover. Stop if none remain. There are $M<=n^2$ remaining requests and $C>0$⁠. A *ticket* is a separately indexed copy of a positive-price position. Put $q=L$⁠, $r=4q$⁠. Initially every request has weight one. Repeatedly take a ticket maximizing the weight of active requests it covers divided by its price, up to a constant factor $D>=1$⁠. Halve those weights. Retire a request on its $r$-th hit. Repeated copies count here.
][
같은 단어에 대한 요청을 먼저 하나로 합친다. 허용한 위치 중 비용이 0인 곳을 모두 고르고 해당 요청을 지운다. 남은 요청이 없으면 끝낸다. 남은 요청 수는 $M<=n^2$⁠이고 $C>0$⁠이다. 양의 비용을 가진 위치를 여러 번 선택할 수 있다. 따로 번호를 붙인 각 선택을 *사본*⁠이라 한다. $q=L$⁠, $r=4q$⁠로 놓는다. 모든 요청의 처음 가중치는 1이다. 덮는 요청의 가중치 합을 비용으로 나눈 값이 최댓값의 $1/D$ 이상인 위치를 고른다. $D>=1$⁠은 상수다. 덮은 요청의 가중치를 절반으로 줄이고 $r$⁠번째로 덮으면 지운다. 여기서는 같은 위치도 중복해 센다.
]

#tr[
Let $W$ be the remaining total weight. Fractional coverage shows that the maximum ratio is at least $W/C$⁠. Buying a ticket of price $c$ therefore decreases $W$ by at least $c W/(2D C)$⁠, and $c<=2D C$⁠. Just before the last choice $W>=2^(-r)$⁠. Multiplying the shrinkage factors, the total ticket price satisfies
][
남은 가중치 합을 $W$⁠라 하자. 분수 조건에서 위 비의 최댓값은 $W/C$ 이상이다. 비용 $c$⁠인 위치를 고를 때 $W$⁠는 $c W/(2D C)$ 이상 줄고 $c<=2D C$⁠이다. 마지막 선택 직전에는 $W>=2^(-r)$⁠이다. 감소 비율을 곱하면 전체 사본 비용은 다음을 만족한다.
]
$ S<=2D C(ln M+r ln 2+1)=O(L C). $

#sub[One certificate per request][요청별 증명 집합]
#tr[
Each request now contains at least $4q$ tickets. We will extract one set of exactly $q$ distinct ticket IDs inside each request. Call it a certificate. Hitting any ticket of that certificate suffices for the request. Keep one copy of identical certificates. The important quantity is
][
각 요청에는 이제 사본이 적어도 $4q$⁠개 들어 있다. 요청 안에 있는 서로 다른 사본 번호를 정확히 $q$⁠개 골라 *증명 집합*⁠으로 쓴다. 이 중 하나만 선택해도 요청을 덮는다. 같은 집합은 한 번만 남긴다. 아래 합이 중요하다.
]
$ P_0=sum_Q min_(i in Q) c(i), $
#tr[
where $c(i)$ is the price inherited by ticket $i$ from its position. Sections 4 to 8 give $P_0=O(q^2 L^3 S)$⁠. This estimate is what makes a second selection much cheaper than keeping all tickets.
][
여기서 $c(i)$⁠는 사본 $i$⁠의 원래 위치 비용이다. 4절부터 8절까지 $P_0=O(q^2 L^3 S)$⁠를 증명한다. 이 상한을 써서 사본 전체를 유지하는 데 드는 비용을 줄인다.
]

#hd[3][Paying for the remaining requests][남은 요청을 처리하는 비용]
#tr[
For the certificates not hit yet let $P$ be the sum of their cheapest prices. Begin at $P_0$⁠. While $P>S/q$⁠, choose the ticket maximizing the decrease of $P$ divided by its own price. This decrease is the sum of the minimum prices over the unhit certificates containing the ticket. Each of those minima contributes to exactly $q$ ticket scores.
][
아직 덮지 않은 증명 집합마다 가장 싼 사본 비용을 취해 더한 값을 $P$⁠라 한다. 처음 값은 $P_0$⁠이다. $P>S/q$⁠인 동안 사본 비용당 $P$⁠의 감소량이 가장 큰 사본을 고른다. 감소량은 그 사본을 포함한 미해결 집합들의 최소 비용 합이다. 최소 비용 하나가 사본 $q$⁠개의 점수에 들어간다.
]
#boxnote[
#tr[
The best ratio is at least $frac(q P,S)$ by averaging. A choice of price $c$ costs at most $S/q$ and decreases $P$ by a fraction at least $q c/S$⁠. Once $P<=S/q$⁠, buy a cheapest ticket of each remaining certificate.
][
평균을 취하면 가장 큰 비는 $frac(q P,S)$ 이상이다. 따라서 선택한 비용 $c$⁠는 $S/q$ 이하이고 $P$⁠가 줄어든 비율은 $q c/S$ 이상이다. $P<=S/q$⁠에 이르면 남은 증명 집합에서 가장 싼 사본을 하나씩 고른다.
]]
#tr[
When the loop runs, just before its last step the sum is still above $S/q$⁠. Use $1-y<=exp(-y)$ on all earlier steps. Including the last step and the final purchases, the total cost is at most
][
반복이 한 번이라도 실행되면 마지막 선택 직전에는 합이 아직 $S/q$⁠보다 크다. 그 이전에 $1-y<=exp(-y)$⁠를 쓴다. 마지막 선택과 이후 개별 구매까지 합쳐도 전체 비용은
]
$ frac(S,q)(2+ln(1+frac(q P_0,S)))=O((1+ln L) C). $
#tr[
This also bounds the cost if the loop never runs. Return the positions of the purchased tickets together with the free positions. Different tickets on one position need only be paid for once. A variant choosing a position and taking all its tickets at once satisfies the same inequality, since its gain is at least that of each individual ticket there.
][
이하다. 반복이 한 번도 실행되지 않아도 같다. 구매한 사본의 위치와 처음부터 고른 무료 위치를 합친다. 한 위치의 비용은 한 번만 내면 된다. 한 위치에 해당하는 사본을 한꺼번에 선택해도 감소량이 개별 사본 이상이므로 같은 상한을 얻는다.
]
#sub[Why count distinct small sets?][작은 집합을 따로 세는 이유]
#tr[
The number of original requests can far exceed the fractional optimum. A bound by the number of requests would put $n$ back inside the logarithm. The sum $P_0$ counts each distinct certificate just once. We bound it by projecting onto tickets of price above a threshold, then adding over thresholds. The argument still works if one expensive ticket participates in many more requests than a cheap ticket.
][
원래 요청 수는 분수 최솟값보다 훨씬 클 수 있다. 요청 수로 계산하면 로그 안에 다시 $n$⁠이 들어간다. $P_0$⁠는 중복을 제거한 증명 집합마다 한 번만 계산한다. 일정 비용 이상의 사본만 남긴 뒤 이를 비용에 따라 합쳐 상한을 얻는다. 비싼 사본 하나가 싼 사본보다 훨씬 많은 요청에 쓰여도 이 방법이 통한다.
]

#hd[4][A counting lemma on trees][트리에서 집합의 수를 세는 방법]
#tr[
Take a collection of rooted trees of polynomial size. Each event is assigned to one ticket and one tree. It is present along a path from some node down to a descendant, inclusive. The events of each tree have a fixed total order. At a node read all present events in that order, labeling each with its ticket ID. One ticket can label many events.
][
크기가 다항식으로 제한되는 뿌리 트리들을 생각하자. 각 항목에는 사본 번호와 트리 하나를 배정한다. 항목은 한 정점에서 자손까지 내려가는 경로에서만 보인다. 두 끝점도 포함한다. 트리마다 항목의 순서를 고정한다. 한 정점에서 보이는 항목의 사본 번호를 그 순서로 읽는다. 같은 번호가 여러 번 나올 수 있다.
]
#boxnote[
#step(tr[Lemma 3 (Price of distinct certificates).][보조정리 3 (서로 다른 증명 집합의 비용).])#tr[
At some node take a consecutive sublist with exactly $q$ distinct ticket IDs. Its certificate is the *entire* set of IDs present. If every certificate arises this way and the total event price with multiplicity is $B$⁠, then $P_0=O((q+1)^2 L B)$⁠.
][
한 정점의 연속 부분 목록에 서로 다른 사본 번호가 정확히 $q$⁠개 있으면 그 번호 *전체*⁠를 증명 집합으로 삼는다. 모든 증명 집합을 이렇게 얻고 중복을 포함한 항목 비용의 합이 $B$⁠이면 $P_0=O((q+1)^2 L B)$⁠이다.
]]
#sub[Restricting to a subset of tickets][일부 사본만 남기기]
#tr[
Retain any subset $U$ of tickets and only their events. Every certificate contained in $U$ still appears in a consecutive sublist. Choose at each node a child of largest subtree size, if any. The chosen edges form disjoint paths. Any root-to-leaf walk crosses $O(L)$ such paths, since an unchosen edge at least halves the remaining subtree size. Each retained event is therefore present on $O(L)$ path intervals.
][
임의의 사본 부분집합 $U$⁠와 그 항목만 남겨도 $U$⁠에 포함된 증명 집합은 계속 연속한 부분 목록에 나타난다. 자식이 있는 정점마다 부분 트리가 가장 큰 자식 하나를 고른다. 고른 간선들은 서로 겹치지 않는 경로들을 이룬다. 고르지 않은 간선을 지날 때마다 남은 부분 트리 크기가 반 이하로 줄어든다. 따라서 각 항목은 이 경로들의 구간 $O(L)$⁠개에 나타난다.
]

#tr[
Sweep each path from top to bottom. Insert and delete individual events as their intervals start and end. A newly possible sublist must touch the update slot or cross the gap left by deletion. Its left part is a suffix of the list to the left. Suffixes with at most $q$ different IDs give at most $q+1$ distinct ID sets by nesting. The right part gives the same bound. At most $(q+1)^2$ new sets arise per update, including in intermediate lists.
][
각 경로를 위에서 아래로 훑고 구간의 시작과 끝에서 항목을 하나씩 넣거나 뺀다. 새로 생긴 부분 목록은 삽입한 위치를 포함하거나 삭제한 자리를 가로질러야 한다. 왼쪽 부분은 앞쪽 목록의 접미사이다. 서로 다른 번호가 $q$⁠개 이하인 접미사의 번호 집합들은 서로 포함되므로 최대 $q+1$⁠종이다. 오른쪽도 같다. 중간 상태까지 세어도 한 번 바꿀 때 새 집합은 최대 $(q+1)^2$⁠개다.
]

#tr[
Thus the number contained in $U$ is $O((q+1)^2 L)$ times the number of its events. Take $U={i:c(i)>=z}$ and integrate for $z>0$⁠. A certificate contributes its minimum price and each event contributes its own price. This proves the lemma.
][
따라서 $U$⁠에 포함되는 개수는 그 항목 수의 $O((q+1)^2 L)$⁠배 이하다. $U={i:c(i)>=z}$⁠로 두고 $z>0$⁠에서 적분하면 집합 하나는 그 최소 비용을, 항목 하나는 자기 비용을 기여한다. 보조정리를 얻는다.
]

#hd[5][From a split to a tree query][기준 위치와 트리 질의]
#tr[
For each scale $h$⁠, a power of two, handle the requests of lengths $h<=m<2h$⁠. We assign each position $p$ a list of reference positions $j$ called anchors. The list depends on $h$ and a type specified below. A query for $x$ uses one or two possible offsets $t$ in $x$⁠. We require that whenever $p in A(x)$⁠, some occurrence of $x$ through $p$ starts at $a$ with $j=a+t$ an assigned anchor for $p$⁠.
][
$2$⁠의 거듭제곱 $h$⁠마다 길이가 $h<=m<2h$⁠인 요청을 처리한다. 각 위치 $p$⁠에 기준 위치 $j$⁠의 목록을 배정한다. 목록은 $h$⁠와 아래에서 정할 유형에 따라 달라진다. 요청 $x$⁠에는 내부 위치 $t$⁠를 한두 개 정한다. $p in A(x)$⁠이면 $p$⁠를 포함하는 어떤 출현 구간의 시작점 $a$⁠와 지정한 $t$⁠에 대해 $j=a+t$⁠가 $p$⁠의 목록에 들도록 한다.
]
#sub[Two orientations][두 방향]
#tr[
When $p<=j$⁠, use the prefix tree of the reversed prefixes of $T$⁠. Each prefix ends at some character, included in the prefix. Use explicit nodes at every letter depth for the proof. The event of a ticket at $p$ for anchor $j$ starts at depth $j-p+1$ on the path spelling the reversed prefix ending at $j$⁠. It ends at the terminal of that path. Order events by the suffix starting at $j$⁠, breaking ties once and for all.
][
$p<=j$⁠이면 $T$⁠의 접두사를 각각 뒤집어 넣은 접두사 트리를 쓴다. 접두사의 마지막 글자도 포함한다. 증명에서는 글자 깊이마다 정점을 둔다. $p$⁠에 둔 사본이 기준 위치 $j$⁠에 대해 만드는 항목은 $j$⁠에서 끝나는 접두사를 거꾸로 읽는 경로의 깊이 $j-p+1$⁠에서 시작해 그 경로의 끝에서 끝난다. 항목은 $j$⁠에서 시작하는 접미사의 사전순으로 정렬하고 같은 경우에도 순서를 고정한다.
]
#tr[
Inspect the node spelling $x[t],x[t-1],...,x[0]$⁠. Keep the interval of the order whose suffixes start with $x[t],...,x[m-1]$⁠. These events agree with $x$ on both sides of $j$⁠, and the depth threshold says $j-p<=t$⁠. Thus $p$ is inside the matched word. Conversely every matching assignment in this orientation appears there.
][
$x[t],x[t-1],...,x[0]$⁠을 읽은 정점에서 접미사가 $x[t],...,x[m-1]$⁠로 시작하는 사전순 구간을 취한다. 두 쪽 모두 $x$⁠와 일치하고 깊이 조건에서 $j-p<=t$⁠이므로 $p$⁠는 일치 구간 안에 있다. 이 방향의 모든 유효한 배정도 여기 나타난다.
]

#tr[
When $p>j$⁠, reflect the text and word. Use depth $p-j+1$ and offset $m-1-t$⁠. One offset now needs at most two queries, each a consecutive sublist at one node. We keep distinct trees for distinct scales, types and orientations.
][
$p>j$⁠이면 원문과 단어를 뒤집어 깊이 $p-j+1$⁠과 내부 위치 $m-1-t$⁠를 쓴다. 내부 위치 하나에 정점 하나의 연속 부분 목록을 읽는 질의가 최대 두 개 필요하다. 크기와 유형 및 방향이 다르면 별도 트리를 쓴다.
]
#boxnote[#tr[
Each of the at least $4q$ tickets covering the request appears in at least one of at most four queries. Some query therefore sees at least $q$ distinct tickets. Stop at the first occurrence of the $q$-th new ID. The whole prefix has exactly those $q$ IDs, as required by Lemma 3.
][
요청을 덮는 사본이 $4q$⁠개 이상이고 각각은 최대 네 질의 중 적어도 하나에 나타난다. 따라서 한 질의는 서로 다른 사본을 $q$⁠개 이상 본다. 새 번호가 $q$⁠번째로 나오는 즉시 멈춘다. 이 접두 목록의 번호 전체가 정확히 $q$⁠개여서 보조정리 3을 적용할 수 있다.
]]

#hd[6][Sparse anchors away from short periods][짧은 주기가 없는 경우]
#tr[
Let $xi_p>=0$ be auxiliary weights, $X=sum_p xi_p$⁠. We bound the sum of $xi_p$ over assigned pairs $(p,j)$⁠. Only pairs with $abs(p-j)<=2h$ are needed. For $h<16$ assign them all and use $t=0$⁠. This costs $O(X)$ per scale. For $h>=16$ put
][
보조 가중치 $xi_p>=0$⁠을 주고 $X=sum_p xi_p$⁠라 하자. 배정한 쌍 $(p,j)$⁠에 대해 $xi_p$⁠를 더한 값을 제한한다. $abs(p-j)<=2h$⁠인 쌍만 쓰면 된다. $h<16$⁠일 때는 이들을 모두 배정하고 $t=0$⁠을 쓴다. 한 크기에서 $O(X)$⁠가 든다. $h>=16$⁠일 때는
]
$ w=h/4, quad u=h/16. $
#tr[
Call a length-$w$ window periodic for this test if it has a period at most $u$⁠. That is, a shift by some $1<=v<=u$ gives equality throughout the overlap. For now consider a request $x$ with no periodic window.
][
로 둔다. 이 검사에서는 길이 $w$⁠인 창에 $u$ 이하의 주기가 있을 때 주기 창이라 한다. 어떤 $1<=v<=u$⁠만큼 평행이동한 뒤 겹친 곳 전체가 일치한다는 뜻이다. 먼저 주기 창을 하나도 포함하지 않는 $x$⁠를 처리한다.
]
#sub[Choosing words, then all of their starts][단어를 골라 모든 시작점에 표시]
#tr[
Partition all valid window starts of the text into consecutive disjoint tiles of $u$ starts, discarding the incomplete last tile. Keep tiles with no periodic window. Each contains $u$ distinct words. Two equal windows with starts at distance at most $u$ would be periodic. A tile is covered by any of its words. For the set $J(v)$ of all starts of $v$⁠, give that word the price
][
원문의 길이 $w$⁠인 창의 시작점들을 $u$⁠개씩 순서대로 나누고 마지막 불완전한 묶음은 버린다. 주기 창이 전혀 없는 묶음만 남긴다. 시작점 간격이 $u$ 이하인 같은 두 창은 주기 창이 되므로 한 묶음의 단어 $u$⁠개는 모두 다르다. 하나라도 고르면 해당 묶음을 덮는다. 단어 $v$⁠의 모든 시작점을 $J(v)$⁠에 모아 다음 비용을 준다.
]
$ sum_(j in J(v)) sum_(p: abs(p-j)<=2h) xi_p. $
#tr[
The sum is at most $(4h+1)X$⁠. Buying fraction $1/u$ of each word covers every retained tile at total cost at most $(4h+1)X/u<=65X$⁠. With at most $n$ tiles, Section 1 gives greedy cost $O(L X)$⁠. Assign every start of a chosen word to all positions within distance $2h$⁠.
][
합은 $(4h+1)X$ 이하다. 단어마다 $1/u$⁠씩 고르면 남긴 묶음을 모두 덮고 비용은 $(4h+1)X/u<=65X$⁠이다. 묶음이 최대 $n$⁠개라 1절의 탐욕법 비용은 $O(L X)$⁠이다. 고른 단어의 모든 시작점을 거리 $2h$ 이내의 각 위치에 배정한다.
]

#tr[
The $m-w+1>=12u+1$ starts in an occurrence contain a full tile. Indeed $2u-1$ consecutive valid starts already suffice, even with the last partial tile discarded. The first selected word in $x$ gives an offset determined by $x$ and the selected word types alone.
][
매 출현에는 창 시작점이 $m-w+1>=12u+1$⁠개 있다. 마지막 불완전한 묶음을 버려도 연속한 시작점 $2u-1$⁠개에 온전한 묶음이 하나 들어간다. $x$ 안에서 처음 만나는 선택된 단어의 상대 위치는 $x$⁠와 고른 단어의 종류만으로 정해진다.
]

#hd[7][Runs and changes of status][주기 구간과 유형이 바뀌는 곳]
#sub[Maximal periodic intervals][최대 주기 구간]
#tr[
Two doubly infinite sequences of periods $v,v'$ agreeing on $v+v'$ consecutive letters agree everywhere. Indeed the first sequence agrees with its shift by $v'$ on a full period $v$ and hence everywhere. Now agreement through a period $v'$ suffices. Use the least positive period of a periodic sequence. A phase means an offset modulo this period.
][
두 방향으로 무한히 이어지는 주기 $v,v'$⁠의 두 문자열이 연속한 $v+v'$⁠자에서 같으면 전체가 같다. 첫 문자열은 $v'$⁠만큼 이동한 자기 사본과 한 주기 $v$ 전체에서 일치하므로 어디서나 일치한다. 이제 한 주기 $v'$⁠에서의 일치만으로 충분하다. 주기는 가능한 최소 양의 값으로 잡는다. 그 주기로 나눈 위치의 나머지를 위상이라 한다.
]

#tr[
Extend each periodic window maximally along its periodic continuation. Two different maximal intervals overlap in fewer than $2u$ letters by the preceding argument. Consecutive periodic windows have overlap $w-1>=2u$⁠, so they belong to the same interval. Every window within that interval is periodic.
][
각 주기 창을 주기에 맞춰 양쪽으로 최대한 늘린다. 앞의 논증에 따라 서로 다른 최대 구간의 겹침은 $2u$ 미만이다. 이웃한 주기 창은 $w-1>=2u$⁠만큼 겹치므로 같은 구간에 속한다. 반대로 그 안의 모든 창은 주기 창이다.
]

#tr[
Order two intervals $[a,R)$ and $[a',R')$ by $a<a'$⁠. Neither contains the other, so $R<R'$⁠. Then $a'>R-2u>=a+2u$ and $R'>R+2u$⁠. For consecutive intervals the last periodic start $R-w$ and the next $a'$ have a nonperiodic start between them.
][
두 구간 $[a,R)$⁠와 $[a',R')$⁠에서 $a<a'$⁠라 하자. 서로 포함하지 않으므로 $R<R'$⁠이다. 따라서 $a'>R-2u>=a+2u$⁠이고 $R'>R+2u$⁠다. 두 구간이 이웃하면 마지막 주기 창의 시작점 $R-w$⁠와 다음 구간의 첫 시작점 $a'$ 사이에 비주기 창의 시작점이 있다.
]
#sub[Requests of mixed type][두 종류의 창을 모두 담은 요청]
#tr[
If both types of window appear in $x$⁠, take $t$ at the second window start of the first change. Mark all such changes in the text. Each occurs at the beginning of a periodic stretch of starts or one position past its end. Assign all change marks within distance $2h$ of each $p$⁠. There are $O(1)$ by the separation bound, and $t$ works for every occurrence. The cost at this scale is $O(X)$⁠.
][
$x$⁠에 두 종류의 창이 모두 있으면 유형이 처음 바뀔 때 두 번째 창의 시작점을 $t$⁠로 택한다. 원문에서도 유형이 바뀌는 위치를 모두 표시한다. 주기 창 시작점들이 이어지는 구간의 시작점이나 마지막 바로 다음이다. 각 $p$⁠에서 거리 $2h$ 이내의 표시를 모두 배정한다. 간격 하한으로 개수가 상수 이하고 $t$⁠는 모든 출현 구간에 통한다. 한 크기에서 비용은 $O(X)$⁠이다.
]
#sub[Requests consisting only of periodic windows][모든 창이 주기 창인 요청]
#tr[
Such an $x$ lies in one maximal interval at each occurrence. Its least period $v<=u$ and phase are intrinsic by agreement. Define phase zero as the start of the lexicographically least rotation of the primitive period. The rotations are all different. Use as offsets the first and last phase-zero letters inside $x$⁠, whether or not a full copy starts there.
][
이런 $x$⁠는 나타날 때마다 최대 구간 하나 안에 있다. 주기 일치에 따라 최소 주기 $v<=u$⁠와 위상은 $x$⁠에서 정해진다. 최소 주기를 한 바퀴 읽는 회전들 중 사전순으로 가장 앞선 회전의 시작을 위상 0으로 둔다. 이 회전들은 모두 다르다. $x$ 안에서 위상 0인 첫 글자와 마지막 글자를 쓴다. 마지막 글자부터 온전한 한 주기가 들어갈 필요는 없다.
]

#hd[8][The two periodic offsets][주기 구간에서 쓰는 두 위치]
#tr[
For every maximal interval from Section 7 containing $p$ and of length at least $h$⁠, let $R$ be the exclusive right endpoint. Assign to $p$ all phase-zero positions $j$ in the interval satisfying
][
7절의 최대 구간 중 $p$⁠를 포함하고 길이가 $h$ 이상인 것을 잡는다. 마지막 글자의 다음 위치를 $R$⁠라 하자. 이 구간에 속하고 아래 조건을 만족하는 모든 위상 0 위치 $j$⁠를 $p$⁠에 배정한다.
]
$ abs(j-p)<=2h, quad (abs(j-p)<=v quad "or" quad R-j<=2v). $
#tr[
At most two such intervals contain $p$⁠. Apart from the leftmost, their starts lie in $(p-2u,p]$ and are more than $2u$ apart. Each interval contributes at most three phase-zero positions near $p$ and two in $[R-2v,R)$⁠. The cost per scale is $O(X)$⁠.
][
$p$⁠를 포함하는 구간은 최대 두 개다. 맨 왼쪽 것을 빼면 시작점은 $(p-2u,p]$ 안에 있고 서로의 거리는 $2u$⁠보다 크기 때문이다. 한 구간에서 위상 0인 위치는 $p$ 근처에 최대 세 곳, $[R-2v,R)$⁠에 두 곳이다. 이 크기의 비용은 $O(X)$⁠이다.
]
#sub[Translate an occurrence while retaining the mark][표시를 놓치지 않는 이동]
#tr[
Start with any occurrence of $x$ containing $p$⁠. Translate it to the right in steps of $v$ while keeping it inside the interval and still over $p$⁠. Write $a$ for its final start. If $a+v>p$⁠, its first phase-zero letter lies within $v$ of $p$⁠. Otherwise $a+m+v>R$⁠, so its last phase-zero letter is within $2v$ of $R$⁠. That letter also lies within $2h$ of $p$ because the occurrence contains both. This proves the required assignment. Using only the first offset could miss a position close to the right end.
][
$p$⁠를 포함하는 $x$⁠의 출현 구간을 잡는다. 최대 구간 안에 머물고 $p$⁠도 계속 포함하는 한 오른쪽으로 $v$⁠씩 옮긴다. 최종 시작점을 $a$⁠라 하자. $a+v>p$⁠이면 위상 0인 첫 글자가 $p$⁠에서 거리 $v$ 이내다. 그 외에는 $a+m+v>R$⁠이므로 위상 0인 마지막 글자가 $R$⁠에서 거리 $2v$ 이내다. 같은 출현 구간 안에 있으므로 $p$⁠와의 거리도 $2h$ 이내다. 첫 글자만 사용하면 오른쪽 끝에 가까운 표시를 놓칠 수 있다.
]
#boxnote[
#step(tr[Anchor property.][기준 위치의 성질.])#tr[
At every scale the assigned pairs have total weight $O(L X)$⁠. Each word has at most two intrinsic offsets. For each $p in A(x)$ at least one occurrence through $p$ realizes an assigned anchor at such an offset. The occurrence may depend on $p$⁠.
][
크기 하나에서 배정한 쌍의 가중치 합은 $O(L X)$⁠이다. 단어마다 상대 위치를 최대 두 개 정하면 각 $p in A(x)$⁠에서 $p$⁠를 지나는 한 출현이 그중 한 곳에서 배정된 기준 위치를 만난다. 이 출현은 $p$⁠에 따라 달라질 수 있다.
]]
#sub[The total event price][항목 비용의 합]
#tr[
Let $y_p$ count the tickets of position $p$ after Section 2. Set $xi_p=S+n c_p y_p$⁠, using zero for the product at an unused position. Then $X=2n S$⁠. Over $O(L)$ scales the sum of pair weights is $O(L^2 X)$⁠. It bounds $n$ times the total event price $B$ after each pair is replicated for its tickets. Thus $B=O(L^2 S)$⁠. Lemma 3 gives the promised $P_0$⁠. This proves the approximation in Theorem 1.
][
2절에서 $p$⁠를 선택한 횟수를 $y_p$⁠라 하자. 쓰지 않은 위치에서는 곱을 0으로 두고 $xi_p=S+n c_p y_p$⁠로 둔다. 그러면 $X=2n S$⁠이다. 크기 $O(L)$⁠개에 걸친 쌍의 가중치 합은 $O(L^2 X)$⁠이다. 각 쌍을 사본마다 복제한 뒤의 항목 비용 합을 $B$⁠라 하면 $n B$⁠가 이 값을 넘지 않는다. 따라서 $B=O(L^2 S)$⁠이고 보조정리 3은 약속한 $P_0$ 상한을 준다. 정리 1의 근사비를 얻었다.
]

#hd[9][Finding the queries efficiently][질의를 빠르게 만드는 방법]
#sub[At most twice the length in requests][요청 수의 상한]
#tr[
Use the compact prefix tree of all suffixes, keeping their ends as explicit nodes. Factors on one edge, measured strictly after the parent and up to the child, have identical sets of occurrence starts. So the shortest requested one implies all others on that edge. There are at most $2n$ edges. This observation also underlies earlier set-cover algorithms #ref(2). For all lengths up to $k$ use each edge's first depth if at most $k$⁠. For length exactly $k$ keep just the edges that contain it.
][
접미사를 모두 넣은 압축 접두사 트리에서 접미사의 끝은 정점으로 남긴다. 한 간선에서 부모의 바로 다음 깊이부터 자식까지 해당하는 부분문자열은 출현 시작점 집합이 같다. 이 중 요청한 가장 짧은 것만 남기면 된다. 간선은 최대 $2n$⁠개다. 기존 집합 덮개 알고리즘 #ref(2)⁠도 이 성질을 쓴다. 길이 $k$ 이하가 대상이면 각 간선의 첫 깊이가 $k$ 이하인 경우만 취한다. 정확히 $k$⁠만 원하면 깊이 $k$⁠를 포함하는 간선만 쓴다.
]
#sub[Words and periods][단어와 주기]
#tr[
Sort substrings of power-of-two lengths by doubling, pairing names for the two halves and retaining suffix ranks in both directions. This takes $n L^(O(1))$ time and space. Longest common prefixes follow by testing lengths from largest to smallest. A word's interval in suffix order follows by binary search. A stack over adjacent common prefixes constructs the compact edges.
][
길이가 2의 거듭제곱인 부분문자열을 절반씩 나누어 두 이름의 쌍으로 정렬한다. 정방향과 역방향 접미사 순위도 저장한다. 시간과 공간은 $n L^(O(1))$⁠이다. 가장 긴 공통 접두사는 큰 길이부터 확인해 구한다. 단어가 차지하는 접미사 순위 구간은 이진 탐색으로 찾는다. 인접 접미사의 공통 접두사 길이를 차례로 읽어 스택으로 압축 간선을 만든다.
]

#tr[
For a length-$w$ window find the nearest later start with the same $3u$-letter prefix by grouping starts. If its distance $d<=u$⁠, test agreement for $w-d$ letters. This finds the least qualifying period. Indeed if the true least period were $v>d$⁠, the length-$3u$ prefix would be $d$-periodic as well. Since $3u>=v+d$⁠, Section 7 would force $d$ throughout. If no such later start exists within $u$⁠, no qualifying period is possible.
][
길이 $w$⁠인 창마다 첫 $3u$⁠자가 같은 시작점을 모아 다음 시작점까지의 거리 $d$⁠를 구한다. $d<=u$⁠이면 $w-d$⁠자가 일치하는지 확인한다. 이 방법으로 최소 주기를 찾을 수 있다. 실제 최소 주기가 $v>d$⁠라면 $3u$⁠자 접두사에 주기 $d$⁠도 있다. $3u>=v+d$⁠이므로 7절에 따라 전체에 주기 $d$⁠가 생겨 모순이다. 거리 $u$ 이내에 다음 시작점이 없다면 주기 창이 아니다.
]

#tr[
Take the least suffix rank among the first $v$ starts of a maximal interval for phase zero. Use prefix sums to price the tiles' words, a heap for greedy selection on $O(n)$ incidences per scale, and successor arrays for the first marked start or change.
][
최대 구간의 첫 $v$⁠개 시작점 중 접미사 순위가 가장 낮은 곳을 위상 0으로 정한다. 누적합으로 각 단어의 비용을 구한다. 크기마다 연결 수가 $O(n)$⁠이므로 힙으로 탐욕법을 실행하고 이후 처음 표시한 시작점과 유형이 바뀌는 곳을 배열에 기록한다.
]

#hd[10][Box incidences for both passes][두 번의 탐색에 쓸 직육면체]
#tr[
Build anchors twice. For the first selection use $xi_p=1$⁠, for the second the weights of Section 8. Both give $O(n L^2)$ pairs since the second weights are at least $S$⁠. No position gets more than $r$ tickets. Indeed every request it covers has retired by that many choices. Replication for the second selection therefore stays within $n L^(O(1))$⁠.
][
기준 위치를 두 번 만든다. 첫 선택에는 $xi_p=1$⁠을 쓰고 둘째 선택에는 8절의 가중치를 쓴다. 둘째 가중치가 $S$ 이상이므로 두 경우 모두 쌍은 $O(n L^2)$⁠개다. 한 위치를 $r$⁠번 고르면 그 위치로 덮는 요청은 모두 사라지므로 사본 수도 그 이하다. 두 번째 선택에 필요한 복제를 해도 $n L^(O(1))$⁠에 머문다.
]
#sub[Three coordinates][세 좌표]
#tr[
For $p<=j$ represent an event by the rank in reversed suffix order corresponding to the reversed prefix ending at $j$⁠, the forward suffix rank at $j$⁠, and $j-p$⁠. The query of Section 5 uses two rank intervals and third coordinate at most $t$⁠. This is a box. Reversing gives a box for the other orientation. The uncompressed trees in the proof need never be built.
][
$p<=j$⁠일 때 첫 좌표는 $j$⁠에서 끝나는 접두사를 뒤집은 문자열의 역방향 접미사 순위이다. 둘째는 $j$⁠에서 시작하는 정방향 접미사의 순위이고 셋째는 $j-p$⁠이다. 5절의 질의는 순위 구간 두 개와 셋째 좌표가 $t$ 이하라는 조건으로 직육면체를 이룬다. 반대 방향도 같다. 증명에서 쓴 압축 전 트리를 만들 필요는 없다.
]

#tr[
Recursively bisect each coordinate domain. Each box splits disjointly into $O(L^3)$ products of canonical intervals, called cells. Each event lies in $O(L^3)$ possible cells. Match the two lists by sorting. For each nonempty cell store incident positions and incident requests. Remove duplicate entries within each list for the first selection.
][
각 좌표 범위를 재귀적으로 반씩 나눈다. 각 직육면체는 표준 구간 세 개를 곱한 셀 $O(L^3)$⁠개로 겹치지 않게 나뉜다. 항목 하나가 속할 수 있는 셀도 $O(L^3)$⁠개다. 정렬로 두 목록을 짝짓는다. 빈 셀은 버리고 각 셀의 위치와 요청 목록을 저장한다. 첫 선택에서는 각 목록에서 중복을 없앤다.
]
#sub[Bounded multiplicity][한 위치가 같은 요청을 덮는 횟수]
#tr[
One position and one request meet through at most an absolute constant $b$ cells. Two starts at distance $d<=u$ would give the request and all its windows period $d$⁠. Thus if even one window is nonperiodic, at most $1+2h/u$ starts cover a position. For periodic requests use two intervals, five anchors each and two offsets. Small scales are constant. Each matching event and box pair meets in exactly one cell by disjointness.
][
한 위치와 한 요청이 함께 속하는 셀은 절대상수 $b$⁠개 이하다. 두 출현의 거리가 $d<=u$⁠라면 요청과 그 안의 모든 창에 주기 $d$⁠가 생긴다. 비주기 창이 하나라도 있으면 한 위치를 지나는 출현은 최대 $1+2h/u$⁠개다. 주기형에서는 구간 두 개, 구간마다 기준 위치 다섯 개와 상대 위치 두 개면 충분하다. 작은 크기는 직접 세면 된다. 분할이 서로소라서 일치하는 항목과 질의 한 쌍은 셀 하나에서만 만난다.
]

#hd[11.1][Maintaining the two greedy choices][두 탐욕법의 구현]
#sub[First selection][첫 선택]
#tr[
For each cell store the total active request weight and its last reported value. Initially report the true total. Report again when the total drops below half the last report, including a drop to zero from a positive value. Each report updates the score of all incident positions in a heap. Each position's score is the sum of its cells' reports. By Section 10 it lies between the true covered weight and $2b$ times that value. Use the maximum score per price, so $D=2b$ works in Section 2.
][
셀마다 남은 요청의 가중치 합과 직전에 알린 값을 저장한다. 처음에는 실제 합을 알린다. 합이 직전 값의 절반 미만으로 줄면 다시 알린다. 양수에서 0으로 떨어지는 경우도 포함한다. 알릴 때마다 셀에 속한 위치들의 점수를 힙에서 갱신한다. 각 점수는 그 위치가 속한 셀에서 알린 값의 합이다. 10절에 따라 실제 가중치 합 이상이고 그 $2b$⁠배 이하다. 비용당 점수가 최대인 위치를 고르면 2절에서 $D=2b$⁠로 충분하다.
]

#tr[
There are $O(L)$ reports per cell since the smallest positive weight is at least $2^(-r)$⁠. For a chosen position visit the active lists of its cells, collect distinct requests and halve each once. Update all their cells and unlink retired requests. Each position visits its cells at most $r$ times. Each request incurs at most $b r$ list visits in total, and at most $r$ changes to all its memberships.
][
가장 작은 양의 가중치는 적어도 $2^(-r)$⁠이므로 한 셀은 $O(L)$⁠번 알린다. 선택한 위치의 셀에서 남은 요청들을 모은다. 중복을 빼고 한 번씩 가중치를 절반으로 줄인다. 해당 요청의 모든 셀을 갱신하고 끝난 요청은 뺀다. 한 위치는 자기 셀을 최대 $r$⁠번 방문한다. 한 요청이 목록에서 열리는 횟수는 총 $b r$ 이하이고 소속 셀 전체를 바꾸는 횟수는 최대 $r$⁠번이다.
]
#sub[Second selection][둘째 선택]
#tr[
Sort each cell's events by the order of Section 5 with a fixed tie rule, ordering ticket IDs separately. Merge a box's lists until the first $q$ distinct tickets or exhaustion. By bounded multiplicity at most $b q$ event copies need be read. Store the certificates explicitly, sort to remove duplicates and maintain the second greedy choice by incidence lists and a heap. Each certificate is removed only once.
][
5절의 순서와 고정한 동점 처리 기준으로 셀마다 항목을 정렬한다. 사본 번호도 따로 구별한다. 한 직육면체의 목록을 합치며 서로 다른 사본 $q$⁠개를 찾거나 끝까지 읽는다. 중복 횟수의 한계 덕분에 항목 사본을 $b q$⁠개까지만 읽으면 된다. 증명 집합은 직접 저장하고 정렬로 중복을 없앤다. 소속 목록과 힙으로 두 번째 선택을 수행한다. 각 집합은 한 번만 지운다.
]

#hd[11.2][Time and space accounting][시간과 공간의 합산]
#sub[Records before the greedy selections][선택 전에 만드는 항목]
#tr[
For the full problem, at most $2n$ edge representatives generate at most four boxes each. Both anchor constructions have $O(n L^2)$ pairs. Replicating each pair at most $r$ times gives $O(n L^3)$ events. Each box or event contributes $O(L^3)$ records to the canonical decomposition. Thus even before deduplication the lists contain $O(n L^6)$ records. Sorting adds only a logarithmic factor in time.
][
전체 문제에서 변을 대표하는 요청은 최대 $2n$⁠개이고 요청마다 직육면체는 최대 네 개다. 기준 위치를 두 번 구할 때마다 쌍은 $O(n L^2)$⁠개다. 쌍마다 최대 $r$⁠번 복제해도 항목은 $O(n L^3)$⁠개다. 직육면체와 항목 하나가 각각 분할 목록에 $O(L^3)$⁠번 들어간다. 따라서 중복을 없애기 전에도 총 $O(n L^6)$⁠개다. 정렬 시간에는 로그 인자 하나만 더 든다.
]
#sub[Updates and merges][갱신과 병합]
#tr[
The first pass charges each cell membership for $O(L)$ reports or visits. In the second, initialize a heap with the heads of the lists for a box, then read at most $b q$ entries. A heap operation costs $O(L)$ time. There is at most one stored certificate per request, each with $q$ memberships. Each deletion is charged once. The total time and space are $n L^(O(1))$⁠.
][
첫 선택에서 각 셀의 목록 항목당 보고 또는 방문은 $O(L)$⁠번이다. 둘째 선택에서는 한 직육면체에 속한 각 목록의 맨 앞을 힙에 넣고 최대 $b q$⁠개를 읽는다. 힙 연산 한 번에 $O(L)$ 시간이 든다. 요청마다 증명 집합은 최대 하나이고 사본 $q$⁠개가 속한다. 각 항목은 한 번씩만 지운다. 총 시간과 공간은 $n L^(O(1))$⁠이다.
]
#sub[Explicit requests and prices][직접 준 요청과 비용]
#tr[
For an explicit list of $K$ requests, first validate all intervals. Group by length and the left endpoint of the suffix-rank interval. Equal-length distinct factors have disjoint rank intervals, so one representative per key suffices. Reading and grouping the $K$ inputs is additional work. The $2n$ bound above concerns the full problem.
][
목록으로 요청 $K$⁠개를 받으면 모든 구간이 유효한지 확인한다. 길이와 접미사 순위 구간의 왼쪽 끝이 같으면 하나만 남긴다. 같은 길이의 서로 다른 단어는 순위 구간이 서로소이기 때문이다. $K$⁠개를 읽고 묶는 비용은 별도로 든다. 위의 $2n$⁠개 상한은 전체 문제에 적용했다.
]
#tr[
All key integers have $O(L)$ bits for polynomial prices after scaling weights by $2^r$⁠. This proves the time and space bound. Rational prices of arbitrary bit length still give polynomial time by common scaling.
][
위치 비용이 다항식 크기의 정수이면 가중치에 $2^r$⁠을 곱해 필요한 정수를 $O(L)$⁠비트로 나타낸다. 시간과 공간 상한이 따른다. 길이가 임의인 유리수 비용도 공통 분모를 쓰면 다항 시간에 처리할 수 있다.
]

#hd[12][Encoding a set system in binary][집합 덮개를 이진 문자열로 나타내기]
#tr[
Take a set-cover instance on $m>=1$ elements with unit cost per choice. Assume every element occurs and drop empty and duplicate choices. Join two elements in a graph when some choice contains both. Let $Delta$ be the maximum degree. Color greedily with at most $Delta+1$ colors. Direct each edge from higher to lower color.
][
원소가 $m>=1$⁠개이고 집합 선택 비용이 모두 1인 집합 덮개 문제를 잡는다. 각 원소는 한 번 이상 나타난다고 하고 빈 집합과 중복 집합을 뺀다. 어느 집합에 함께 들어 있는 두 원소를 그래프의 간선으로 잇는다. 최대 차수를 $Delta$⁠라 하자. 탐욕법으로 최대 $Delta+1$⁠가지 색을 쓰고 높은 색에서 낮은 색으로 간선을 향하게 한다.
]
#sub[Binary words for the elements][원소에 붙인 이진 단어]
#tr[
Assign distinct opening and closing words $A_i,B_i$ to every element $i$⁠, using all $2m$ tokens of the form $1 1 thin 0^t thin 1 1$ for $1<=t<=2m$⁠. Put $Z=0^(2m+1)$⁠. Use binary letters throughout. If the outneighbors of $i$ are $j_1,...,j_a$⁠, define
][
원소 $i$⁠마다 여는 단어 $A_i$⁠와 닫는 단어 $B_i$⁠를 배정한다. $1<=t<=2m$⁠에 대해 $1 1 thin 0^t thin 1 1$ 꼴인 서로 다른 단어 $2m$⁠개를 쓴다. 구분 단어는 $Z=0^(2m+1)$⁠이다. 원소 $i$⁠에서 간선이 나가는 이웃을 $j_1,...,j_a$⁠라 할 때 다음을 정의한다.
]
$ W_i=A_i Z W_(j_1) Z ... W_(j_a) Z B_i. $
#tr[
With no children use $A_i Z B_i$⁠. Concatenate one full copy of every $W_i$ and two additional words per $i$⁠, one missing just its first bit and one missing just its last bit. Separate all these blocks with $Z$ and append $Z$⁠. More final zeros are harmless. The total length before padding is at most
][
자식이 없으면 $A_i Z B_i$⁠이다. 각 $W_i$ 전체와 첫 비트만 뺀 사본, 마지막 비트만 뺀 사본을 한 벌씩 잇는다. 블록 사이마다 $Z$⁠를 넣고 끝에도 $Z$⁠를 붙인다. 맨 뒤에 0을 더 붙여도 된다. 추가하기 전 총길이의 상한은
]
$ (m+1)^(O(1)) (Delta+2)^(Delta+2) $
#tr[
since depth in nodes is at most $Delta+1$⁠, branching at most $Delta$⁠, and each node adds $O(m^2)$ bits of its own. A token starts with $11$⁠. The final $11$ of a token cannot start another one because the next gap is too long. A root missing its first bit loses its opener. A root missing its last bit fails on the final one. Thus occurrences of $W_i$ are exactly the complete nodes of type $i$⁠, including children in truncated blocks.
][
이다. 경로의 정점 수는 최대 $Delta+1$⁠, 자식 수는 최대 $Delta$⁠이고 정점마다 직접 쓰는 길이는 $O(m^2)$⁠다. 표지는 $11$⁠로 시작한다. 표지 끝의 $11$ 뒤에는 긴 간격이 있어 새 표지가 시작될 수 없다. 첫 비트를 자른 뿌리는 여는 표지를 잃고 마지막 비트를 자른 뿌리는 끝의 1이 부족하다. 따라서 $W_i$⁠의 출현은 잘린 블록의 자식까지 포함한 온전한 $i$⁠형 정점과 정확히 일치한다.
]

#hd[13.1][A sparse set of cheap marks][비용 1인 위치의 선택]
#sub[Positions outside complete nodes][온전한 정점 바깥]
#tr[
Give price one to every position in no complete node. Selecting all these positions covers every factor other than the $W_i$⁠. Indeed a factor missed at its current occurrence must be inside one complete node, because disjoint outermost complete nodes are separated by cheap gaps. Choose an innermost complete node containing the occurrence. Unless the factor is the entire node, its occurrence can be copied to one of the two truncated blocks. The copy includes a position outside all children, since it is not contained in one child and children are separated by gaps. That position is cheap.
][
어느 온전한 정점에도 속하지 않은 위치의 비용은 1로 둔다. 이들을 모두 고르면 $W_i$⁠들 이외의 모든 부분문자열이 덮인다. 지금 출현한 곳에서 덮이지 않았다면 하나의 온전한 정점 안에 들어간다. 바깥쪽의 온전한 정점들이 값싼 구분 단어로 떨어져 있기 때문이다. 그 출현을 포함하는 가장 안쪽 정점을 고른다. 정점 전체와 다르면 양 끝 중 하나만 자른 블록에 그대로 복사할 수 있다. 한 자식에 들어간 경우는 이미 제외했고 자식들은 구분 단어로 떨어져 있다. 따라서 이 사본에는 모든 자식의 바깥인 값싼 위치가 들어 있다.
]
#sub[Which cheap positions suffice?][어느 위치만 표시하면 되는가]
#tr[
Mark both ends of each maximal cheap interval and each cheap bit equal to one. An occurrence touching cheap and noncheap bits crosses a marked endpoint. An all-cheap occurrence containing a one is marked directly. A word of zeros occurs at the very end, since every block, even truncated, starts and ends with one and the final zero run is longest. Its last bit is already marked.
][
비용 1인 위치가 이어지는 최대 구간마다 양 끝을 표시한다. 비용 1인 위치 중 문자가 1인 곳도 모두 표시한다. 두 비용 영역에 걸친 출현은 표시한 끝점을 지난다. 싼 위치로만 이루어진 출현에 1이 있으면 그 자리에 표시가 있다. 잘린 블록도 양 끝이 1이고 맨 끝의 0 구간이 가장 길다. 따라서 0으로만 된 단어는 이미 표시한 마지막 위치를 지나도록 옮길 수 있다.
]
#sub[Counting the marks][표시 수의 상한]
#tr[
With $e$ graph edges there are $m+2e<=m(Delta+1)$ outermost complete nodes. These are the full roots and the immediate children of the two truncated roots per element. There is at most one more cheap interval than this count. Each truncated root contributes exactly seven cheap ones in its two tokens. Hence the cost is at most
][
그래프의 간선이 $e$⁠개이면 가장 바깥쪽의 온전한 정점은 $m+2e<=m(Delta+1)$⁠개다. 온전한 뿌리와 원소마다 두 번씩 자른 뿌리의 직계 자식을 센 값이다. 싼 구간은 이보다 최대 하나 많다. 잘린 뿌리마다 두 표지에 비용 1인 문자 1이 일곱 개 있다. 따라서 비용은 다음 값 이하다.
]
$ U=2m(Delta+1)+14m+2. $
#hd[13.2][Transferring the optimum][두 최솟값의 관계]
#sub[One designated position per choice][집합마다 지정한 위치]
#tr[
Each choice is a clique. In decreasing color order its elements form a directed path. Descend along this path from the full root copy of the first element. Designate the first bit of the last element’s opening token. The complete nodes containing this bit are precisely the elements of the choice. Distinct choices therefore get different positions.
][
한 집합의 원소는 모두 서로 이웃하므로 색이 높은 순서로 놓으면 유향 경로가 된다. 첫 원소의 온전한 뿌리 사본에서 이 경로를 따라 내려간다. 마지막 원소의 여는 표지에서 첫 비트를 지정한다. 이 비트를 포함하는 온전한 정점은 정확히 그 집합의 원소다. 따라서 다른 집합에는 다른 위치를 지정한다.
]
#sub[From a cover to marks and back][덮개와 표시의 변환]
#tr[
Give designated positions price $P>1$ and the remaining noncheap positions price $Q>P$⁠. Let $tau$ be the minimum cover size. For $Q>=(Delta+1)P$⁠, the minimum attractor cost satisfies
][
지정한 위치의 비용을 $P>1$⁠, 나머지 비싼 위치의 비용을 $Q>P$⁠라 하자. 최소 덮개 크기를 $tau$⁠, 최소 표시 비용을 $"OPT"$⁠라 하자. $Q>=(Delta+1)P$⁠이면
]
#boxnote[$ P tau <= "OPT" <= P tau + U. $]
#tr[
For the upper bound use the designated bits of a minimum cover and the preceding cheap marks. This also lifts a fractional cover of cost $z$ to fractional cost at most $P z+U$⁠, by assigning its fractions to the designated bits and one to the cheap marks.
][
최소 덮개의 지정 위치와 앞서 고른 싼 위치를 표시하면 상한을 얻는다. 비용 $z$⁠인 분수 덮개도 지정 위치에 해당 분수값을 주고 고른 싼 위치에 1을 주면 비용이 $P z+U$ 이하다.
]

#tr[
Conversely, each $W_i$ must be hit in a complete node. Cheap bits hit none. Map each selected price-$P$ bit to its choice. The complete nodes containing a given price-$Q$ bit are nested, with strictly decreasing colors down the chain. For each of at most $Delta+1$ elements on it take any choice containing that element. This produces a set cover of size at most the total marking cost divided by $P$⁠. Only element coverage is needed in this direction.
][
반대로 각 $W_i$⁠는 온전한 정점 안에서 표시를 만나야 한다. 싼 위치는 이를 덮지 못한다. 비용 $P$⁠인 표시는 대응하는 집합 하나로 옮긴다. 비용 $Q$⁠인 한 표시를 포함하는 온전한 정점들은 서로 포개지며 안으로 갈수록 색이 낮아진다. 이 사슬의 원소는 최대 $Delta+1$⁠개다. 원소마다 이를 포함하는 집합을 하나씩 고르면 표시 비용을 $P$⁠로 나눈 값 이하의 집합 덮개를 얻는다. 이 방향에서는 원소만 덮으면 된다.
]
#localnote[#tr[For example, if a choice consists of elements of colors 5, 3 and 1, use its own descent through those three nodes. The presence of an edge from 5 directly to 1 does not force us to skip color 3.][색이 5, 3, 1인 세 원소를 택하려면 차례로 세 정점을 내려간다. 색 5에서 1로 바로 가는 간선이 있어도 3을 거쳐 갈 수 있다.]]

#hd[14][Sparse tests for Label Cover][레이블 덮개에 쓸 검사 집합]
#sub[Input to the hardness reduction][계산 하한의 출발점]
#tr[
We use the theorem of Moshkovitz and Raz #ref(5) as stated in Theorem 2.1 of #ref(4). For a SAT input of size $N$ and a fixed rational $0<eta<1$ take an integer $t=eta log_2 log_2 N + O(1)$⁠, rounding down, and $epsilon=t^(-3)$⁠. Only large $N$ matter. In polynomial time we obtain a bipartite projection game of polynomial size. Each edge $e$ has a map $pi_e$ from the left alphabet to the right alphabet. All edges can be satisfied in a yes instance. In a no instance at most an $epsilon$ fraction can be satisfied by any labeling. Both degrees are bounded by a polynomial in $t$⁠, and both alphabet sizes are at most $exp(t^(O(1)))$⁠. The error is admissible for large $N$ since it decays more slowly than any inverse power of the game size.
][
Moshkovitz와 Raz의 정리 #ref(5)⁠를 문헌 #ref(4)⁠의 정리 2.1 형태로 쓴다. 크기 $N$⁠인 SAT 입력과 고정한 유리수 $0<eta<1$⁠에 대해 정수 $t=eta log_2 log_2 N + O(1)$⁠을 내림으로 정하고 $epsilon=t^(-3)$⁠으로 둔다. 충분히 큰 $N$⁠만 보면 된다. 다항 시간에 다항식 크기의 이분 그래프를 얻는다. 각 간선 $e$⁠에는 왼쪽 레이블을 오른쪽 레이블로 보내는 사상 $pi_e$⁠가 있다. 만족 가능하면 모든 간선을 만족시킬 수 있다. 불가능하면 어떻게 레이블을 정해도 만족하는 비율은 $epsilon$ 이하다. 양쪽 차수는 $t$⁠의 다항식 이하이고 각 레이블 수는 $exp(t^(O(1)))$ 이하다. 이 오차는 게임 크기의 어떤 고정 음의 거듭제곱보다도 느리게 감소하므로 충분히 큰 $N$⁠에서 허용 범위에 든다.
]

#tr[
The two sides are regular separately, with degrees $d_A,d_B$⁠. Replace each vertex by as many copies as its degree. Replace each edge by all pairs of copies with the same map. Each side now has $H$ vertices, where $H$ is the original number of edges. The common degree is $d_A d_B$⁠. The value is unchanged. Copying labels gives one direction. Independently sampling a copy at each original vertex gives the other by expectation.
][
양쪽은 각각 차수가 $d_A,d_B$⁠인 정규 그래프 구조를 갖는다. 각 정점을 자기 차수만큼 복제하고 각 간선을 원래 사상을 유지한 모든 사본 쌍으로 바꾼다. 이제 양쪽 정점 수는 원래 간선 수 $H$⁠와 같고 공통 차수는 $d_A d_B$⁠다. 레이블을 복사하면 값은 줄지 않는다. 반대로 정점마다 무작위로 사본 하나를 독립적으로 뽑아 기댓값을 취하면 늘지도 않는다.
]
#sub[Testing at most $t$ bits at a time][한 번에 최대 $t$⁠비트 검사]
#tr[
On the right alphabet of size $s$ build a family $F$ of binary functions realizing every prescribed pattern on at most $t$ symbols. There are at most $(2+2s)^(t+1)$ patterns. A uniform function meets each with probability at least $2^(-t)$⁠. Fix its bits successively by conditional expectations over unserved patterns and repeat. This takes $2^t t^(O(1))$ functions and polynomial time in $N$⁠, since the number of patterns is $exp(t^(O(1)))=N^(o(1))$⁠.
][
오른쪽 레이블 $s$⁠개 중 최대 $t$⁠개에 지정한 모든 비트 배정을 실현하는 이진 함수족 $F$⁠를 만든다. 배정은 최대 $(2+2s)^(t+1)$⁠개다. 무작위 함수 하나가 각 배정을 만족할 확률은 $2^(-t)$ 이상이다. 남은 배정 수에 조건부기댓값을 써서 비트를 하나씩 정한 뒤 반복한다. 함수 $2^t t^(O(1))$⁠개면 충분하다. 배정 수가 $exp(t^(O(1)))=N^(o(1))$⁠이므로 $N$⁠에 대한 다항 시간이면 된다.
]

#hd[15.1][The gap in cover size][덮개 크기의 차이]
#tr[
Make one element $(e,f)$ for each edge and $f in F$⁠. A choice specifies a vertex and one of its labels. On an incident edge $e$⁠, a left label $a$ covers the element if $f(pi_(e)(a))=1$⁠, and a right label $b$ covers it if $f(b)=0$⁠. A consistent pair covers every test on its edge. The yes case therefore has a cover of size $2H$⁠.
][
간선과 $f in F$⁠의 쌍 $(e,f)$⁠마다 원소를 하나 만든다. 한 선택은 한 정점과 그 레이블 하나로 정한다. 그 정점에 닿는 간선 $e$⁠에서 왼쪽 레이블 $a$⁠는 $f(pi_(e)(a))=1$⁠이면, 오른쪽 레이블 $b$⁠는 $f(b)=0$⁠이면 그 원소를 덮는다. 일치하는 쌍은 해당 간선의 모든 검사를 덮으므로 만족 가능한 경우 크기 $2H$⁠의 덮개가 있다.
]

#tr[
Every element is coverable. If $f$ is identically one, take any left label. Otherwise a right label where $f$ vanishes suffices. Discard empty sets and keep one vertex-label representative of each distinct set. The yes case needs at most $2H$ choices after this step.
][
모든 원소를 덮을 수 있다. $f$⁠가 항상 1이면 왼쪽 레이블을 아무거나 고른다. 아니면 $f$⁠가 0인 오른쪽 레이블을 고른다. 빈 집합을 버리고 같은 집합을 나타내는 정점과 레이블 쌍은 대표 하나만 남긴다. 만족 가능할 때는 이 과정을 거쳐도 최대 $2H$⁠개면 된다.
]
#sub[Decoding a small cover][작은 덮개에서 레이블을 고르는 방법]

#tr[
Fix $0<sigma<1$⁠. If at most $(1-sigma)t H$ choices cover the elements, at least a $sigma$ fraction of edges have at most $t$ selected labels in total at their endpoints. Each such edge has a consistent pair. Otherwise prescribing zero on the projected left labels and one on the right labels gives an uncovered test. Sample a uniform selected label independently per vertex, filling empty lists arbitrarily.
][
$0<sigma<1$⁠을 고정한다. $(1-sigma)t H$⁠개 이하로 덮었다면 양 끝의 선택 수 합이 $t$ 이하인 간선이 적어도 $sigma$ 비율만큼 있다. 각 간선에는 일치하는 쌍이 있다. 없으면 왼쪽 레이블의 상에는 0을, 오른쪽에서 고른 레이블에는 1을 주는 검사가 덮이지 않는다. 정점마다 고른 레이블 중 하나를 독립적으로 균등하게 뽑고 빈 목록에서는 임의로 정한다.
]

#tr[
Indeed, if $a_v$ labels are chosen at $v$⁠, averaging the endpoint sum over edges gives $(sum_v a_v)/H<=(1-sigma)t$⁠. Markov's inequality yields the stated fraction. Each consistent pair then has probability at least $1/t^2$ of being sampled. The expected satisfied fraction is at least $sigma/t^2>epsilon$ once $t>1/sigma$⁠. Thus in a no instance $tau>(1-sigma)t H$⁠.
][
실제로 정점 $v$⁠에서 레이블을 $a_v$⁠개 고르면 간선 양 끝의 선택 수 합은 평균이 $(sum_v a_v)/H<=(1-sigma)t$⁠이다. 마르코프 부등식으로 위 비율을 얻는다. 일치하는 각 쌍을 뽑을 확률은 $1/t^2$ 이상이다. $t>1/sigma$⁠이면 만족하는 간선 비율의 기댓값은 적어도 $sigma/t^2$⁠이므로 $epsilon$⁠을 넘는다. 따라서 만족 불가능하면 $tau>(1-sigma)t H$⁠이다.
]
#hd[15.2][Hardness with three prices][세 가지 비용에서의 근사 난이도]
#sub[Size of the binary word][이진 문자열의 길이]
#tr[
Write $D=d_A d_B$ for the common degree and $R=2 D abs(F)$⁠. There are $H D$ edges, so $2m=H R$⁠. Two elements sharing a choice have edges sharing an endpoint. Counting the elements at both ends, including the given element, gives
][
공통 차수를 $D=d_A d_B$⁠라 하고 $R=2 D abs(F)$⁠로 둔다. 간선은 $H D$⁠개이므로 #box[$2m=H R$]이다. 한 선택을 공유하는 원소들의 간선은 끝점을 공유한다. 주어진 원소까지 포함해 양 끝점에 붙은 원소를 모두 세면 다음을 얻는다.
]
$ Delta+1 <= R <= 2^t t^(O(1)) <= (log N)^(eta+o(1)). $
#tr[
Append $N$ zeros as allowed in Section 12. Since $Delta log(2+Delta)=o(log N)$⁠, construction time is polynomial and $N<=n<=N^(O(1))$⁠. Only now compute $L=ceil(log_2(n+2))$⁠. Then $R=o(L)$ for fixed $eta<1$⁠.
][
12절의 문자열 끝에 0을 $N$⁠개 더 붙인다. $Delta log(2+Delta)=o(log N)$⁠이므로 구성 시간은 다항식이고 $N<=n<=N^(O(1))$⁠이다. 이 길이로 $L=ceil(log_2(n+2))$⁠을 계산한다. 고정한 $eta<1$⁠에 대해 $R=o(L)$⁠이다.
]
#sub[The price ratio][비용의 비율]
#tr[
Use $P=L^2$ and $Q=L^3$⁠. For all sufficiently large $N$ we have $Q>=(Delta+1)P$⁠. The extra cost of Section 13 satisfies
][
$P=L^2$⁠, $Q=L^3$⁠으로 정한다. 충분히 큰 모든 $N$⁠에서 $Q>=(Delta+1)P$⁠이다. 13절의 추가 비용은 다음과 같다.
]
$ U <= H R (R+7)+2 = o(H L^2). $
#tr[
Dividing the no-case lower bound by the yes-case upper bound and using $log_2 log_2 n=log_2 log_2 N+O(1)$ gives
][
만족 불가능한 경우의 하한을 가능한 경우의 상한으로 나누고 $log_2 log_2 n=log_2 log_2 N+O(1)$⁠을 쓰면 다음 비율을 얻는다.
]
$ frac((1-sigma)t H L^2, 2H L^2+H R(R+7)+2) = (frac((1-sigma)eta,2)+o(1))log_2 log_2 n. $
#tr[
Given $alpha$⁠, first fix rational $2alpha<eta<1$⁠, then $0<sigma<1$ with $(1-sigma)eta>2alpha$⁠. The ratio exceeds the target for all sufficiently large $N$⁠. The finitely many smaller inputs can be decided directly. This proves Theorem 2.
][
$alpha$⁠를 주면 먼저 유리수 $2alpha<eta<1$⁠을 택하고 $(1-sigma)eta>2alpha$⁠인 $0<sigma<1$⁠을 고른다. 충분히 큰 $N$⁠에서 목표 근사비를 넘는다. 남은 유한한 작은 입력은 직접 판정하면 된다. 이로써 정리 2를 얻는다.
]

#hd[16][Two integrality gaps][두 가지 정수성 간극]
#boxnote[
#step(tr[Theorem 4 (Binary examples).][정리 4 (이진 문자열 예).])#tr[
For the full problem with prices in $\{1,L^2,L^3\}$ the relaxation of Section 1 can have gap $Omega(log log n)$⁠. For unit prices and all lengths up to $k$⁠, or exactly $k$⁠, the gap can be $Omega(log k)$ with $k=Theta(log n)$⁠. Both examples are binary.
][
이진 문자열에서 비용이 $\{1,L^2,L^3\}$⁠에 속해도 전체 문제의 정수성 간극은 $Omega(log log n)$⁠에 이른다. 비용이 모두 1이고 길이가 $k$ 이하이거나 정확히 $k$⁠인 경우에는 $k=Theta(log n)$⁠에서 간극이 $Omega(log k)$⁠에 이른다.
]]
#sub[Full weighted problem][위치 비용이 있는 전체 문제]
#tr[
For a positive integer $b$⁠, let the elements be all $b$-subsets of a set of $2b$ coordinates. Each coordinate is one choice, covering the subsets containing it. Fraction $1/b$ on each choice suffices, at cost two. An integral cover needs $b+1$ choices, since the unused coordinates must number less than $b$⁠.
][
양의 정수 $b$⁠를 잡는다. 좌표 $2b$⁠개 중에서 $b$⁠개를 고른 모든 부분집합을 원소로 쓴다. 좌표 하나를 택하면 그 좌표를 포함하는 원소들을 덮는다. 각 좌표에 $1/b$⁠씩 주면 총비용 2로 충분하다. 정수 덮개에서는 남은 좌표가 $b$⁠개보다 적어야 하므로 $b+1$⁠개가 필요하다.
]

#tr[
Put $m=binom(2b,b)<=2^(2b)$⁠. For this gap example only, append $2^(m^2)$ zeros after Section 12. Then $L>=m^2>=Delta+1$⁠. The length is at most $2^(m^2)+(m+1)^(O(m))$⁠, so $log log n=O(b)$⁠. With $P=L^2$ and $Q=L^3$⁠, Section 13 gives fractional cost at most $2L^2+O(m^2)$ and integral cost at least #box[$(b+1)L^2$]. The integral-to-fractional ratio is $Omega(log log n)$⁠. The padding in the polynomial reduction of Section 15 remains just $N$ zeros.
][
$m=binom(2b,b)<=2^(2b)$⁠라 하자. 이 간극 예에서만 12절의 문자열 뒤에 0을 $2^(m^2)$⁠개 붙인다. $L>=m^2>=Delta+1$⁠이고 길이는 $2^(m^2)+(m+1)^(O(m))$ 이하여서 $log log n=O(b)$⁠이다. $P=L^2$⁠, $Q=L^3$⁠으로 놓으면 13절에 따라 분수 비용은 $2L^2+O(m^2)$ 이하이고 정수 비용은 #box[$(b+1)L^2$] 이상이다. 비율은 $Omega(log log n)$⁠이다. 15절의 다항 시간 환원에서는 0을 $N$⁠개만 추가한다.
]
#sub[Unit prices with a length limit][비용이 같고 길이를 제한한 문제]
#tr[
We use a family of binary prefix pairs related to the dyadic rectangles of Pach and Tardos #ref(6). We prove the needed estimates to control two consecutive depths and encode them without extra letters. This is a gap for the stated relaxation. It does not rule out a better algorithm.
][
Pach와 Tardos #ref(6)⁠가 사용한 이진 분할 직사각형과 관련된 접두사 쌍을 쓴다. 인접한 두 깊이에서 필요한 부등식을 직접 증명하고 문자를 더 쓰지 않고 부호화한다. 여기서 얻는 분수 완화의 간극은 더 나은 알고리즘의 가능성을 남겨 둔다.
]

#hd[17][Two depths of binary prefixes][두 깊이의 이진 접두사]
#tr[
Take a large integer $d$⁠, $M=2^d$ and $N=128d M$⁠. Sample $N$ independent pairs $(X_i,Y_i)$ of independent uniform binary words of length $d+1$⁠. At depth $j$ and split $0<=a<=j$⁠, group records by the first $a$ bits of $X_i$ and the first $j-a$ bits of $Y_i$⁠. A bucket specifies the split and both prefixes.
][
큰 정수 $d$⁠에 대해 $M=2^d$⁠, $N=128d M$⁠으로 둔다. 길이가 $d+1$⁠인 두 이진 문자열을 각각 독립 균등하게 뽑아 만든 쌍 $(X_i,Y_i)$⁠를 독립적으로 $N$⁠개 얻는다. 깊이 $j$⁠와 분할점 $0<=a<=j$⁠에서 $X_i$⁠의 앞 $a$⁠비트와 $Y_i$⁠의 앞 $j-a$⁠비트가 같은 쌍을 모은다. 분할점과 두 접두사를 지정하면 한 묶음이 된다.
]
#sub[Many records in each bucket at depth $d+1$][깊이 $d+1$⁠에서의 묶음 크기]
#tr[
The expected size is $64d$⁠. The Chernoff bound and a union bound show that the probability some bucket has fewer than $32d$ records is at most $(d+2) 2M exp(-8d)=o(1)$⁠.
][
평균 크기는 $64d$⁠다. 체르노프 부등식을 쓰고 각 확률을 더하면 크기가 $32d$⁠보다 작은 묶음이 있을 확률은 $(d+2) 2M exp(-8d)=o(1)$ 이하다.
]
#sub[No small set hits all buckets at depth $d$][깊이 $d$⁠의 모든 묶음을 만나는 데 필요한 쌍의 수]
#tr[
Fix $s=floor(M (log_2 d)/4)$ record indices. Reveal all their $Y$ bits. For $a=1,...,d$⁠, reveal the $a$-th bit of each $X$ at step $a$⁠. Just before this, group the $s$ indices by $a-1$ left bits and $d-a$ right bits. The $M/2$ group sizes $ell_i$ sum to $s$⁠. Both new children of every group must be nonempty. The conditional probability is at most
][
쌍 $s=floor(M (log_2 d)/4)$⁠개의 번호를 고정하고 $Y$⁠의 모든 비트를 공개한다. $a=1,...,d$ 순서로 각 $X$⁠의 $a$⁠번째 비트를 공개한다. 바로 전 단계에 왼쪽 $a-1$⁠비트와 오른쪽 $d-a$⁠비트로 분류한 $M/2$⁠개 묶음의 크기 $ell_i$⁠를 더하면 $s$⁠다. 모든 묶음의 두 자식이 각각 비어 있지 않을 조건부확률은
]
$ product_i exp(-2 dot 2^(-ell_i)) <= exp(-M dot 2^(-2s/M)). $
#tr[
Indeed the probability for a group of positive size $ell$ is $1-2^(1-ell)$⁠, and for an empty group it is zero. The inequality uses convexity. Over the $d$ steps this gives at most $exp(-M sqrt(d))$⁠. There are at most $(e N/s)^s=exp(O(M (log d)^2))$ choices of indices. Thus both desired properties hold together with probability tending to one. Any smaller hitting set could be extended to size $s$⁠.
][
이하다. 양의 크기 $ell$⁠에서는 확률이 $1-2^(1-ell)$⁠이고 빈 묶음에서는 0이다. 마지막 부등식은 볼록성에서 나온다. $d$⁠단계에 걸친 확률은 $exp(-M sqrt(d))$ 이하다. 번호를 고르는 방법은 최대 $(e N/s)^s=exp(O(M (log d)^2))$⁠가지다. 따라서 두 성질이 동시에 성립할 확률은 1에 수렴한다. 더 작은 집합으로 모두 만날 수 있다면 크기 $s$⁠까지 늘려도 모두 만난다.
]


#hd[18][Encoding the two depths with two letters][두 깊이를 이진 문자열로 부호화하는 방법]
#tr[
Fix a successful sample. Use three-bit codes $0 mapsto 000$⁠, $1 mapsto 010$ and a separator $star mapsto 111$⁠. Encode each record as the reversal of $X_i$⁠, then $star$⁠, then $Y_i$⁠. Concatenate these encoded records. Append the encodings of all binary data words of length $d+2$ without separators. Put
][
두 조건을 만족하는 표본을 고정한다. $0 mapsto 000$⁠, $1 mapsto 010$⁠과 구분자 $star mapsto 111$⁠이라는 세 비트 부호를 쓴다. 각 쌍은 $X_i$⁠를 거꾸로 쓴 뒤 $star$⁠와 $Y_i$⁠를 이어서 부호화한다. 이렇게 만든 블록을 모두 잇는다. 뒤에 길이 $d+2$⁠인 모든 이진 데이터 단어를 구분자 없이 부호화해 붙인다. 이때
]
$ k=3(d+1), quad n=3N(2d+3)+3(d+2)2^(d+2)=Theta(d^2 2^d). $
#sub[Fractional cost at most $24M$][분수 비용의 상한 $24M$]
#tr[
Assign $1/(32d)$ to each separator bit and one to each of the first three bits of each appended word. The two costs are $12M$ each. Any factor of length at most $k$ touches at most $d+2$ codewords. If it meets no separator bit, extend these data symbols arbitrarily to the right to length $d+2$⁠. In the corresponding appended word it starts at one of the first three bits.
][
각 구분자의 세 비트에 각각 $1/(32d)$⁠를, 뒤에 붙인 각 단어의 처음 세 비트에 각각 1을 준다. 두 비용은 각각 $12M$⁠이다. 길이가 $k$ 이하인 부분문자열은 최대 $d+2$⁠개 부호에 걸친다. 구분자에 닿지 않으면 걸친 데이터 기호들을 오른쪽으로 임의로 늘려 길이 $d+2$⁠를 만든다. 뒤에 붙인 해당 단어의 처음 세 비트 중 하나에서 그 부분문자열이 시작한다.
]

#tr[
If it meets a separator bit, extend to $d+2$ whole symbols within that record. There is room since the separator has $d+1$ data symbols on each side. At least $32d$ records have these same symbols around their separator by depth $d+1$⁠. Use the same bit offset in each. This proves fractional feasibility.
][
구분자에 닿으면 그 블록 안에서 온전한 기호 $d+2$⁠개로 늘린다. 구분자 양쪽에 $d+1$⁠개씩 있으므로 가능하다. 깊이 $d+1$⁠의 성질에 따라 적어도 $32d$⁠개 블록에서 같은 기호열이 구분자 둘레에 있다. 같은 비트 위치를 쓰면 분수 조건을 만족한다.
]
#sub[More than $s$ integral marks][정수 표시 수의 하한]
#tr[
Each depth-$d$ bucket gives a length-$k$ word containing $111$⁠, realized by extension to depth $d+1$⁠. Every occurrence aligns to a separator because data ones are isolated. It lies in one record of that bucket. Thus the marked records hit all depth-$d$ buckets, requiring more than $s$ positions even for exact length $k$⁠. The integral cost exceeds $M(log_2 d)/4$⁠. Dividing by $24M$ gives gap greater than $(log_2 d)/96$⁠, proving Theorem 4.
][
깊이 $d$⁠의 묶음마다 $111$⁠을 포함하는 길이 $k$⁠의 단어가 있다. 깊이 $d+1$⁠까지 늘리면 출현을 확인할 수 있다. 데이터의 1은 고립되므로 모든 출현은 구분자와 정렬되고 해당 묶음의 한 블록 안에 있다. 표시한 블록들이 깊이 $d$⁠의 모든 묶음을 만나야 한다. 길이 $k$⁠만 요구해도 $s$⁠개를 넘는 표시가 필요하므로 정수 비용은 $M(log_2 d)/4$⁠보다 크다. $24M$⁠으로 나누면 간극이 $(log_2 d)/96$⁠보다 크다. 정리 4가 성립한다.
]


#hd[19.1][Checks on the algorithm][근사 알고리즘 검산]
#sub[Upper bound][근사 상한]
#tr[
The accompanying Python reference implementation uses only the standard library. It groups tickets at the same position during the second greedy step and then tries removing redundant positions. The analysis uses a word RAM with ordered dictionaries. The code instead uses Python containers. Its running time on experiments is not evidence for a particular exponent in the theoretical bound.
][
함께 제공한 Python 구현은 표준 라이브러리만 쓴다. 두 번째 탐욕법에서 같은 위치의 사본을 묶은 뒤 불필요한 위치를 지워 본다. 계산량 분석은 순서 있는 사전 자료구조를 쓰는 워드 RAM 모형을 따른다. 코드는 Python의 내장 자료구조를 쓴다. 실험 시간에서 이론 상한의 지수를 추정하지 않았다.
]

#tr[
Direct scans checked 1,174,656 position matches for the tree queries. A separate enumeration checked the effect of 63,972 list changes and 18,440 ticket projections. The full solver returned 853 feasible solutions and reported 16 infeasible inputs. Among 850 small inputs checked by exhaustive search, 817 solutions were optimal, 17 cost more than optimum and 16 were infeasible. The pruning step preserved feasibility.
][
트리 질의에서 일치하는 위치 1,174,656건을 원문과 대조했다. 별도 열거로 목록 변경 63,972건과 일부 사본만 남기는 경우 18,440건을 확인했다. 전체 알고리즘은 853개 입력에서 해를 구했고 16개 입력은 불가능하다고 판정했다. 완전탐색으로 비교한 작은 입력 850개 중 817개는 최솟값을 얻었고 17개는 더 비쌌으며 16개는 불가능했다. 중복 위치를 지운 뒤에도 요구 조건을 만족했다.
]

#sub[Duplicate requests][중복 요청]
#tr[
The reference solver retains the first witness of each distinct requested word. On #raw("ababa"), 10,001 requests for the two copies of #raw("aba") and the word #raw("ba") reduce to two. The result matches the deduplicated call including the ordered certificates. An invalid interval after the repetitions is still rejected.
][
검산기는 같은 단어에 대한 첫 요청만 남긴다. #raw("ababa")⁠에서 두 곳에 나오는 #raw("aba")⁠와 #raw("ba")⁠를 총 10,001번 요청하면 두 단어만 남는다. 처음부터 두 단어만 요청했을 때와 순서가 있는 증명 집합 목록까지 일치했다. 반복 요청 뒤의 잘못된 구간도 거부했다.
]
#hd[19.2][Checks on the reductions][하한 구성 검산]
#sub[Initial checks][기존 구성과 대조]
#tr[
We checked 143 binary encodings of set systems with a separate suffix-array scan, 8,000 pairs of endpoint lists for the projection tests, and 947 fractional constraints for short words. On 18 variants of the encoded instances the full solver always produced valid marks. The tests check the reductions on particular inputs. The asymptotic gaps use the arguments in Sections 12 to 18.
][
별도 접미사 배열로 이진 문자열로 옮긴 집합계 143개를 확인했다. 사상 검사에서 양 끝의 선택 목록 8,000쌍과 짧은 단어에 대한 분수 조건 947개를 확인했다. 이진 문자열 사례 18개에 전체 알고리즘을 적용했을 때도 모두 올바른 해를 얻었다. 검산은 개별 입력을 다루며 점근적 하한의 근거는 12절부터 18절까지의 논증이다.
]

#sub[Three prices and sparse marks][세 가지 비용과 적은 수의 표시]
#tr[
The program #raw("check_prices.py") enumerates all 32,412 families of distinct nonempty sets covering a labeled ground set of size one through four. It builds one word per adjacency graph with 17 extra zeros. Across 75 graphs it compared 1,026 nodes with actual occurrences and 524 clique paths with the elements they hit. The 5,380 selected cheap marks replace 26,364 cheap positions in total.
][
#raw("check_prices.py")⁠는 원소가 1개부터 4개까지인 번호 붙은 바탕집합을 덮는 집합족 32,412개를 모두 열거한다. 빈 집합과 중복은 뺀다. 이웃 관계가 같은 경우 문자열을 한 번 만들고 0을 17개 더 붙였다. 그래프 75개에서 정점 1,026개를 실제 출현과 대조하고 완전 부분그래프 524개의 경로가 덮는 원소를 확인했다. 싼 위치 총 26,364개 중 5,380개만 표시했다.
]

#tr[
Comparing 5,902,105 intervals left exactly the $W_i$ uncovered. For each graph, intervals longer than its longest unmarked stretch automatically contain a cheap mark. For every family a subset dynamic program found the exact cost of covering just the $W_i$ to be $L^2 tau$⁠. In 31,680 families a path hit a multi-element set absent from the choices. The full solver passed six additional examples. For $b=1,2$ we checked the fractional construction before padding and computed the padded prices symbolically.
][
구간 5,902,105개를 대조한 결과 $W_i$⁠들만 덮이지 않았다. 그래프마다 표시가 없는 최장 구간보다 긴 부분문자열은 어느 출현에서나 싼 표시를 만난다. 각 집합족에서 $W_i$⁠만 덮는 최솟값을 부분집합 동적 계획법으로 구하니 $L^2 tau$⁠와 일치했다. 31,680개 집합족에는 선택지에 없는 여러 원소를 한꺼번에 덮는 경로도 있었다. 전체 알고리즘으로 별도 예 6개를 검산했다. $b=1,2$⁠에서 0을 덧붙이기 전에 분수 구성을 확인하고 늘어난 길이로 비용을 계산했다.
]
#boxnote[
#tr[
The two gaps apply under different hypotheses. Section 16 uses length-dependent prices. The unit-price construction omits longer factors. Neither lower bound settles the full unit-price problem.
][
16절의 가중 예는 길이에 따라 달라지는 비용을 쓴다. 비용이 모두 1인 예에서는 긴 부분문자열을 제외한다. 비용이 같고 길이 제한이 없는 문제는 여전히 열려 있다.
]]

#hd[20][References][참고 문헌]
#let item(i,body) = block(above:14pt,below:13pt)[#ref(i) #h(0.3em) #body]
#item(1)[D. Kempa and N. Prezza. #url("https://arxiv.org/abs/1710.10964v4")[At the Roots of Dictionary Compression: String Attractors]. STOC, 2018. #url("https://doi.org/10.1145/3188745.3188814")[DOI 10.1145/3188745.3188814].]
#item(2)[D. Kempa, A. Policriti, N. Prezza and E. Rotenberg. #url("https://arxiv.org/pdf/1803.01695#page=11")[String Attractors: Verification and Optimization]. ESA, 2018. #url("https://doi.org/10.4230/LIPIcs.ESA.2018.52")[DOI 10.4230/LIPIcs.ESA.2018.52].]
#item(3)[T. M. Chan, E. Grant, J. Könemann and M. Sharpe. #url("https://doi.org/10.1137/1.9781611973099.125")[Weighted Capacitated, Priority, and Geometric Set Cover via Improved Quasi-Uniform Sampling]. SODA, 2012.]
#item(4)[D. Moshkovitz. #url("https://theoryofcomputing.org/articles/v011a007/v011a007.pdf#page=3")[The Projection Games Conjecture and the NP-Hardness of ln n-Approximating Set-Cover]. Theory of Computing, 11(7), 221–235, 2015. #tr[See Theorem 2.1.][정리 2.1 참조.]]
#item(5)[D. Moshkovitz and R. Raz. #url("https://doi.org/10.1145/1754399.1754402")[Two-Query PCP with Sub-Constant Error]. Journal of the ACM, 57(5), article 29, 2010.]
#item(6)[J. Pach and G. Tardos. #url("https://users.renyi.hu/~pach/publications/EpsilonNetAMS041311.pdf")[Tight Lower Bounds for the Size of Epsilon-Nets]. #url("https://arxiv.org/abs/1012.1240")[arXiv:1012.1240].]

#localnote[#tr[The title links lead to the versions used for comparison or to the publisher. This draft has not been externally reviewed. Its comparison with the cited results does not establish priority.][제목을 누르면 대조한 판본 또는 출판사 페이지가 열린다. 이 초안은 외부 검토를 받지 않았다. 인용한 문헌과의 비교만으로 최초성을 확정할 수 없다.]]

