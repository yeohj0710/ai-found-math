#let ko = sys.inputs.at("lang", default:"en") == "ko"
#let tr(e,k) = if ko { k } else { e }
#let title-e = "Size and depth in bidirectional copying"
#let title-k = "양방향 복사 압축의 문구 수와 참조 깊이"
#set document(title:tr(title-e,title-k),author:"HyeongJun Yeo")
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
#let boxnote(body) = block(width:100%,breakable:false,inset:(x:tr(1.4em,1.4em)),above:1.6em,below:1.6em,body)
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
#let fracpart = math.op("frac")

#titleblock(tr(title-e,title-k),tr[Sharp bounds for worst-case and mean access depth][최대 이동 횟수와 평균 이동 횟수에 따른 최적 차수],tr[22 December 2026][2026년 12월 22일])
#abstract(tr[
A bidirectional macro scheme describes a string by storing single characters and referring to equal substrings on either side. For phrase budgets above an absolute constant we determine, up to absolute factors, the worst-case number of phrases needed to limit the number of copy steps, as a function of the length, the initial budget and the alphabet size. Shibata and Fujie proved bounds of the same form for LZ77 at large depths. We treat copying in both directions and every depth. Our construction converts a reference forest into a permutation on the original positions and shortens routes using first returns. The matching lower bound holds for the mean shortest route even with overlapping choices, reversed matches and periodic rules. A binary word described by at most five phrases can require $Theta(sqrt(n))$ phrases if only one step is allowed. The results concern access by following copies.
][
양방향 복사 압축은 글자를 직접 적거나 같은 내용이 나오는 앞뒤 구간을 가리켜 문자열을 표현한다. 복사 경로의 길이를 제한하면 문구가 얼마나 더 필요할까? 문자열 길이, 원래 문구 수의 상한(문구 예산), 문자 종류 수가 주어졌을 때 모든 깊이에서 최악의 문구 수를 상수 배 안에서 구했다. 문구 예산은 어떤 절대상수 이상이라고 가정한다. LZ77에서 깊이 제한이 클 때의 같은 꼴 결과는 Shibata와 Fujie가 먼저 증명했다. 이 논문은 양방향 복사와 모든 깊이를 다룬다. 상한을 얻기 위해 참조 관계를 원래 위치의 순열로 바꾸고 특정 구간에 처음 돌아오는 시점을 이용해 경로를 줄였다. 여러 규칙이 겹치고 역순 복사와 주기 규칙을 허용해도 최단 경로의 평균에 같은 차수의 하한이 성립한다. 예를 들어 문구 다섯 개로 표현할 수 있는 길이 $n$⁠의 이진 문자열도 한 번만 이동하려면 $Theta(sqrt(n))$⁠개의 문구가 필요할 수 있다.
])
#section(none,tr[Example and scope][예시와 적용 범위])

#tr[
Section 12 constructs a binary rotation word of each length $n>=2$ using at most five phrases. Forcing depth $h$ gives the following orders of growth on that family, with $h$ counting copy steps.
][
12절에서는 길이 $n>=2$⁠마다 문구 다섯 개 이내로 쓸 수 있는 이진 회전 단어를 만든다. 이 단어에서 한 글자를 읽을 때 복사 위치로 이동하는 횟수를 $h$ 이하로 제한하면 필요한 문구 수가 다음과 같이 달라진다.
]

#table(columns:(1fr,1fr),stroke:(x: none,y:0.4pt+ink),inset:6pt,
  table.header([*#tr[Depth limit][깊이 상한]*],[*#tr[Phrases][문구 수]*]),
  [$h=1$],[$Theta(sqrt(n))$],
  [$h=2$],[$Theta(n^(1/3))$],
  [$h=ceil(ln n)$],[$Theta(ln n)$],
  [$h=ceil((ln n)^2)$],[$Theta((ln n)/(ln ln n))$])
#localnote[#tr[
This is a bound for following substring copies. A word-RAM index may compute a symbol by other means. The linear-space random access problem for unrestricted LZ77 remains outside this conclusion.
][
여기서 하한은 같은 부분문자열을 따라가며 글자를 읽는 방식에 적용된다. 다른 연산을 쓰는 색인에는 이 하한을 적용할 수 없다. 일반 LZ77에서 선형 공간으로 빠르게 읽는 문제는 남아 있다.
]]

#tr[
The proof was found by an AI system (GPT-6.3 Astra) working for the author. A second AI system (Claude Opus 5.6) re-derived both theorems step by step, wrote separate test programs and corrected the account of prior work. It checked Section 18 only in outline. No human expert has verified the argument, and there is no formal proof.
][
저자를 위해 작업한 AI(GPT-6.3 Astra)가 증명을 찾았다. 두 번째 AI(Claude Opus 5.6)가 두 정리를 단계마다 다시 유도하고, 별도의 시험 프로그램을 작성하고, 선행 연구에 대한 서술을 바로잡았다. 18절은 큰 흐름만 확인했다. 아직 어떤 전문가도 이 논증을 확인하지 않았고, 형식 증명도 없다.
]

#hd[1][Problem and sharp bounds][문제와 최적 차수]

#tr[
On sites $0,...,n-1$⁠, a phrase either stores one symbol or translates an interval to a different equal occurrence. The source may overlap and may lie on either side. A valid partition has a finite route from each site to a literal. Write $b(T)$ for its minimum phrase count, $b_(h)(T)$ for the minimum when every route uses at most $h$ translations. A singleton may also point elsewhere.
][
위치에 $0$⁠부터 $n-1$⁠까지 번호를 붙인다. 문구 하나에 글자 하나를 적거나, 같은 내용이 나오는 다른 구간의 시작 위치를 적는다. 원본은 어느 쪽에나 있어도 되고 복사 구간과 겹쳐도 된다. 한 글자도 복사할 수 있다. 문구가 원문을 분할하고 모든 위치에서 유한 번 안에 직접 적은 글자에 도달해야 한다. 최소 문구 수를 $b(T)$⁠, 모든 위치에서 이동 횟수를 $h$ 이하로 제한한 최솟값을 $b_(h)(T)$⁠로 쓴다.
]

#block(breakable:false)[
#tr[For $x>=1$⁠, write $L=ln x$⁠. Define][ $x>=1$⁠에서 $L=ln x$⁠로 놓고 다음 함수를 쓴다.]
$ G(x,t)=cases(
infinity & quad t=0,
t x^(1/t) & quad 1<=t<=L,
1+L/(ln(1+t/L)) & quad t>L>0,
1 & quad t>=1 comma x=1.
) $
]
#tr[
Let $2<=sigma<=n$⁠, $B<=n$⁠, $h>=0$ be integers. For alphabet size $sigma$ and budget $B$ put
][
길이 $n$⁠, 문자 종류 수 $2<=sigma<=n$⁠, 문구 예산 $B<=n$⁠, 깊이 $h>=0$⁠은 정수다. 다음과 같이 놓는다.
]
$ K=min{B,floor(n/(log_sigma n))}, quad N=n/K, quad
 q=max{1,log_sigma K}, quad M=N/q. $
#tr[
For LZ-like encodings measured against the number $z$ of LZ77 phrases, Shibata and Fujie #ref(1) proved an upper bound of the same form for $h>=log_2(n/z)$ (Theorem 19) and a matching worst-case lower bound for $h>=log_2 n$ (Theorem 24). The theorem below concerns bidirectional schemes. It covers every depth and includes the alphabet size, and Theorem 2 extends it to the mean depth.
][
LZ 계열 문구 수를 LZ77 문구 수 $z$⁠와 비교하는 문제에서는 Shibata와 Fujie #ref(1)⁠가 먼저 같은 꼴의 상한을 $h>=log_2(n/z)$⁠일 때 증명했다(정리 19). $h>=log_2 n$⁠이면 최악의 경우 하한의 차수도 이 상한과 같다(정리 24). 아래 정리는 양방향 복사를 다룬다. 모든 깊이에서 성립하고 문자 종류 수도 식에 들어간다. 정리 2에서는 평균 깊이로 넓힌다.
]
#boxnote[#tr[#step[Theorem 1.]For $B$ above an absolute constant, uniformly in all parameters,][#step[정리 1.]$B$⁠가 어떤 절대상수 이상이면 모든 매개변수에서 다음 식이 성립한다.]
$ max_(abs(T)=n, b(T)<=B) b_(h)(T)
= Theta(K min{G(N,h+1),G(M,h)}). $]

#tr[
The maximum is over strings using at most $sigma$ symbols. In particular $M>=1$⁠. The second option spends one step to exploit a small alphabet. When $h=0$ every site is literal.
][
최대는 허용된 문자 중 일부만 사용하는 문자열도 포함한다. 정의에서 $M>=1$⁠이다. 두 번째 항은 이동 한 번으로 짧은 단어 사전을 쓰는 경우다. $h=0$⁠이면 모든 글자를 직접 적는다.
]

#hd[2][Scope of the lower bound][하한의 적용 범위]

#tr[
A relaxed description costs one per literal site and one per allowed copy between two equal intervals. Intervals need not partition the text. One may use a copy in either direction and choose a different rule at each step. Require a route to some stored site from every position. Charge the uniform mean of the shortest route lengths, with zero for a stored site.
][
직접 적은 글자 한 곳과 같은 내용의 두 구간을 잇는 복사 규칙 하나에 각각 비용 1을 매긴다. 구간끼리 겹쳐도 된다. 각 위치에서 원하는 규칙을 그때그때 고르고 어느 방향으로도 따라갈 수 있다. 모든 위치에서 직접 적은 글자에 도달할 수 있어야 한다. 위치별 최단 이동 횟수의 산술평균을 잰다. 직접 적은 위치에서는 이동 횟수가 0이다.
]

#tr[
Such a description is a substring equation system in the sense of Shibata and Bannai #ref(8), with route lengths added. They proved that a bidirectional scheme needs at most four times as many phrases as the smallest such system. Without a depth limit the relaxation therefore saves at most a constant factor.
][
이 방식은 Shibata와 Bannai #ref(8)⁠의 부분문자열 등식 모음(substring equation system)에 이동 횟수를 더한 것이다. 이들은 가장 작은 등식 모음 크기의 네 배 이하인 문구로 양방향 복사 방식을 만들 수 있음을 증명했다. 따라서 깊이 제한이 없으면 이렇게 조건을 풀어도 상수배까지만 줄어든다.
]

#tr[
#step[Theorem 2.]The order in Theorem 1 is unchanged if the output is a relaxed description of mean cost in steps at most $h$⁠. We can also allow reversed matches and the following periodic rules, at unit cost each. The input budget still refers to ordinary unrestricted bidirectional schemes.
][
#step[정리 2.]출력에 이 방식을 허용하고 평균 이동 횟수만 $h$ 이하로 제한해도 정리 1의 차수는 그대로다. 거꾸로 읽으면 일치하는 두 구간을 잇거나 다음 주기 규칙을 한 번에 쓰는 것도 허용한다. 원래 문구 예산은 일반 양방향 복사 방식으로 잰다.
]

#boxnote[#tr[
An interval of length $l$ and period $p<=l$ can point from offset $i$ to offset $(i mod p) mod d$ in an equal copy of its length-$p$ prefix. Here $d$ is the positive distance between the two starts. If there is no overlap of the prefixes, the last reduction does nothing. A constant run may be given as one literal run.
][
길이 $l$⁠인 구간에 주기 $p<=l$⁠가 있고 처음 $p$⁠개 글자와 같은 구간이 다른 곳에 있다고 하자. 두 시작점의 거리를 $d>0$⁠으로 놓는다. 새 규칙은 원래 구간의 상대 위치 $i$⁠에서 복사 원본의 상대 위치 $(i mod p) mod d$⁠로 옮긴다. 두 접두 구간이 겹치지 않으면 두 번째 나머지 연산은 값을 바꾸지 않는다. 한 글자가 계속되는 구간은 한 문구에 직접 적을 수 있다.
]]

#tr[
For the last convention we prove the lower bound on words whose constant runs have bounded length. The rules may be preselected with full knowledge of the string. No charge is made for finding a best route. This generosity separates a limitation of copy rules from implementation costs.
][
하한에 쓸 문자열에서는 같은 글자가 연달아 나오는 길이에 상수 상한이 있다. 원문을 전부 알고 규칙을 골라도 된다. 가장 짧은 경로를 찾는 계산은 비용에서 뺐다. 따라서 규칙을 찾는 방법을 개선해도 이 하한은 남는다.
]

#hd[3][A permutation on the original positions][원래 위치에서 작동하는 순열]

#tr[
#step[Lemma 3.]Given a valid scheme with $c$ copies and $s$ literals, there is a permutation $T$ of the positions with $O(c+s)$ translation pieces. Each cycle consists of equal symbols and has one marked site. Here and below $T$ denotes the permutation when the text is called $w$⁠.
][
#step[보조정리 3.]유효한 문구 분할에 복사 문구가 $c$⁠개, 글자를 적은 문구가 $s$⁠개 있으면 전체 위치의 순열 $T$⁠를 만들 수 있다. 이 순열은 $O(c+s)$⁠개 구간에서 각각 일정한 거리만큼 이동한다. 각 순환은 같은 글자만 지나고 표시한 위치를 하나씩 포함한다. 이하에서 원문은 $w$⁠, 순열은 $T$⁠로 쓴다.
]

#tr[
Shibata and Bannai #ref(8), Section 6, already turn copy relations into a permutation with few translation pieces, by composing transpositions. The contour below is a different construction.
][
복사 관계를 조각이 적은 순열로 바꾸는 방법은 Shibata와 Bannai #ref(8)⁠의 6절에 먼저 나온다. 그 논문은 두 위치를 맞바꾸는 순열을 합성한다. 여기서는 아래의 트리 순회로 만든다.
]

#sub[Contour of the reference forest][참조 트리의 순회]

#tr[
Every nonliteral points to its parent. Order children by their copy phrase. Visit a vertex on entry $E(v)=v$⁠, visit its child subtrees in order, then leave at $X(v)=n+v$⁠. Close the walk at each root. Even an isolated root contributes two events.
][
각 복사 위치의 부모는 그 위치가 가리키는 원본 위치다. 자식은 복사 문구 순으로 정렬한다. 정점에 들어갈 때 $E(v)=v$⁠를 방문하고 자식들의 부분 트리를 차례로 순회한다. 나올 때는 $X(v)=n+v$⁠를 방문한다. 뿌리에서 순환을 닫는다. 자식이 없는 뿌리에도 방문 기록이 두 개 생긴다.
]

#tr[
Sweep the parent position $v$⁠. A source interval containing $v$ contributes a child $v+Delta_j$ for copy $j$⁠. Insert sentinels around the ordered list of active copies. Each consecutive pair $(a,b)$ specifies the successor of $X(v+Delta_a)$ as $E(v+Delta_b)$⁠, replacing the former by $E(v)$ at the left sentinel and the latter by $X(v)$ at the right sentinel.
][
부모 위치 $v$⁠를 왼쪽부터 훑는다. 문구 $j$⁠의 원본 구간이 $v$⁠를 포함하면 자식 $v+Delta_j$⁠가 생긴다. 현재 문구 목록의 양 끝에 가상 원소를 둔다. 이웃한 두 원소 $(a,b)$⁠는 $X(v+Delta_a)$ 다음에 $E(v+Delta_b)$⁠를 방문한다는 뜻이다. 왼쪽 가상 원소는 앞 항을 $E(v)$⁠로, 오른쪽 가상 원소는 뒤 항을 $X(v)$⁠로 바꾼다.
]

#boxnote[#tr[
A consecutive pair gives a translation throughout its lifetime. There is one pair initially. Each insertion creates two, each deletion one. With root exits, at most $1+3c+s$ pieces suffice on the $2n$ events. This uses only validity, including when sources overlap their copies.
][
한 쌍이 이웃한 동안 두 방문 위치의 차이는 일정하다. 처음에는 한 쌍이고 삽입 때 두 쌍, 삭제 때 한 쌍이 새로 생긴다. 뿌리에서 나오는 이동까지 합쳐도 $2n$⁠개 방문 위치에 구간은 $1+3c+s$⁠개면 충분하다. 복사와 원본이 겹쳐도 이 계산은 같다.
]]

#hd[4][First returns and neighborhoods][첫 귀환과 표시 주변 구간]

#tr[
#step[Lemma 4.]Let $U$ be a union of $u$ intervals. From a point of $U$⁠, follow a permutation with $k$ translation pieces to its next visit to $U$⁠. This first return is a permutation on $U$ with $O(k+u)$ translation pieces in the original coordinates.
][
#step[보조정리 4.]구간 $u$⁠개의 합집합을 $U$⁠라 하자. $U$⁠에서 출발해 구간 $k$⁠개로 나타낸 순열을 따라가다가 처음으로 $U$⁠에 다시 들어갈 때 멈춘다. 이 첫 귀환은 $U$⁠의 순열이다. 원래 좌표에서 구간 $O(k+u)$⁠개로 나타낼 수 있다.
]

#tr[
Indeed, delete other sites from the cyclic lists. Trace two neighboring sites inside a component of $U$ until both return. A failure of adjacency requires a first encounter with a translation cut, or a pair with unequal membership in $U$ after a step. In the former case the left site just before the step identifies its starting point by the last visit to $U$⁠, inclusive. In the latter use the left site after the step and the strictly previous visit. Each of the $k-1$ cuts or at most $2u$ membership changes is thus charged at most once within its type.
][
순환 목록에서 $U$ 밖의 위치만 지우면 순열이 남는다. $U$⁠의 한 구간에서 이웃한 두 위치를 따라간다. 나란히 돌아오지 못하려면 처음으로 서로 다른 이동 구간에 걸리거나, 이동 직후 한쪽만 $U$⁠에 들어가야 한다. 첫 경우 이동 직전 왼쪽 위치에서 현재를 포함한 마지막 $U$ 방문을 찾으면 출발점이 정해진다. 둘째 경우에는 이동 직후 왼쪽 위치에서 현재를 제외한 직전 방문을 찾는다. 따라서 이동 경계 $k-1$⁠곳과 소속이 바뀌는 최대 $2u$⁠곳에 유형별로 한 번씩만 배정한다.
]

#tr[
Apply this to the entry half of the contour. Each root entry is marked. This proves Lemma 3. Let $D$ contain all piece starts and marks, with optional extra sites. Set $k=abs(D)$ and
][
순회에서 들어갈 때의 위치만 남기고 각 뿌리에 표시하면 보조정리 3을 얻는다. 구간 시작점과 표시한 위치를 모두 $D$⁠에 넣는다. 필요한 점을 더 넣어도 된다. $k=abs(D)$⁠로 놓는다.
]
$ A(r) = {x : min_(y in D) abs(x-y)<r}. $
#boxnote[#tr[
*Direct move.* Any interval of length at most $r$ outside $A(r)$ can translate into $A(r)$⁠. Iterate until its first encounter with $D$⁠. Before that, each step translates the whole interval. A mark must eventually be visited.
][
*한 번에 옮기기.* $A(r)$ 밖의 길이 $r$ 이하 구간은 $A(r)$ 안으로 한 번에 옮길 수 있다. $D$⁠를 처음 만날 때까지 순열을 따른다. 그전에는 매번 구간 전체가 같은 만큼 움직인다. 각 순환에 표시가 있으므로 반드시 멈춘다.
]]

#hd[5][One layer with few phrases][한 단계의 문구 수 절감]

#tr[
#step[Lemma 5.]Let $d>r>=1$ and $a=ceil(d/r)$⁠. The sites in $A(d) without A(r)$ can be partitioned into $O(k)$ copies leading to $A(r)$ in at most $4a+2$ steps. In comparison, direct moves take one step and $O(k a)$ copies.
][
#step[보조정리 5.]$d>r>=1$⁠이고 $a=ceil(d/r)$⁠라고 하자. $A(d) without A(r)$⁠를 복사 문구 $O(k)$⁠개로 분할하면 최대 $4a+2$⁠번 만에 $A(r)$⁠에 도달하게 할 수 있다. 한 번에 옮기려면 길이 $r$⁠씩 잘라 $O(k a)$⁠개를 쓰면 된다.
]

#tr[
Let $P$ be the first return on $A(d)$⁠. Refine its domains at the ends of $A(r)$ and split any long piece into lengths at most $d$⁠. There are $O(k)$ pieces by Lemma 4 and $abs(A(d))<=2k d$⁠. Keep the image of each piece as one interval. Every cycle visits $A(r)$⁠.
][
$A(d)$⁠에 처음 귀환하는 순열을 $P$⁠라 한다. 이동 전 구간을 $A(r)$⁠의 경계에서 자르고 긴 구간은 길이 $d$ 이하로 나눈다. 보조정리 4와 $abs(A(d))<=2k d$⁠에 따라 구간 수는 $O(k)$⁠다. 각 구간의 상은 연속이다. 모든 순환이 $A(r)$⁠를 지난다.
]

#sub[Exits and periodic ends][출구와 반복되는 양 끝]

#tr[
In each piece $I$ outside $A(r)$ handle the first and last $r$ sites by direct moves, splitting any overlap. Consider the longest prefix with a period $1<=p<=r$ and likewise the longest suffix. A period means that sites $p$ apart agree wherever both belong to the fragment.
][
$A(r)$ 밖의 각 구간 $I$⁠에서 처음과 끝의 $r$⁠개 위치를 한 번에 옮긴다. 서로 겹치면 나눈다. 이어서 주기 $1<=p<=r$⁠가 있는 가장 긴 접두부와 접미부를 각각 찾는다. 주기가 $p$⁠라는 말은 해당 부분 안에서 $p$⁠만큼 떨어진 글자끼리 같다는 뜻이다.
]

#tr[
On the remaining prefix sites move left by $p floor(r/p)$⁠, using its chosen period. On the remaining suffix sites move right using the suffix period. Give the prefix priority on their overlap. Each move stays in the periodic portion, preserves the letter and advances by more than $r/2$ toward its end. A suffix-only site moving right cannot enter the prefix. Thus at most $2a+1$ steps suffice here, including the final exit.
][
접두부에서 아직 처리하지 않은 위치는 왼쪽으로 $p floor(r/p)$⁠만큼 옮긴다. 접미부에서는 그쪽 주기로 계산해 오른쪽으로 옮긴다. 겹치면 접두부를 우선한다. 매번 반복 부분 안에 머물며 글자가 같고 끝까지 거리가 $r/2$⁠보다 많이 줄어든다. 접미부만 속한 위치에서 오른쪽으로 가면 접두부에 들어가지 않는다. 마지막 이동까지 $2a+1$⁠번이면 충분하다.
]

#localnote[#tr[
Call the target, exits and periodic portions handled. Remaining sites will use $P$ except where we insert direct moves.
][
목표와 출구, 반복 부분은 처리한 위치로 표시한다. 나머지에서는 다음 절에서 추가하는 지름길을 제외하고 $P$⁠를 따른다.
]]

#hd[6][Why a close return forces a period][가까이 돌아오는 경로와 주기]

#tr[
Consider consecutive unhandled visits $x_0,...,x_m$ under $P$⁠. If two are at distance at most $r$⁠, reindex that subpath as
][
아직 처리하지 않은 위치가 순열 $P$⁠를 따라 $x_0,...,x_m$ 순으로 이어진다고 하자. 둘 사이의 거리가 $r$ 이하라면 그 부분만 뽑아 다음처럼 다시 쓸 수 있다.
]
$ y_0,y_1,...,y_s, quad y_s=y_0+p, quad 0<abs(p)<=r. $
#tr[
The zero case would give a cycle avoiding the target. Suppose $p>0$⁠. Write $R_i$ for the distance from $y_i$ to the last site of its domain piece. Take $j$ minimizing $R_i$ over $0<=i<s$⁠. All these distances are at least $r$ by the exits.
][
거리가 0이면 목표를 지나지 않는 순환이 생긴다. $p>0$⁠인 경우부터 본다. $y_i$⁠에서 이 위치가 속한 이동 구간의 마지막 위치까지 거리를 $R_i$⁠라 한다. $0<=i<s$ 중 $R_i$⁠가 가장 작은 첨자 $j$⁠를 택한다. 양 끝을 출구로 두었으므로 이 거리는 모두 $r$ 이상이다.
]

#boxnote[#tr[
For every integer $0<=t<=R_j-p$⁠,
][
모든 정수 $0<=t<=R_j-p$⁠에서 다음 등식이 성립한다.
]
$ P^s (y_j + t) = y_j + t+p. $]

#tr[
Follow $y_j,...,y_(s-1)$ with shift $t$⁠. The next point is $y_0+p+t$⁠. Continue on $y_0,...,y_(j-1)$ with shift $p+t$⁠. Both shifts are nonnegative and at most $R_j$⁠, so all steps use exactly the stated translations. This proves the identity including $j=0$⁠.
][
$y_j$⁠부터 $y_(s-1)$⁠까지는 오른쪽으로 $t$⁠만큼 옮긴 경로를 따른다. 다음 위치는 $y_0+p+t$⁠다. 이어서 $y_0$⁠부터 $y_(j-1)$⁠까지는 $p+t$⁠만큼 옮긴 경로를 따른다. 두 이동량 모두 0 이상 $R_j$ 이하라서 매번 원래 구간의 이동 규칙을 그대로 쓴다. $j=0$⁠이면 두 번째 경로는 비어 있다.
]

#tr[
Each step preserves the symbol. Hence the entire suffix starting at $y_j$ has period $p$⁠, and $y_j$ was handled already. If $p<0$⁠, minimize the slack to the left instead to obtain a periodic prefix. Both cases contradict the assumed gap.
][
순열을 따라가면 글자가 바뀌지 않는다. 따라서 $y_j$⁠에서 시작하는 접미부 전체의 주기가 $p$⁠다. 그러면 $y_j$⁠는 이미 처리한 위치다. $p<0$⁠이면 왼쪽 끝까지 거리가 최소인 위치를 써서 같은 방식으로 반복되는 접두부를 얻는다. 두 경우 모두 가정에 어긋난다.
]

#hd[7][Packing the remaining shortcuts][남은 지름길의 개수]

#tr[
While some cycle contains $2a+1$ consecutive unhandled visits, let $x$ be their middle site. Mark the whole radius-$r$ interval about $x$ as handled. It lies within one domain piece outside the target. Fill previously unhandled sites there by restricting at most three direct moves on the interval. Record the $a+1$ witnesses $x,P(x),...,P^(a)(x)$ as they were before inserting the shortcut.
][
한 순환에 처리하지 않은 방문이 $2a+1$⁠개 이어지면 그 가운데 위치 $x$⁠를 고른다. $x$⁠에서 거리 $r$ 이내인 구간 전체를 처리했다고 표시한다. 이 구간은 목표 밖의 한 이동 구간에 들어간다. 최대 세 개의 직접 이동을 만들고 아직 처리하지 않은 곳에만 적용한다. 추가 직전의 $x,P(x),...,P^(a)(x)$⁠를 증거 위치 $a+1$⁠개로 기록한다.
]

#sub[Separation across choices][서로 다른 선택 사이의 거리]

#tr[
Within one choice the distances exceed $r$ by Section 6. Suppose a later center $x$ and earlier center $y$ satisfy $abs(P^(i)(x)-P^(j)(y))<=r$ for $0<=i,j<=a$⁠. Pull both positions back $j$ times.
][
한 번에 기록한 위치끼리는 6절에 따라 거리가 $r$⁠보다 크다. 나중에 고른 $x$⁠와 먼저 고른 $y$⁠에서 $0<=i,j<=a$⁠인 두 위치가 $abs(P^(i)(x)-P^(j)(y))<=r$⁠를 만족한다고 가정하자. 양쪽 모두 $j$⁠번 거슬러 올라간다.
]

#tr[
At each backward step the predecessor on the $x$ path lies in the chosen gap, at distance at least $r$ from both ends of its piece. Its image has the same buffer in the image interval. The other point therefore has its unique predecessor under the same translation. Distance is preserved. Thus $P^(i-j)(x)$ is within $r$ of $y$⁠. That site was already handled, a contradiction. Both halves of the gap are essential.
][
거꾸로 한 걸음 갈 때마다 $x$ 쪽의 직전 위치는 선택한 경로 안에 있고 이동 구간 양 끝에서 $r$ 이상 떨어져 있다. 그 상도 상 구간 안에서 같은 여유가 있다. 따라서 반대쪽 위치의 유일한 직전 위치도 같은 이동 규칙으로 찾는다. 거리가 그대로여서 $P^(i-j)(x)$⁠가 $y$⁠에서 거리 $r$ 이내에 들어간다. 이미 처리한 위치이므로 모순이다. 이때 가운데의 양쪽 경로를 모두 쓴다.
]

#boxnote[#tr[
The $k$ neighborhoods of length at most $2d$ hold $O(k a)$ witnesses, so there are $O(k)$ choices. Splitting at all rule endpoints gives $O(k)$ phrases, even with overlaps. At most $2a$ ordinary steps now precede a handled site. This proves Lemma 5.
][
길이 $2d$ 이하인 주변 구간 $k$⁠개에 증거 위치는 $O(k a)$⁠개만 들어간다. 따라서 선택은 $O(k)$⁠번이다. 겹쳐도 모든 규칙의 양 끝에서 자르면 문구 수는 $O(k)$⁠다. 이제 $P$⁠를 최대 $2a$⁠번 따르면 처리한 곳에 닿는다. 보조정리 5가 성립한다.
]]

#hd[8][The alphabet and the last step][문자 종류와 마지막 이동]

#tr[
We can start with $O(K)$ ordinary phrases. If $B=K$ use the input. Otherwise divide into chunks of length $s=max{1,floor((log_sigma n)/4)}$⁠, with a possible shorter last chunk. For $s=1$ use literals. For $s>1$ spell one occurrence of each type literally and point other chunks there. This costs $O(n/s+s sigma^s)=O(K)$⁠. Lemma 3 now gives $O(K)$ cuts and marks.
][
처음에 필요한 문구는 $O(K)$⁠개다. $B=K$⁠이면 입력을 쓴다. 그렇지 않으면 길이 $s=max{1,floor((log_sigma n)/4)}$⁠씩 나눈다. 마지막은 짧아도 된다. $s=1$⁠이면 모두 직접 적는다. $s>1$⁠이면 종류마다 한 번만 직접 적고 나머지는 그곳을 가리킨다. 비용은 $O(n/s+s sigma^s)=O(K)$⁠다. 보조정리 3으로 경계와 표시를 $O(K)$⁠개 얻는다.
]

#tr[
Add a grid of step $d_0=ceil(N)$ starting at zero to $D$⁠, so $A(d_0)$ is the entire text. We will stop at an inner neighborhood $A(w)$⁠, possibly with $w$ larger than one. Use one of the following two endings.
][
$D$⁠에 0부터 $d_0=ceil(N)$ 간격으로 위치를 추가한다. 그러면 $A(d_0)$⁠는 원문 전체다. 안쪽으로 들어가다 $A(w)$⁠에서 멈춘다. $w$⁠가 1보다 커도 된다. 마무리는 두 방법 중 하나를 쓴다.
]

#sub[No extra step][추가 이동이 없는 경우]

#tr[
Store every remaining site. Set $u=1$⁠, $t=h+1$⁠, $X=N$⁠. The cost is $O(K ceil(w/u))$⁠.
][
남은 위치의 글자를 모두 적는다. $u=1$⁠, $t=h+1$⁠, $X=N$⁠으로 둔다. 비용은 $O(K ceil(w/u))$⁠다.
]

#sub[One extra step for a short dictionary][짧은 단어 사전에 한 번 더 이동하는 경우]

#tr[
For $h>=1$⁠, set $u=max{1,floor(q/4)}$⁠, $t=h$⁠, $X=M$⁠. Within each component of $A(w)$ cut chunks of length at most $u$⁠, with only the last possibly shorter. Use one literal representative per distinct chunk as above. For $u>1$⁠, all representatives together use at most
][
$h>=1$⁠이면 $u=max{1,floor(q/4)}$⁠, $t=h$⁠, $X=M$⁠으로 둔다. $A(w)$⁠의 각 구간을 길이 $u$⁠씩 자르고 남은 부분도 한 조각으로 둔다. 종류마다 한 조각을 직접 적는다. $u>1$⁠이면 직접 적는 위치 수는 다음 상한을 따른다.
]
$ sum_(j=1)^u j sigma^j <= 2u sigma^u = O(K). $
#tr[
For $u=1$ simply store the sites. In both cases the ending costs $O(K ceil(w/u))$⁠. We still have $t-1$ steps to reach this neighborhood, with $d_0/u=O(X)$⁠.
][
$u=1$⁠이면 각 위치를 직접 적는다. 두 방식 모두 마무리 비용은 $O(K ceil(w/u))$⁠다. 여기까지 오는 데 $t-1$⁠번 이동할 수 있고 $d_0/u=O(X)$⁠다.
]

#hd[9][Choosing the radii][단계별 반지름]

#tr[
Write $L=ln X$ and $Y=ceil(d_0/u)<=16X+1$⁠. We show a cost of $O(K G(X,t))$ for either ending. All radii are integers. Skip any radius at least as large as the current one.
][
$L=ln X$⁠, $Y=ceil(d_0/u)<=16X+1$⁠로 쓴다. 어느 마무리를 쓰든 비용 $O(K G(X,t))$⁠로 충분함을 보인다. 반지름은 정수로 잡고 현재보다 작아지지 않는 단계는 건너뛴다.
]

#sub[Short routes][이동 횟수가 적을 때]

#tr[
For $t<=L$⁠, let $a=max{2,ceil(Y^(1/t))}$⁠. Starting at $d_0$⁠, use direct moves to radii $u a^j$ for $j=t-1,...,1$ in decreasing order. The list is empty for $t=1$⁠. Each ratio is at most $a$ since $d_0<=u a^t$⁠. The final radius is at most $u a$⁠. Thus at most $t-1$ moves and $O(K t X^(1/t))$ phrases suffice, including the ending.
][
$t<=L$⁠이면 $a=max{2,ceil(Y^(1/t))}$⁠로 둔다. $d_0$⁠부터 시작해 $j=t-1,...,1$ 순서로 반지름 $u a^j$⁠까지 한 번씩 옮긴다. $t=1$⁠이면 바로 마무리한다. $d_0<=u a^t$⁠이므로 이웃한 반지름의 비는 최대 $a$⁠이고 마지막 반지름은 $u a$ 이하다. 따라서 마무리 전 이동은 $t-1$⁠번 이하이고 마무리를 포함한 문구 수는 $O(K t X^(1/t))$⁠다.
]

#tr[
For $L<t<=200(1+L)$ run the same construction with $max{1,ceil(L)}$ in place of $t$⁠. Its cost is $O(K(1+L))$⁠, as required in this range.
][
$L<t<=200(1+L)$⁠이면 $t$ 대신 $max{1,ceil(L)}$⁠을 써서 같은 방법을 적용한다. 이 구간에서는 비용 $O(K(1+L))$⁠이면 충분하다.
]

#sub[Long routes][이동 횟수가 많을 때]

#tr[
Otherwise set
][
나머지 경우에는 다음 값을 쓴다.
]
$ a=floor((t-1)/(40(1+L))), quad j=ceil((ln Y)/(ln a)). $
#tr[
Now $a>=4$⁠, $j<=6(1+L)$⁠. Use Lemma 5 at radii $u a^(j-1),...,u$⁠, an empty list if $j=0$⁠. The number of steps before the ending is at most $(4a+2)j<=t-1$⁠. Since $ln a$ is comparable to $ln(1+t/(1+L))$⁠, the cost $O(K(1+j))$ is $O(K G(X,t))$⁠, also when $L<=1$ and $j$ is bounded. Taking the better ending proves the upper bound.
][
$a>=4$⁠, $j<=6(1+L)$⁠이다. $u a^(j-1),...,u$ 순으로 보조정리 5를 쓴다. $j=0$⁠이면 바로 마무리한다. 마무리 전 이동은 최대 $(4a+2)j<=t-1$⁠번이다. $ln a$⁠와 $ln(1+t/(1+L))$⁠이 상수 배 안에서 같으므로 비용 $O(K(1+j))$⁠는 $O(K G(X,t))$⁠다. $L<=1$⁠이면 $j$⁠가 상수 이하다. 두 마무리 중 더 싼 쪽을 택하면 상한이 성립한다.
]

#hd[10][Short paths along ordered sites][일렬로 놓인 위치의 경로 비용]

#tr[
#step[Lemma 6.]Arrange $s$ sites on disjoint integer lines of lengths $l_i$⁠. Assign each site a positive integer depth. Its charge is at least the distance on its own line to the nearest strictly shallower site or to either exterior neighbor of the line, whichever is least. Write $W$ for total charge, $W_1$ for charge at depth one and $H$ for mean depth. For $a>0$ set
][
#step[보조정리 6.]길이가 $l_i$⁠인 여러 줄에 총 $s$⁠개 위치를 한 칸 간격으로 놓고 양의 정수 깊이를 준다. 같은 줄에서 깊이가 더 작은 위치들과 줄 양 끝 바로 바깥의 두 위치 중 가장 가까운 곳까지 거리를 구한다. 각 위치에 이 거리 이상을 비용으로 매긴다. 총비용을 $W$⁠, 깊이 1의 비용 합을 $W_1$⁠, 평균 깊이를 $H$⁠라 하자. $a>0$⁠에서 다음 함수를 쓴다.
]
$ f(a)=ln(1+a)+a ln(1+1/a)+min{1,a} ln 2, quad f(0)=0. $
#tr[With the middle term involving $H-1$ taken as zero for $H=1$⁠,][ $H=1$⁠이면 $H-1$⁠이 곱해진 항은 0으로 본다.]
$ (sum_i l_i ln l_i)/s
 &<= f(2W_1/s)+(H-1) f((2(W-W_1))/(s(H-1))) \
 &<= H f((2W)/(s H)). $
#sub[Simultaneous splits][같은 깊이의 위치를 한꺼번에 나누기]

#tr[
Reveal sites in order of increasing depth, one layer per round, even when a round reveals nothing in a particular gap. Each unrevealed gap splits into ordered children consisting of the new singleton sites and the nonempty remaining runs. Stop at a revealed singleton. An unrevealed singleton continues.
][
깊이가 작은 순서로 한 층씩 위치를 공개한다. 어떤 빈 구간에서는 한 번에 아무것도 공개하지 않을 수도 있다. 빈 구간에서 새로 공개한 각 위치와 나머지 비지 않은 연속 구간들을 순서대로 자식으로 둔다. 한 칸이어도 공개하기 전에는 계속하고 공개한 뒤에는 멈춘다.
]

#tr[
Number children consecutively and subtract a median index weighted by child sizes. The sum of absolute offsets over sites equals the sum, over child boundaries, of the smaller side size. Indeed a boundary contributes exactly the sites on the side away from the median.
][
자식에 차례로 번호를 붙이고 크기를 가중치로 삼은 중앙값을 뺀다. 각 위치에서 이 차이의 절댓값을 더한 값은 자식 사이 경계마다 양쪽 중 작은 쪽의 크기를 합한 값과 같다. 경계를 넘는 위치는 중앙값 반대쪽에 있는 위치들이기 때문이다.
]

#boxnote[#tr[
Each boundary touches a new singleton. Its smaller side has at most that site's distance to the nearer outside neighbor of the gap. This is a lower bound on its charge. At most two boundaries use each singleton.
][
모든 경계는 새로 공개한 위치에 닿는다. 작은 쪽의 크기는 그 위치에서 빈 구간 바로 바깥까지의 짧은 거리 이하이고 이 거리는 해당 위치의 비용 이하다. 한 위치에 배정하는 경계는 최대 두 개다.
]]

#hd[11][An entropy bound for the mean depth][평균 깊이에 대한 엔트로피 부등식]

#tr[
A signed integer of mean absolute value $a$ has entropy at most $f(a)$ in natural units. Compare its absolute value to the geometric law of mean $a$ on nonnegative integers by nonnegativity of relative entropy. The sign adds at most $min{1,a} ln 2$ since only nonzero values need a sign. The function $f$ is increasing and concave.
][
정수 확률변수의 절댓값 평균이 $a$⁠이면 자연로그로 잰 엔트로피는 $f(a)$ 이하다. 상대 엔트로피가 음이 아님을 이용해 절댓값 분포를 평균 $a$⁠인 0 이상 정수 위의 기하분포와 비교한다. 부호는 0이 아닐 때만 필요하므로 최대 $min{1,a} ln 2$⁠를 더한다. 함수 $f$⁠는 증가하고 오목하다.
]

#tr[
Choose a uniform site and condition on its line. At each visited gap the signed offset identifies the child, including whether to stop. The expected drop in log size equals the child entropy. The drops telescope to the left side of Lemma 6. The total visit probability over gaps equals $H$⁠, of which one belongs to the first round. Section 10 bounds the probability-weighted sum of mean absolute offsets by $2W/s$⁠, with $2W_1/s$ for the first round.
][
위치를 균등하게 고르고 어느 줄인지는 알려 준다. 방문한 빈 구간마다 중앙값에서 떨어진 정도를 부호까지 알면 자식과 종료 여부가 정해진다. 구간 크기의 로그가 줄어드는 양의 기댓값은 자식을 고르는 엔트로피다. 이를 합하면 보조정리 6의 왼쪽이 된다. 모든 구간의 방문 확률을 더하면 $H$⁠이고 그중 첫 단계가 1이다. 10절에 따라 방문 확률로 가중한 절댓값 평균의 합은 $2W/s$ 이하이고 첫 단계에서는 $2W_1/s$ 이하다.
]

#tr[
Apply concavity separately and then jointly. This proves the lemma. The expression $t f(A/t)$ is nondecreasing in $t>0$ by concavity and $f(0)=0$⁠.
][
첫 단계와 나머지에 따로 오목성을 적용한 뒤 한꺼번에 적용하면 보조정리를 얻는다. 오목성과 $f(0)=0$⁠에서 $t f(A/t)$⁠는 $t>0$⁠에서 감소하지 않는다.
]

#sub[Inversion][역산]

#block(breakable:false)[
#tr[
If $y<= f(a)$ and $y>=1$⁠, then $a>=c exp(y)$ for an absolute $c>0$⁠, since $f(a)<=ln(1+a)+1+ln 2$ and $a$ is bounded away from zero. For $0<y<=1$⁠,
][
먼저 $1<=y<=f(a)$⁠라고 하자. 이때 $a$⁠는 0에서 일정 거리 이상 떨어져 있다. 따라서 $f(a)<=ln(1+a)+1+ln 2$⁠를 이용하면 어떤 절대상수 $c>0$⁠에 대해 $a>=c exp(y)$⁠를 얻는다. 한편 $0<y<=1$⁠이고 $y<=f(a)$⁠이면 다음 부등식이 성립한다.
]
$ a >= c y/(ln(1+1/y)). $
]
#tr[
Indeed put $v=ln(1+1/y)>=ln 2$⁠. For a sufficiently small absolute $c$⁠, the following bound holds uniformly in $v$⁠.
][
$v=ln(1+1/y)>=ln 2$⁠로 놓자. 절대상수 $c$⁠를 충분히 작게 택하면 모든 $v$⁠에서 다음 부등식이 성립한다.
]
$ f(c y/v)<= (c y/v)(1+ln 2+v+ln(1+v/c))<y. $

#hd[12][A five-phrase word][문구 다섯 개로 쓰는 회전 단어]

#tr[
Let $alpha=(sqrt(5)-1)/2$⁠. For length $l>=2$ take the phases and bits
][
$alpha=(sqrt(5)-1)/2$⁠로 두고 길이 $l>=2$⁠에서 다음 위상과 글자를 쓴다.
]
$ theta_i=fracpart(i alpha), quad
 w_i=floor((i+1)alpha)-floor(i alpha), quad 0<=i<l. $
#boxnote[#tr[
#step[Lemma 7.]This word has $b(w)<=5$⁠. The successor in circular order of phase has at most three translation pieces on the index line. In fact an adjacent phase pair $i arrow.r j$ remains adjacent as $i+1 arrow.r j+1$ for $i<l-1$⁠, except possibly when $j=l-1$ or the shifted gap receives phase zero. Shifting the circle by $alpha$ removes index zero and adds index $l$⁠, so these exceptions give at most two cuts.
][
#step[보조정리 7.]이 단어는 $b(w)<=5$⁠를 만족한다. 위상을 원 위에 놓고 다음 위상으로 가는 순열을 원래 위치 순으로 쓰면 이동 구간은 최대 세 개다. 위상 순서에서 $i arrow.r j$⁠가 이웃하고 $i<l-1$⁠이면 보통 $i+1 arrow.r j+1$⁠도 이웃한다. 원 전체를 $alpha$⁠만큼 돌리면 첨자 0이 빠지고 $l$⁠이 생긴다. 따라서 $j=l-1$⁠이거나 돌린 틈에 위상 0이 들어가는 두 경우에만 이동 구간을 나눠야 한다.
]]

#tr[
The two symbols occupy arcs divided by $0$ and $1-alpha$⁠. Replace their two crossing edges by literals. The edge into zero starts a piece since its image is zero. The edge across $1-alpha$ ends a piece since its shifted gap receives zero, or an index is already last. Use both candidate cuts even if adjacent translations could merge. Each replacement adds at most one phrase and breaks the cycle.
][
글자가 바뀌는 경계는 $0$⁠과 $1-alpha$⁠다. 이 두 경계를 넘는 이동의 출발점에 글자를 직접 적는다. 0으로 가는 이동은 도착 첨자가 0이어서 구간의 첫 위치다. $1-alpha$⁠를 넘는 이동은 돌린 틈에 0이 들어가거나 출발 또는 도착 첨자가 마지막이므로 구간의 끝 위치다. 합칠 수 있어도 두 후보 경계에서 모두 자르면 직접 적을 때마다 문구가 최대 하나 늘고 순환이 끊긴다.
]

#sub[Equal factors are close in phase][같은 부분문자열의 위상 차이]

#tr[
For an integer $d>=1$⁠, the distance from $d alpha$ to any integer is at least $1/(3d)$⁠. Multiply the difference to the nearest integer by its algebraic conjugate of absolute value at most $3d$ to get a nonzero integer. Also the largest circular gap of the points $-j alpha$ for $0<=j<=s$ is at most $6/s$⁠. Take the largest Fibonacci number $F_i<=s$⁠, hence $F_i>s/2$⁠. The identity $F_i alpha-F_(i-1)=(-1)^(i-1)alpha^i$ puts the first $F_i$ points within $1/F_i$ of a complete uniform grid, using coprimality and $F_i alpha^i<1$⁠.
][
정수 $d>=1$⁠에서 $d alpha$⁠와 가장 가까운 정수의 차이에 대수적 켤레를 곱하면 0이 아닌 정수다. 켤레의 절댓값이 $3d$ 이하라서 차이의 절댓값은 $1/(3d)$ 이상이다. 또 $0<=j<=s$⁠에서 $-j alpha$⁠를 원에 놓으면 가장 긴 틈은 $6/s$ 이하다. $s$ 이하인 가장 큰 피보나치 수 $F_i$⁠는 $s/2$⁠보다 크다. $F_i alpha-F_(i-1)=(-1)^(i-1)alpha^i$⁠이고 연속한 두 피보나치 수가 서로소이므로 처음 $F_i$⁠개 점은 균등한 격자에서 각각 $1/F_i$ 이내에 있다. 여기서 $F_i alpha^i<1$⁠을 썼다.
]

#hd[13][Phase ranks and several groups][위상 순위와 여러 묶음]

#tr[
Equal factors of length $s>=1$ starting at $i,j$ have equal prefix sums. Thus $floor(theta_i+t alpha)=floor(theta_j+t alpha)$ for $0<=t<=s$⁠. Both phases lie in one interval of the partition at the points of Section 12, of length at most $6/s$⁠. With $R$ denoting the rank among the $l$ phases, separation gives, for distinct starts,
][
$i,j$⁠에서 시작하는 길이 $s>=1$⁠의 부분문자열이 같으면 접두부의 합도 같다. 따라서 $0<=t<=s$⁠에서 $floor(theta_i+t alpha)=floor(theta_j+t alpha)$⁠다. 두 위상은 12절의 점들이 나눈 길이 $6/s$ 이하인 같은 구간에 있다. $l$⁠개 위상 중 순위를 $R$⁠로 쓰면 서로 다른 시작점에서 다음이 성립한다.
]
$ abs(R(i)-R(j))<=18l/s, quad s<=18 abs(i-j). $
#tr[
This applies again after shifting both indices by the same amount within the factors. Their phase difference is unchanged on the circle, so the *circular* rank distance is small. For ordinary ranks a wrap at zero would be problematic. But no wrap occurs. The two floors above agree at every such shift. Thus a translation costs at most $18l$ in summed rank distance.
][
부분문자열 안에서 두 첨자를 같은 만큼 옮겨도 위상 차이는 원 위에서 그대로다. 순위는 원을 0에서 잘라 잰다. 이때 한 위상만 0을 넘어가면 순위 차이가 커지지만 위의 두 바닥함수가 매번 같아 그럴 수 없다. 따라서 한 구간을 복사할 때 순위 차이의 총합은 $18l$ 이하다.
]

#sub[Many independent copies][서로 구별되는 회전 단어]

#block(breakable:false)[
#tr[
Choose a sufficiently large absolute $C$ and set
][
충분히 큰 절대상수 $C$⁠를 택하고 다음과 같이 둔다.
]
$ k=floor(K/C), quad e=ceil(log_sigma (2k)), quad Q=11+4e,
 quad m=floor(n/(k Q)). $
]
#tr[
We may assume $K>=2C$ by raising the budget threshold since $n/(log_2 n)$ tends to infinity. Then $k=Theta(K)$⁠, $Q=Theta(q)$⁠, $m=Theta(M)$⁠. Indeed $Q<=19q$⁠, and $q<=1+log_(sigma)(2C)+e$⁠. In particular we can ensure $m>=10M$ and $m>=100$⁠. Divide $floor(n/Q)$ symbols among $k$ groups with sizes $m$ or $m+1$⁠. In group $j$ use the rotation word of that size and replace bit $b$ by the identifier $2j+b$⁠, numbering groups from zero.
][
$n/(log_2 n)$⁠이 한없이 커지므로 문구 예산의 하한을 높여 $K>=2C$⁠를 가정할 수 있다. $k=Theta(K)$⁠, $Q=Theta(q)$⁠, $m=Theta(M)$⁠이다. 실제로 $Q<=19q$⁠이고 $q<=1+log_(sigma)(2C)+e$⁠다. 특히 $m>=10M$⁠, $m>=100$⁠이 되게 할 수 있다. $floor(n/Q)$⁠개 글자를 $k$⁠개 묶음으로 나눠 길이를 $m$ 또는 $m+1$⁠로 맞춘다. 묶음 번호 $j$⁠를 0부터 매기고 각 묶음에서 해당 길이의 회전 단어에 나오는 글자 $b$⁠를 번호 $2j+b$⁠로 바꾼다.
]

#hd[14][A code over the given alphabet][주어진 문자로 만드는 부호]

#tr[
Use digits $0,...,sigma-1$⁠. Write an identifier in $e$ base-$sigma$ digits $d_i$ starting at the least significant, padding with zeros. Let $c_i$ be the parity of the number of ones in the binary expansion of $i$⁠, starting at $i=0$⁠. Replace the identifier by a length-$Q$ codeword.
][
$0,...,sigma-1$⁠을 문자로 쓴다. 번호를 $sigma$⁠진법 $e$⁠자리로 적고 낮은 자리부터 $d_i$⁠라 부른다. 빈자리는 0으로 채운다. $i=0$⁠부터 시작해 이진수 $i$⁠에 있는 1의 개수가 짝수면 $c_i=0$⁠, 홀수면 $c_i=1$⁠로 둔다. 번호를 다음 길이 $Q$⁠의 부호어로 바꾼다.
]

#boxnote[#align(center)[
$ 11110110 quad (0 thin d_0 thin 0 thin c_0) ... (0 thin d_(e-1) thin 0 thin c_(e-1)) quad 000 $
]]

#tr[
Fill the remaining fewer than $Q$ sites with a prefix of one codeword. The marker $1111$ occurs only at starts. A complete code in any match therefore aligns with a complete code, and identifies its group and bit. No reversed complete code occurs. Its marker would be preceded by $110$ whereas every marker with three preceding characters is preceded by $000$⁠.
][
남는 $Q$⁠개 미만의 위치는 부호어 하나의 앞부분으로 채운다. $1111$⁠은 부호어 시작점에만 나온다. 따라서 일치하는 구간에 부호어가 온전히 들어 있으면 상대편에도 같은 부호어가 있어 묶음과 글자가 모두 정해진다. 부호어 하나를 거꾸로 쓴 것은 나타날 수 없다. 거꾸로 쓰면 $1111$ 바로 앞이 $110$⁠인데 앞에 세 글자가 있는 모든 표시의 직전 세 글자는 $000$⁠이다.
]

#sub[Original cost][원래 문구 수]

#tr[
Lift the five-phrase partition of each group to codeword boundaries. For the at most $2k$ literal codewords, cut each into chunks of length $u=max{1,floor((log_sigma k)/4)}$ with a possible short end. The ratio $Q/u$ is absolutely bounded. As in Section 8 spell one representative of each chunk type and point all other chunks to it. For $u=1$ store the chunks directly.
][
각 묶음의 문구 다섯 개를 부호어 길이에 맞춰 늘린다. 그중 글자를 직접 적던 부호어 최대 $2k$⁠개는 길이 $u=max{1,floor((log_sigma k)/4)}$⁠씩 나누고 남은 부분도 한 조각으로 둔다. $Q/u$⁠는 절대상수 이하다. 8절처럼 종류마다 한 조각만 직접 적고 나머지는 그곳을 가리킨다. $u=1$⁠이면 그대로 적는다.
]

#tr[
Following a lifted copy preserves the offset until a literal codeword is reached. Chunk references then terminate. Including literal padding, the total cost is at most $C_0 k$ for an absolute $C_0$ independent of $C$⁠. Pick $C>=C_0$ as well. This proves $b(w)<=B$⁠.
][
늘린 복사 문구를 따르면 부호어 안에서의 위치가 그대로인 채로 직접 적던 부호어에 도착한다. 조각을 가리키는 규칙은 한 번이면 끝난다. 남는 자리까지 직접 적어도 총비용은 $C$⁠와 무관한 절대상수 $C_0$⁠에 대해 $C_0 k$ 이하다. 처음에 $C>=C_0$⁠도 만족하게 택하면 $b(w)<=B$⁠다.
]

#hd[15][Periods and reversed blocks][주기와 역순 구간]

#tr[
A nonzero translation matching at least $2Q$ characters contains a complete codeword, so its displacement is a multiple of $Q$⁠. All complete codewords in the interval belong to one group. Otherwise two adjacent complete codes would identify a specific boundary between groups, which would have to translate to itself. A reversed match has length less than $2Q$ by Section 14.
][
$2Q$⁠개 이상 글자가 일치하는 구간에는 부호어가 온전히 들어간다. 따라서 두 구간의 시작점 차이는 $Q$⁠의 배수다. 차이가 0이 아니면 온전히 들어간 모든 부호어가 한 묶음에 속한다. 두 묶음에 걸치면 그 사이에 이웃한 두 부호어가 묶음 사이의 유일한 경계를 특정해 그 경계가 제자리로 가야 하기 때문이다. 14절에 따라 거꾸로 읽어 일치하는 길이는 $2Q$ 미만이다.
]

#sub[A uniform bound on repetition][반복 횟수의 상한]

#tr[
Let a fragment of length $l$ have positive period $p<=l$⁠. If $l-p>=2Q$⁠, match the first $l-p$ sites to their translates by $p$⁠. The $s$ complete codes there give an equal pair of length $s$ at displacement $p/Q$ inside one rotation word. Hence $s<=18p/Q$ and $l<=p+(s+2)Q<=21p$⁠. If $l-p<2Q$ and $p>=Q$⁠, then $l<3p$⁠.
][
길이 $l$⁠인 부분문자열에 주기 $1<=p<=l$⁠이 있다고 하자. $l-p>=2Q$⁠이면 처음 $l-p$⁠개 글자를 $p$⁠만큼 옮겨 비교한다. 온전히 든 부호어 $s$⁠개를 보면 한 회전 단어에서 $p/Q$⁠만큼 떨어진 길이 $s$⁠의 두 부분이 같다. 따라서 $s<=18p/Q$⁠이고 $l<=p+(s+2)Q<=21p$⁠다. $l-p<2Q$⁠이고 $p>=Q$⁠이면 $l<3p$⁠다.
]

#tr[
In the remaining case $l<3Q$ meets at most four codes, possibly partial. Within one payload the controls at stride four have period $p$⁠, since a shift of $4p$ preserves the characters. There are fewer than $3p$ controls there. Indeed the sequence $c$ contains no three consecutive copies of any nonempty word.
][
남은 경우 $l<3Q$⁠이므로 부호어를 최대 네 개 만난다. 한 부호어의 가운데 부분에서 네 칸마다 나오는 $c_i$⁠들은 $4p$⁠칸 이동해도 같으므로 그 수열에 주기 $p$⁠가 있다. 이 부분에 들어간 $c_i$⁠는 $3p$⁠개 미만이다. 다음과 같이 $c$⁠에는 어떤 단어도 세 번 연속 나타나지 않기 때문이다.
]

#boxnote[#tr[
Take a counterexample of least period length $p$⁠. If even, keep every other position from the start. Since $c_(2i)=c_i$ and $c_(2i+1)=1-c_i$⁠, this yields a shorter cube up to complementation. If odd, equal neighbors within the first $2p$ sites would recur at opposite parity, impossible since every even-start pair differs. Alternation contradicts the odd period.
][
세 번 반복되는 단어 중 가장 짧은 길이를 $p$⁠라 하자. 짝수이면 한 칸씩 건너뛴다. $c_(2i)=c_i$⁠, $c_(2i+1)=1-c_i$⁠이므로 필요하면 0과 1을 바꿔 더 짧은 예를 얻는다. 홀수이면 처음 $2p$⁠개 안에서 같은 글자가 이웃할 때 $p$⁠칸 뒤에도 같다. 둘 중 하나는 짝수 첨자에서 시작해 모순이다. 계속 번갈아 나와도 홀수 주기와 맞지 않는다.
]]

#tr[
Each payload contributes at most $12p+4$ sites, each header and trailer at most eleven together. In all cases $l<=108p$⁠.
][
가운데 부분은 각각 최대 $12p+4$⁠칸, 앞과 뒤는 합쳐 최대 11칸이다. 모든 경우에 $l<=108p$⁠다.
]

#hd[16][From rules to line charges][복사 규칙에서 거리 비용으로]

#tr[
Suppose a relaxed description uses $P$ rules including stored sites. Each periodic rule of Section 2 splits into $O(1)$ ordinary translations. Indeed $l<=108p$⁠. If $d<p$⁠, the overlap gives period $d$ to the prefix of length $p$⁠, hence $p<=108d$⁠. Split at each reset of the two remainders. Literal runs also have bounded length. Allow both orientations of every link and discard identity edges, which never shorten a path.
][
직접 적은 위치까지 포함해 규칙을 $P$⁠개 쓴다고 하자. 2절의 주기 규칙 하나는 보통 복사 규칙 $O(1)$⁠개로 나뉜다. $l<=108p$⁠이고 $d<p$⁠이면 겹침 때문에 길이 $p$⁠인 접두부의 주기가 $d$⁠여서 $p<=108d$⁠다. 두 나머지 연산에서 값이 0으로 돌아갈 때마다 자르면 된다. 같은 글자를 직접 적은 구간의 길이도 상수 이하다. 모든 연결을 양쪽으로 허용하고 경로를 줄이지 못하는 제자리 이동은 뺀다.
]

#tr[
Each remaining interval meets only a bounded number of groups by Section 15, counting also the two partial ends. Every site must either be stored or have a first step. Thus $P=Omega(k)$⁠.
][
15절에 따라 남은 구간 하나가 만나는 묶음은 양 끝의 불완전한 부호어까지 세어도 상수 개다. 모든 위치에서 글자를 직접 읽거나 첫 이동을 해야 하므로 $P=Omega(k)$⁠다.
]

#sub[One line for each group and offset][묶음과 부호어 안의 위치에 따른 줄]

#tr[
Discard padding when forming lines. For each group and code offset, order the sites by the phase rank of their codeword. This gives $k Q$ lines of length $m$ or $m+1$⁠. Depth is one plus shortest route length, including all choices through padding. At each nonliteral choose a shortest first step. Charge its rank distance on the same line, or $m+1$ for leaving the line or for a literal. These charges satisfy Lemma 6.
][
줄을 만들 때만 마지막에 채운 부분을 뺀다. 묶음과 부호어 안의 위치를 고정하고 각 부호어의 위상 순위로 정렬한다. 길이 $m$ 또는 $m+1$⁠인 줄이 $k Q$⁠개 나온다. 채운 부분까지 이용한 최단 이동 횟수에 1을 더해 깊이로 삼는다. 글자를 직접 읽지 않는 곳마다 최단 경로의 첫 이동을 고른다. 같은 줄로 가면 순위 차이를, 다른 곳으로 가거나 글자를 직접 읽으면 $m+1$⁠을 비용으로 매긴다. 보조정리 6의 조건을 만족한다.
]

#tr[
For $s$ complete codes of a long translation, Section 13 gives charge at most $18(m+1)/s$ per site. The fewer than $2Q$ end sites, short rules and reversed matches each have the trivial bound per site. Including both directions gives
][
긴 복사에서 부호어가 온전히 $s$⁠개 들어가면 13절에 따라 한 위치의 비용은 $18(m+1)/s$ 이하다. 양 끝 $2Q$⁠개 미만의 위치, 짧은 규칙과 역순 일치에는 위치마다 단순 상한을 쓴다. 양방향을 모두 세면 다음과 같다.
]
$ W=O(P Q m), quad W_1=O(P m). $
#tr[
The saving of a factor $Q$ holds only at depth one, where only stored sites can contribute.
][
깊이 1에서는 직접 적은 글자만 세므로 $Q$⁠배만큼 절약한다.
]

#hd[17][Matching the two upper bounds][두 상한에 대응하는 하한]

#tr[
Let $x=P/k=Omega(1)$ and $lambda=n/(n-Q)$⁠. There are more than $n-Q$ sites on the lines, so $H<=1+lambda h$⁠. Divide both versions of Lemma 6 by $lambda$⁠. By monotonicity of the perspective in Section 11, and increasing a constant $D$ as needed, for $h>=1$ we obtain
][
$x=P/k=Omega(1)$⁠, $lambda=n/(n-Q)$⁠로 둔다. 줄에 들어간 위치가 $n-Q$⁠개보다 많아 $H<=1+lambda h$⁠다. 보조정리 6의 두 상한을 각각 $lambda$⁠로 나눈다. 11절의 단조성을 쓰고 절대상수 $D$⁠를 충분히 크게 잡으면 $h>=1$⁠에서 다음을 얻는다.
]
$ L=(ln m)/lambda &<= (h+1) f((D x)/(h+1)), \
 L &<= f((D x)/Q)+h f((D x)/h). $
#block(breakable:false)[
#tr[
Here $exp(L)=Theta(m)$ since $Q ln m \/ n$ is bounded. Also $L>=ln M$ by $m>=10M$ and $Q/n<=1/(k m)$⁠. For $h>=L/2$⁠, inversion of the first bound gives $x=Omega(G(M,h))$⁠. In detail, for $h+1<=L$ it gives $Omega(L)$⁠, and otherwise
][
$Q ln m \/ n$⁠이 유계라 $exp(L)=Theta(m)$⁠이다. $m>=10M$⁠, $Q/n<=1/(k m)$⁠에서 $L>=ln M$⁠도 따른다. $h>=L/2$⁠이면 첫 부등식으로 $x=Omega(G(M,h))$⁠를 얻는다. 구체적으로 $h+1<=L$⁠이면 하한은 $Omega(L)$⁠이고 그 밖에는 다음과 같다.
]
$ x=Omega(1+ L/(ln(1+(h+1)/L))). $
]
#tr[
This dominates the required order since $h+1<=2h$ and, if $h<=ln M$⁠, then $h>= (ln M)/2$⁠.
][
$h+1<=2h$⁠이고 $h<=ln M$⁠이면 $h>= (ln M)/2$⁠이므로 필요한 하한이 성립한다.
]

#sub[The shallow case][얕은 경우]

#tr[
For $1<=h<L/2$ the first bound gives $x=Omega(h)$⁠. Exponentiating the second and using Section 11 gives an absolute $D'$ with
][
$1<=h<L/2$⁠이면 첫 부등식에서 $x=Omega(h)$⁠다. 둘째 부등식에 지수함수를 취하고 11절을 쓰면 어떤 절대상수 $D'$⁠에 대해 다음이 성립한다.
]
$ M <= exp(L)<=D'(1+x/Q)((D' x)/h)^h. $
#tr[
For $x<Q$ we get $x=Omega(h M^(1/h))$⁠. For $x>=Q$ use $Q=Theta(q)$ and $M q=N$ to get $x=Omega((h+1) N^(1/(h+1)))$⁠, as $h^(h/(h+1))=Theta(h+1)$⁠. Both suffice since $G(Y,t)=O(t Y^(1/t))$ for $t>=1$⁠. At $h=0$ every site must be stored, with runs of bounded length. This proves both theorems.
][
$x<Q$⁠이면 $x=Omega(h M^(1/h))$⁠이다. $x>=Q$⁠이면 $Q=Theta(q)$⁠와 $M q=N$⁠을 써서 $x=Omega((h+1) N^(1/(h+1)))$⁠를 얻는다. 여기서 $h^(h/(h+1))=Theta(h+1)$⁠이다. $t>=1$⁠일 때 $G(Y,t)=O(t Y^(1/t))$⁠라서 어느 쪽이든 충분하다. $h=0$⁠이면 모든 글자를 직접 적어야 하고 같은 글자의 연속 길이는 상수 이하다. 이로써 두 정리를 증명했다.
]

#hd[18][Construction time][구성 시간]

#tr[
This section sketches an implementation. Given the text and a valid initial partition, it runs in $O(n log n)$ time and $O(n)$ working words on a word RAM with $Theta(log n)$-bit words. Theorems 1 and 2 do not depend on it. Clamp $h$ to $n$ if necessary. Construct the contour by a balanced search tree or by explicit child lists in phrase order. Scan cycles to obtain first returns and the next visit to $D$ with its waiting time. A direct move uses the shift of the site whose waiting time is smallest in the interval.
][
이 절에서는 구현 방법의 개요를 적는다. 원문과 유효한 문구 분할이 주어지면 한 칸이 $Theta(log n)$⁠비트인 워드 RAM에서 시간 $O(n log n)$⁠, 작업 공간 $O(n)$⁠칸으로 상한을 달성한다. 정리 1과 2의 증명은 이 절을 쓰지 않는다. $h$⁠가 $n$⁠보다 크면 $n$⁠으로 줄인다. 균형 탐색 트리나 문구 순으로 만든 자식 목록으로 순회 순서를 얻는다. 순환을 훑어 첫 귀환과 $D$⁠를 다음에 방문할 위치, 그때까지의 이동 횟수를 구한다. 한 번에 옮길 때는 구간 안에서 이 횟수가 최소인 위치의 이동량을 쓴다.
]

#tr[
Each layer takes linear time. Compute prefix matches by the Z algorithm in both directions. Scan each induced cycle from a marked site. Whenever a gap reaches $2a+1$ visits, insert its shortcut, then recheck the last $a$ visits. These rechecks total $O(n)$ by witness separation. The radius intervals also total $O(n)$ since their centers are separated by more than $r$⁠. Group dictionary chunks by a trie with ordered child maps in $O(n log n)$ time.
][
한 단계는 선형 시간에 처리한다. 각 구간과 뒤집은 구간에서 Z 알고리즘으로 접두부 일치 길이를 구한다. 표시한 위치부터 귀환 순환을 훑다가 처리하지 않은 위치가 $2a+1$⁠개 이어지면 지름길을 넣고 최근 $a$⁠개를 다시 확인한다. 증거 위치가 서로 달라 재확인은 총 $O(n)$⁠번이다. 지름길의 중심이 $r$⁠보다 멀리 떨어져 있어 구간 길이 합도 $O(n)$⁠이다. 자식을 정렬한 탐색 트리로 관리하는 트라이로 사전 조각을 $O(n log n)$ 시간에 모은다.
]

#tr[
For integer scheduling use $floor(n/ceil(log_sigma n))$ for the alphabet cap, within a constant factor, and round the chunk logarithm down. For each ending try the layer counts up to $ceil(log_2 Y)+1$ allowed by $h$⁠. Take the least integer ratio at least two whose corresponding power covers $Y$⁠, checking the step budget in Lemma 5. Minimize the predicted phrase bound before constructing a single schedule. Capped powers and binary search require only polylogarithmic time. Section 9 supplies a feasible choice within this range.
][
정수 계산에서는 문자 수에 따른 상한을 상수 배 안에서 같은 $floor(n/ceil(log_sigma n))$⁠으로 잡고 조각 길이의 로그는 내린다. 두 마무리에 대해 $h$⁠가 허용하는 단계 수를 $ceil(log_2 Y)+1$⁠까지 검토한다. 거듭제곱이 $Y$⁠를 덮는 최소 2 이상의 정수 비를 구하고 보조정리 5의 이동 한도를 확인한다. 문구 수 상한이 가장 작은 계획 하나만 구성한다. 거듭제곱을 $Y$⁠에서 잘라 이진 탐색하면 로그의 다항식 시간만 든다. 9절의 선택이 이 범위 안에 있다.
]

#hd[19][A single word and finite checks][한 단어의 결과와 유한 검산]

#tr[
For the uncoded rotation word of Section 12 and ordinary copies, $b_(h)(w)=Theta(G(n,h+1))$ for every $h$⁠. Use the first ending of Section 8 with a constant number of marks. For the lower bound take one line of $n$ sites. Every ordinary copy costs at most $18n$ by Section 13 and each literal costs at most $n$⁠. Apply the combined inequality of Lemma 6 and Section 11. This proves the introductory estimates.
][
12절의 회전 단어에 부호를 씌우지 않고 일반 복사만 허용하면 모든 $h$⁠에서 $b_(h)(w)=Theta(G(n,h+1))$⁠이다. 상한에는 상수 개의 표시와 8절의 첫 마무리를 쓴다. 하한에서는 $n$⁠개 위치를 한 줄로 둔다. 13절에 따라 한 복사의 비용은 최대 $18n$⁠이고 직접 적는 글자당 비용은 최대 $n$⁠이다. 보조정리 6의 합친 부등식과 11절을 적용하면 도입부의 예를 얻는다.
]

#sub[Reproducible tests][재현 가능한 검사]

#tr[
The accompanying Python programs test finite instances. They neither establish the asymptotic bounds nor certify optimal phrase counts. The reference implementation expands arrays and uses simple lists, without the time guarantee of Section 18.
][
첨부한 파이썬 코드는 유한한 사례를 검사한다. 이 검사만으로 점근식을 증명하거나 최소 문구 수를 확정할 수는 없다. 예제 구현은 배열을 전개하고 단순 목록을 써서 18절의 실행 시간을 보장하지 않는다.
]
#block(breakable:false)[
#table(columns:(1.1fr,2fr),inset:5pt,stroke:(x:none,y:0.4pt+ink),
  [#raw("contour.py")],[#tr[438,665 valid partitions through length 7][길이 7까지 유효한 분할 438,665개]],
  [#raw("check_balance.py")],[#tr[46,653 permutations and 9,564 packed visits][순열 46,653개와 증거 위치 9,564개]],
  [#raw("check_phase.py")],[#tr[199 lengths and 12,700,564 matching subintervals on seven coded texts][길이 199종과 부호화한 원문 7개의 일치 부분 구간 12,700,564쌍]],
  [#raw("check_rules.py")],[#tr[1,858,688 modulo rules over 49 padded cases][남는 길이를 달리한 49개 사례의 주기 규칙 1,858,688개]],
  [#raw("check_entropy_line.py")],[#tr[87,380 depth assignments plus 160 sparse cases][깊이 배정 87,380개와 드문드문 배정한 160개 사례]],
  [#raw("check_budget.py")],[#tr[110,760 single-site queries in 240 constructions][구성 240건에서 한 글자 조회 110,760번]])
]

#localnote[#tr[
The line checker uses exact integer charges and floating-point logarithms. The phase checker computes floors using integer square roots. The rule checker considers both directions, padding and nested remainder operations.
][
줄 검사는 거리를 정수로, 로그를 부동소수점으로 계산한다. 위상 검사는 정수 제곱근으로 바닥함수를 구한다. 규칙 검사는 양방향과 남는 부분, 나머지를 두 번 구하는 경우까지 포함한다.
]]

#tr[
The folder #raw("checks-2") holds programs that the second AI system wrote from the definitions, without using the code above. They build random schemes, follow every step of Sections 3 to 9, and include layers in which the shortcuts of Section 7 are needed. They found no counterexample.
][
#raw("checks-2") 폴더에는 두 번째 AI가 위 코드를 쓰지 않고 정의에서 새로 짠 프로그램이 있다. 무작위 복사 구성을 만들어 3절부터 9절까지의 단계를 따라가며, 7절의 지름길이 꼭 필요한 층도 시험한다. 반례는 나오지 않았다.
]

#hd[20][Related bounds and limits][선행 결과와 한계]

#tr[
Shibata and Fujie~#ref(1) bound the worst ratio of height-bounded LZ-like encodings to LZ size. Theorem 19 gives the upper bound and Theorem 24 the lower bound, which match for $h>=log_2 n$⁠. For large $h$ the bounds have the same form as ours, so the growth by a factor of order $(log n)/(log log n)$ at polylogarithmic depth was known for LZ77. Their lower bound uses ordered trees on columns of a bit-reversal construction. Here the denominator is a budget on bidirectional descriptions. The phase order controls copies in both directions, and the line argument controls the mean shortest distance. The two ratio problems have different feasible inputs and outputs.
][
Shibata와 Fujie~#ref(1)⁠는 높이를 제한한 LZ 계열 문구 수를 LZ 문구 수로 나눈 최악 비율을 다룬다. 정리 19가 상한, 정리 24가 하한이고 $h>=log_2 n$⁠이면 두 차수가 일치한다. $h$⁠가 크면 식의 꼴이 이 논문과 같다. 그러므로 깊이를 로그의 다항식 이하로 제한할 때 문구가 $(log n)/(log log n)$⁠배 정도 늘 수 있다는 사실은 LZ77에서 이미 알려져 있었다. 그 논문의 하한에서는 이진 자릿수를 뒤집어 만든 배열의 각 열에 순서가 있는 트리를 놓는다. 여기서는 양방향 문구 수에 예산을 둔다. 위상 순위로 양쪽 복사를 다루고 줄 위의 증명으로 평균 최단 거리를 다룬다. 각 문제에서 허용하는 입력과 출력이 다르다.
]

#tr[
Bounded access was studied for LZ parsings before. Cicalese and Ugazio~#ref(9) prove hardness for a constant number of accesses and compare the optimum with LZ76. Lipták, Masillo and Navarro~#ref(10) give an algorithm for parsings of bounded access time. Shibata and Bannai~#ref(8) relate systems of equal substrings to bidirectional schemes without a limit on depth.
][
접근 횟수를 제한한 LZ 분할도 먼저 연구됐다. Cicalese와 Ugazio~#ref(9)⁠는 접근 횟수가 상수일 때 최적 분할을 구하기 어렵다는 것을 증명하고 LZ76과 크기를 비교했다. Lipták, Masillo와 Navarro~#ref(10)⁠는 접근 시간을 제한한 분할을 구하는 알고리즘을 제시했다. Shibata와 Bannai~#ref(8)⁠는 깊이 제한 없이 부분문자열 등식 모음과 양방향 복사 방식의 크기를 비교했다.
]

#tr[
Bannai, Funakoshi, Hendrian, Matsuda and Puglisi~#ref(2) define the periodic variant with two remainder operations. Bille, Gørtz, Jessen, Li, Tarnow and Zhou~#ref(3) use synchronized binary coding in their LZ-End separation. Section 14 adds controls to bound the exponents of all factors, including factors internal to a code.
][
Bannai, Funakoshi, Hendrian, Matsuda와 Puglisi~#ref(2)⁠는 나머지 연산을 두 번 쓰는 주기 규칙을 정의했다. Bille, Gørtz, Jessen, Li, Tarnow와 Zhou~#ref(3)⁠는 LZ-End 하한에서 시작점을 구별할 수 있는 이진 부호를 썼다. 14절에서는 부호 안까지 모든 부분문자열의 반복 횟수를 제한하는 글자를 더 넣었다.
]

#tr[
Navarro, Ochoa and Prezza~#ref(4) show that four bidirectional phrases suffice for Fibonacci words. See Kempa and Prezza~#ref(5) for attractors and multiscale access, and Dinitz, Elkin and Solomon~#ref(6) for tree weight versus depth on the line. Sections 10 and 11 give a direct entropy proof with a separate first-layer charge.
][
Navarro, Ochoa와 Prezza~#ref(4)⁠는 피보나치 단어에 양방향 문구 네 개면 충분함을 보였다. Kempa와 Prezza~#ref(5)⁠는 문자열 어트랙터와 여러 길이의 구간을 이용한 접근을, Dinitz, Elkin과 Solomon~#ref(6)⁠은 직선 위의 트리 무게와 깊이의 관계를 다뤘다. 10절과 11절에서는 첫 층의 비용을 따로 세는 엔트로피 증명을 제시했다.
]

#boxnote[#tr[
A phrase count alone says little about arbitrary computation on a compressed representation. Even a long route in the rotation word can be bypassed by its arithmetic formula. See the discussion of linear-space access by Boneh and Gawrychowski~#ref(7). A literature search run with AI up to 22 December 2026 found no earlier determination of this tradeoff for bidirectional schemes at every depth. It cannot establish priority.
][
문구 수만으로는 압축한 자료를 임의로 계산해 읽는 방법을 제한할 수 없다. 회전 단어도 산술식으로 글자를 구하면 긴 경로를 건너뛸 수 있다. Boneh와 Gawrychowski~#ref(7)⁠의 선형 공간 접근 논의를 참고할 수 있다. 2026년 12월 22일까지 AI로 문헌을 찾아보았으나 양방향 복사 방식에서 모든 깊이의 차수를 정한 앞선 결과는 나오지 않았다. 이 조사만으로 최초라고 확정할 수는 없다.
]]

#block(breakable:false)[
#hd[21][References][참고 문헌]
#let item(i,body) = block(above:14pt,below:13pt)[#ref(i) #h(0.3em) #body]
#item(1)[H. Shibata and Y. Fujie. #url("https://arxiv.org/pdf/2608.03351v3#page=14")[Sensitivity and Size Relationships of the Lempel-Ziv Factorization]. arXiv:2608.03351v3, 2026. #tr[Theorems 19 and 24.][정리 19와 정리 24.]]
#item(2)[H. Bannai, M. Funakoshi, D. Hendrian, M. Matsuda and S. J. Puglisi. #url("https://arxiv.org/pdf/2403.08209v2#page=6")[Height-bounded Lempel-Ziv encodings]. arXiv:2403.08209v2, 2024.]
#item(3)[P. Bille, I. L. Gørtz, R. Jessen, J. Li, S. R. Tarnow and R. Zhou. #url("https://arxiv.org/pdf/2610.32818v2#page=2")[Logarithmic Separation between LZ77 and LZ-End and Grammar Compression]. arXiv:2610.32818v2, 2026.]
#item(4)[G. Navarro, C. Ochoa and N. Prezza. #url("https://arxiv.org/pdf/1803.09517v2#page=19")[On the Approximation Ratio of Ordered Parsings]. arXiv:1803.09517v2, 2019.]
#item(5)[D. Kempa and N. Prezza. #url("https://arxiv.org/abs/1710.10964v4")[At the Roots of Dictionary Compression: String Attractors]. STOC, 2018. #url("https://doi.org/10.1145/3188745.3188814")[DOI 10.1145/3188745.3188814].]
#item(6)[Y. Dinitz, M. Elkin and S. Solomon. #url("https://arxiv.org/abs/0801.3581")[Shallow, Low, and Light Trees, and Tight Lower Bounds for Euclidean Spanners]. arXiv:0801.3581, 2008.]
#item(7)[I. Boneh and P. Gawrychowski. #url("https://arxiv.org/pdf/2607.14923#page=2")[Random Access to LZ-End: Faster and Deterministic]. arXiv:2607.14923, 2026.]
#item(8)[H. Shibata and H. Bannai. #url("https://arxiv.org/abs/2604.04377v5")[String Representation Based on Substring Equation Systems]. arXiv:2604.04377v5, 2026. #tr[Theorem 14 and Section 6.][정리 14와 6절.]]
#item(9)[F. Cicalese and F. Ugazio. #url("https://arxiv.org/abs/2403.15871v1")[On the complexity and approximability of Bounded access Lempel Ziv coding]. arXiv:2403.15871v1, 2024.]
#item(10)[Zs. Lipták, F. Masillo and G. Navarro. #url("https://arxiv.org/abs/2403.09893v2")[BAT-LZ Out of Hell]. arXiv:2403.09893v2, 2024.]

#localnote[#tr[The titles link to the versions used for comparison. The bounded-height results concern different classes of descriptions, as discussed in Section 20.][제목을 누르면 대조한 문헌이 열린다. 20절에 설명한 대로 높이를 제한한 기존 결과와 이 원고에서는 허용하는 복사 방식이 다르다.]]
]
