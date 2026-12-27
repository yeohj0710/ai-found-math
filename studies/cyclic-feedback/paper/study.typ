#let study(ko) = {
  let t(en, kr) = if ko { kr } else { en }
  let title = t("Directed girth when a minimum feedback vertex set contains a cycle", "최소 피드백 정점 집합 안에 순환이 있을 때 최단 유향 순환의 길이")
  let ink = rgb("#162a3e")
  let accent = rgb("#10685f")
  let muted = rgb("#4a6074")
  let roman = t(("Libertinus Serif", "New Computer Modern"), ("Pretendard", "Libertinus Serif"))
  let sans = t("DejaVu Sans", "Pretendard")
  let author = "HyeongJun Yeo"
  let institution = "College of Pharmacy, Yonsei University"
  set document(title: title, author: author, date: none)
  set page(paper: "a4", margin: (left: 25mm, right: 25mm, top: 24mm, bottom: 23mm),
    header-ascent: 45%, footer-descent: 40%,
    header: context if counter(page).get().first() > 1 {
      set text(font: sans, size: 8.2pt, fill: muted, weight: 500)
      [#t[Directed girth and minimum feedback vertex sets][최단 유향 순환과 최소 피드백 정점 집합] #h(1fr) #author]
      v(5pt)
      line(length: 100%, stroke: .4pt + rgb("#bcc8d1"))
    },
    footer: context {
      set text(font: sans, size: 8.5pt, fill: muted)
      align(center, counter(page).display("1"))
    })
  set text(font: roman, lang: t("en", "ko"), size: t(12.05pt, 11.55pt), fill: rgb("#18222e"), hyphenate: not ko)
  set par(justify: true, leading: t(.75em,.91em), spacing: t(.94em,1.06em))
  show math.equation: set text(font: "New Computer Modern Math", size: t(11.9pt, 11.85pt))
  show math.equation.where(block: true): set block(above: .89em, below: .89em, breakable: false)
  show link: set text(fill: accent)
  show heading: set text(font: sans, fill: ink, weight: "bold")
  show heading.where(level: 1): it => block(above: 1.0em, below: .8em, sticky: true)[#text(size: t(15pt, 15.5pt), it.body)]
  show heading.where(level: 2): it => block(above: .95em, below: .52em, sticky: true)[#text(fill: accent, size: t(11.8pt,12.6pt), it.body)]
  let lead(en, kr) = text(weight: 700, fill: accent, t(en,kr)) + h(.25em)
  let sec(k,en,kr) = heading(level: 1)[#text(fill: accent, str(k))#h(.64em)#t(en,kr)]
  let sub(en,kr) = heading(level: 2)[#t(en,kr)]
  let thm(name,body) = block(inset:(left:10pt,top:3pt,bottom:3pt),above:.95em,below:.95em,stroke:(left:1.5pt+accent),breakable:false)[#text(weight:700,fill:accent,name) #body]
  let EE = $bb(E)$
  let PP = $bb(P)$
  let one = $bold(1)$
  let dist = math.op("dist")
  [
#block(above:0pt, below:12pt)[
  #set par(justify:false,leading:.51em)
  #set text(font:sans,fill:ink,weight:t(700,800),size:t(20pt,22pt))
  #if ko [최소 피드백 정점 집합 안에 순환이 있을 때\ 최단 유향 순환의 길이] else [Directed girth when a minimum\ feedback vertex set contains a cycle]
]
#block(above:0pt,below:14pt)[
  #text(font:sans,weight:t(700,600),size:10.6pt,fill:ink,author)\
  #text(font:sans,weight:400,size:9.2pt,fill:muted,institution)
]
#t[
How long can the shortest directed cycle be if a smallest set meeting all cycles itself contains one? For all large $n$ the maximum on $n$ vertices, up to constant factors, is $sqrt(n ln ln(n+2))$. The lower bound holds even if the shortest cycle and the minimum set are both unique and have the same vertices. In particular, a digraph requiring more than two acyclic colors has girth $O(sqrt(n ln ln(n+2)))$. We also bound the extra cost of requiring acyclicity of the set.
][
모든 순환과 만나는 최소 크기의 정점 집합 안에도 순환이 있다면, 그래프에서 가장 짧은 유향 순환은 얼마나 길 수 있을까? 충분히 큰 $n$에 대해 정점 $n$개에서 그 최댓값은 상수배 범위에서 $sqrt(n ln ln(n+2))$이다. 최단 순환과 최소 집합이 각각 하나뿐이고 둘의 정점이 같아도 이 하한을 얻는다. 특히 두 비순환 집합으로 나눌 수 없는 그래프의 최단 순환 길이는 $O(sqrt(n ln ln(n+2)))$이다. 집합 안에 순환이 없도록 하는 추가 비용도 구한다.
]
#sec(1,[A sharp girth bound],[최단 순환 길이의 최적 차수])
#t[
Our finite digraphs allow opposite arcs and hence 2-cycles. Only the auxiliary graph in Section 11 may have loops. A feedback vertex set meets every directed cycle. Write $tau$ for its minimum size. Write $tau_a$ for the minimum size when the set must itself induce an acyclic digraph. Put $tau_a=infinity$ if there is no such set. Finiteness is equivalent to a partition into two acyclic sets, since the complement of a feedback set is acyclic. We permit empty parts. Girth counts arcs in a shortest directed cycle.
][
유한 유향 그래프에서 서로 반대 방향의 간선과 길이 2의 순환을 허용한다. 자기 고리는 11절의 보조 그래프에서만 허용한다. 모든 유향 순환과 만나는 정점 집합을 피드백 정점 집합이라 부른다. 그 최소 크기를 $tau$라 쓰자. 집합 자체가 유도하는 그래프에도 순환이 없어야 한다면 최소 크기를 $tau_a$라 쓰고, 그런 집합이 없으면 $tau_a=infinity$로 둔다. 피드백 정점 집합의 여집합은 비순환이므로 $tau_a$가 유한할 필요충분조건은 정점을 비순환 집합 두 개로 나눌 수 있다는 것이다. 빈 집합도 허용한다. 순환 길이는 간선 수로 잰다.
]
#thm(t[Theorem 1][정리 1],t[
For all sufficiently large integers $g$, the minimum order of a digraph of girth at least $g$ in which some minimum feedback vertex set contains a cycle is $Theta(g^2 / (ln ln g))$. The upper bound holds for strongly connected simple digraphs of girth exactly $g$ with $tau_a<infinity$, where the unique shortest cycle has the unique minimum feedback vertex set as its vertex set.
][
충분히 큰 정수 $g$에 대해 최단 순환 길이가 $g$ 이상이고 최소 피드백 정점 집합 중 적어도 하나가 순환을 포함하는 그래프의 최소 정점 수는 $Theta(g^2 / (ln ln g))$이다. 최단 순환 길이가 정확히 $g$이고 $tau_a<infinity$인 강연결 단순 유향 그래프에서도 이 상한을 얻는다. 이 예에서 유일한 최단 순환의 정점들이 유일한 최소 피드백 정점 집합을 이룬다.
])
#t[
Thus the same order holds if every minimum set must contain a cycle. For fixed large $n$, take $g=floor(c sqrt(n ln ln(n+2)))$ with $c>0$ small enough, since $ln ln g tilde ln ln n$, and pad with isolated vertices. The converse follows from $g<=n$. Throughout, constants are absolute. The examples require very large parameters.
][
따라서 모든 최소 집합에 순환이 있어야 하는 경우에도 차수는 같다. 큰 $n$을 고정하면 충분히 작은 $c>0$에 대해 $g=floor(c sqrt(n ln ln(n+2)))$로 놓고 고립 정점을 더하면 된다. 이는 $ln ln g tilde ln ln n$이기 때문이다. 반대쪽 부등식은 $g<=n$에서 나온다. 모든 상수는 절대상수다. 예를 구성하는 데 필요한 매개변수는 매우 크다.
]
#sub([Two acyclic colors],[두 색으로 나누는 문제])
#t[
If two colors do not suffice, every minimum set contains a cycle. Keevash, Li, Mohar and Reed #link(<klmr>)[[1]] obtain girth between the square-root scale and $O(sqrt(n ln n ln ln n))$ in the extremal problem for this class. Theorem 1 lowers the upper bound to $O(sqrt(n ln ln(n+2)))$. The examples admit two colors, so the square-root question for this class remains open here.
][
두 색으로 비순환 색칠을 할 수 없으면 모든 최소 집합에 순환이 있다. Keevash, Li, Mohar, Reed #link(<klmr>)[[1]]는 이 경우 최단 순환 길이의 최댓값에 제곱근 크기의 하한과 $O(sqrt(n ln n ln ln n))$의 상한을 주었다. 정리 1은 상한을 $O(sqrt(n ln ln(n+2)))$로 낮춘다. 하한을 보인 예는 두 색으로 나눌 수 있어 두 색이 부족한 경우의 제곱근 상한은 여기서도 미해결이다.
]

#sub([An exchange and its limit],[정점 교환과 그 한계])
#t[
Removing the vertices of a path from a minimum feedback set makes it necessary to block many return paths. The upper estimate on girth comes from blocking them all at once. To attain it, we need a network where even retaining a small fraction of the path vertices forces an expensive cut. Sections 3-7 prove both estimates.
][
최소 피드백 정점 집합에서 경로 하나를 빼면 경로 쪽으로 돌아오는 보행을 여럿 막아야 한다. 이들을 한꺼번에 막는 비용에서 최단 순환 길이의 상한을 얻는다. 반대로 이 상한에 이르려면 경로 위의 정점을 일부만 남겨도 보행을 막는 비용이 커지는 그래프가 필요하다. 3절부터 7절에서 두 방향을 증명한다.
]
#pagebreak()
#sec(2,[The cost of an acyclic set],[집합 안의 순환을 없애는 비용])
#t[
Following the distinction in Rusu #link(<rusu>)[[2]], consider the difference $tau_a-tau$. A bound on the size of a given feedback set can suffice to show that two acyclic colors are possible. We give both an explicit small case and a bound with a parameter $k>=1$. Set
][
Rusu #link(<rusu>)[[2]]가 구분한 두 최적값의 차이 $tau_a-tau$를 살펴보자. 주어진 피드백 정점 집합의 크기에 관한 정보만으로도 두 색으로 나눌 수 있음을 보일 수 있다. 크기가 작을 때의 구체적인 상한과 매개변수 $k>=1$에 따른 상한을 함께 제시한다. 다음 함수를 쓰자.
]
$ L(k)=ln(2+k) ln(2+ln(2+k)). $
#thm(t[Theorem 2][정리 2],t[
Let $S$ be a feedback set of size $s$ in a digraph on $n$ vertices of girth at least the integer $g>=32$. For an absolute constant $C>0$,
][
정점 수가 $n$이고 최단 순환 길이가 정수 $g>=32$ 이상인 그래프에 크기가 $s$인 피드백 정점 집합 $S$가 있다고 하자. 어떤 절대상수 $C>0$에 대해
] + [
$ s<=(9g)/8, quad n<=g^2 /256 &==> tau_a<=s+(4 n)/g, \
  s<=k g, quad n L(k)<=g^2 /C &==> tau_a<=s+C L(k) n/g. $
])
#thm(t[Theorem 3][정리 3],t[
For absolute constants $C',c>0$, all sufficiently large integers $g$ and all integers $1<=k<=exp(g)$ and $n>=(C' k g^2) / (ln ln g)$ there is a strongly connected simple digraph on $n$ vertices whose shortest cycles are $k$ vertex-disjoint cycles of length $g$. Their union is the unique minimum feedback set and
][
어떤 절대상수 $C',c>0$에 대해 다음이 성립한다. 충분히 큰 정수 $g$와 정수 $1<=k<=exp(g)$, $n>=(C' k g^2) / (ln ln g)$를 택하자. 정점 수가 $n$이고 최단 순환들이 길이 $g$의 서로 정점을 공유하지 않는 순환 $k$개인 강연결 단순 유향 그래프가 있다. 이들의 합집합이 유일한 최소 피드백 정점 집합이며
] + [
$ tau=k g, quad tau+(c n)/g ln(k+2)<=tau_a<infinity. $
])
#t[
In particular for $tau=g$ and $(C'g^2) / (ln ln g)<=n<=g^2 / 256$ the maximum extra cost has order $n/g$. Where the general bounds both apply for $tau=k g$, the remaining factor is $O(ln(2+ln(2+k)))$. Such ranges include growing $k$, for instance $k=floor(sqrt(ln ln g))$ for sufficiently large $g$.
][
특히 $tau=g$이고 $(C'g^2) / (ln ln g)<=n<=g^2 / 256$이면 최대 추가 비용의 차수는 $n/g$이다. $tau=k g$이고 두 일반 부등식이 모두 적용되는 범위에서는 상한과 하한의 비가 $O(ln(2+ln(2+k)))$이다. 예를 들어 충분히 큰 $g$에 대해 $k=floor(sqrt(ln ln g))$처럼 $k$가 커져도 두 범위가 겹친다.
]
#sub([Two uses of distance levels],[거리별로 두 번 나누기])
#t[
The upper bound first blocks cycles lying mostly within $S$. Only a few vertices of $S$ are needed for this. We then separate those vertices from their return paths, taking care to avoid the entire first separator. The lower bound uses the opposite requirement. Every acyclic set misses at least one vertex on each of the $k$ cycles. Those surviving vertices can carry cycles from a second graph.
][
상한을 보일 때는 정점 대부분이 $S$에 있는 순환부터 끊는다. 이때 $S$에서는 정점이 조금만 필요하다. 이어서 첫 번째에 고른 정점을 모두 피하면서, 그중 $S$에 속하는 정점으로 돌아오는 경로를 끊는다. 하한에서는 비순환 집합이 $k$개 순환에서 각각 정점을 하나 이상 남긴다는 사실을 쓴다. 남은 정점을 통해 다른 그래프의 순환을 옮길 수 있다.
]

#block(above:.58em)[
  #import "diagram.typ": transfer
  #align(center,transfer())
  #set text(size:10pt,fill:muted)
  #set par(justify:false,leading:.6em)
  #t[
    A surviving vertex on each cycle and one per layer complete a directed cycle. Only the selected connections between layers are shown. Section 11 uses longer sequences.
  ][
    각 순환에서 한 정점씩, 각 층에서 한 정점씩 남으면 유향 순환을 만들 수 있다. 층 사이의 간선은 선택한 것만 표시했다. 11절에서는 더 긴 열도 쓴다.
  ]
]

#pagebreak()
#set par(leading:t(.68em,.86em),spacing:t(.75em,.86em))
#sec(3,[An upper bound by path exchange],[경로 위의 정점 교환으로 얻는 상한])
#t[
Let the girth be at least $g>=3$. Suppose $S$ is a minimum feedback set, $A=V without S$, and $p_1,dots,p_h$ a directed path in $S$ with $1<=h<g$. In the subgraph on $A$ and this path, split $p_i$ into an outgoing source $s_i$ and an incoming sink $t_i$. Replace each vertex of $A$ by an input, an output and an arc of length $1/(g-h)$ joining them in that order. Original arcs have length zero and use the corresponding endpoints.
][
최단 순환 길이가 $g>=3$ 이상이고 최소 피드백 정점 집합 $S$ 안에 유향 경로 $p_1,dots,p_h$가 있고 $1<=h<g$라 하자. $A=V without S$와 경로의 정점만 남긴다. $p_i$를 나가는 쪽의 출발점 $s_i$와 들어오는 쪽의 도착점 $t_i$로 나눈다. $A$의 정점마다 입구와 출구를 만들고 길이 $1/(g-h)$인 간선으로 잇는다. 원래 간선은 해당 끝점 사이에 길이 0으로 둔다.
]
#t[
For $i>=j$ any path from $s_i$ to $t_j$ uses at least $g-h$ split arcs. Indeed, closing the original walk along the path adds $i-j$ arcs, giving a nonempty closed walk of length at most the number of internal vertices plus $h$. Thus the indicated distances are at least one. Put $m=h+1$, $x_0 (v)=0$, $x_m (v)=1$ and
][
$i>=j$이면 $s_i$에서 $t_j$로 가는 경로는 입구에서 출구로 가는 간선을 $g-h$개 이상 쓴다. 원래 보행을 경로 위의 간선 $i-j$개로 닫으면 길이가 내부 정점 수에 $h$를 더한 값 이하인 양의 길이의 닫힌 보행이 되기 때문이다. 따라서 해당 거리는 1 이상이다. $m=h+1$, $x_0 (v)=0$, $x_m (v)=1$로 두고
]
$ x_j (v)=min(1,dist(\{s_j,dots,s_h\},v)) quad (1<=j<=h). $
#t[
These profiles are nondecreasing with $x_i (s_i)=0$, $x_i (t_i)=1$. For arc $v w$ of length $epsilon$, the profiles $x=x(v),y=x(w)$ obey $y_j<=x_j+epsilon$.
][
이 누적분포는 $x_i (s_i)=0$, $x_i (t_i)=1$을 만족한다. 길이가 $epsilon$인 간선 $v w$의 양 끝에 있는 분포 $x=x(v),y=x(w)$는 $y_j<=x_j+epsilon$을 만족한다.
]
#sub([One random search tree],[하나의 무작위 탐색 트리])
#t[
Use a binary search tree on $[m]=\{1,dots,m\}$, splitting each interval at its lower median and omitting that pivot in its children. The depth in nodes is at most $d=1+floor(log_2 m)$. Put $lambda=8 ln(d+1)$. At node $i$ sample offsets $a_i,b_i$ with density $f$, all independently, using
][
$[m]=\{1,dots,m\}$의 각 구간을 중앙값에서 나누고 분기점은 두 자식에서 뺀다. 가운데 두 수가 있으면 작은 쪽을 택한다. 이렇게 만든 이진 탐색 트리에서 방문할 노드 수는 $d=1+floor(log_2 m)$ 이하다. $lambda=8 ln(d+1)$로 둔다. 노드 $i$마다 다음 밀도에서 $a_i,b_i$를 뽑는다. 모든 추출은 독립이다.
]
$ f(t)=(lambda exp(-lambda(t-1/8)))/(1-exp(-lambda/8)) quad (1/8<=t<=1/4). $
#t[
Go left if $x_(i-1)>1/2+a_i$, right if $x_i<1/2-b_i$ and otherwise stop with label $R(x)=i$. The interval keeps the least $j$ with $x_j>=1/2$ until we stop. Zero entries force a label above their indices and entries of one a label at most their indices. Thus every $s_i$ gets a label above $i$ and $t_i$ one at most $i$. All searches use the same offsets.
][
$x_(i-1)>1/2+a_i$이면 왼쪽, $x_i<1/2-b_i$이면 오른쪽으로 간다. 둘 다 아니면 멈춰서 $R(x)=i$를 준다. 멈출 때까지 $x_j>=1/2$인 최소 $j$가 구간에 남는다. 값이 0인 위치보다 큰 번호를, 값이 1인 위치 이하인 번호를 얻는다. 따라서 $s_i$의 번호는 $i$보다 크고 $t_i$의 번호는 $i$ 이하다. 모든 탐색에서 같은 난수를 쓴다.
]
#t[
Write $Q(t)=PP[a_i>=t]$. Since $exp(-lambda/8)=1/(d+1)$, extending the density by zero gives $f(t)<=lambda(Q(t)+1/d)$ and
][
$Q(t)=PP[a_i>=t]$라 하자. 구간 밖에서는 밀도를 0으로 둔다. $exp(-lambda/8)=1/(d+1)$이므로 $f(t)<=lambda(Q(t)+1/d)$이고
]
$ PP[t<=a_i<t+epsilon]<=lambda epsilon (Q(t)+1/d). quad (1) $

#t[
Suppose $epsilon<1/8$. Let $p_i (x)$ be the chance of stopping immediately at node $i$ if started there. A reversal $R(x)>R(y)$ requires a first different decision. Conditional on both searches reaching $i$ the offsets there are fresh. If $y$ alone goes left, then $t<=a_i<t+epsilon$ for $t=x_(i-1)-1/2$. This forces $x_(i-1)>1/2$, so $x$ cannot go right and $Q(t)=p_i (x)$. If $x$ alone goes right, then $t<=b_i<t+epsilon$ for $t=1/2-y_i$. Here $y_i<1/2$ and $Q(t)=p_i (y)$. These events cover the reversal. Each search stops once, so its stopping probabilities summed over visited nodes have expectation one. Summing (1) over at most $d$ common visits gives
][
$epsilon<1/8$로 놓고 $i$에서 시작할 때 그 노드에서 바로 멈출 확률을 $p_i (x)$라 하자. $R(x)>R(y)$이면 처음 다른 결정을 한 노드가 있다. 두 탐색이 $i$에 도달해도 그곳의 난수 분포는 같다. $y$만 왼쪽으로 가면 $t=x_(i-1)-1/2$에 대해 $t<=a_i<t+epsilon$이다. 이때 $x_(i-1)>1/2$이므로 $x$는 오른쪽으로 갈 수 없고 $Q(t)=p_i (x)$이다. $x$만 오른쪽으로 가면 $t=1/2-y_i$에 대해 $t<=b_i<t+epsilon$이다. 이때 $y_i<1/2$이므로 $Q(t)=p_i (y)$이다. 역전은 이 두 경우에만 일어난다. 각 탐색은 한 번 멈추므로 방문한 노드의 정지 확률을 더한 값의 기댓값은 1이다. 두 탐색이 함께 방문한 최대 $d$개 노드에서 (1)을 더하면
]
$ PP[R(x)>R(y)]<=lambda epsilon (1+1+2)=4 lambda epsilon. $
#t[
This also holds for $epsilon>=1/8$ trivially. Remove arcs of decreasing label. Zero length precludes reversal at each test. Their vertices $X subset.eq A$ hit every return from $s_i$ to $t_j$ with $i>=j$. Adding the path to $A without X$ creates no cycle. Any cycle must visit the path and some two consecutive visits in cyclic order have nonincreasing indices, even for a single visit. Thus $abs(X)>=h$ by minimality of $S$. Taking expectations gives
][
$epsilon>=1/8$이면 자명하다. 번호가 내려가는 간선을 지운다. 길이가 0이면 역전이 없어 입구와 출구 사이만 잘린다. 그 정점들 $X subset.eq A$가 $i>=j$인 모든 $s_i$에서 $t_j$로의 경로를 막는다. 따라서 $A without X$에 경로를 더해도 순환이 없다. 순환은 경로를 만나야 하고, 순환을 따라 연달아 만난 두 번호가 증가하지 않는 때가 있다. 한 번만 만나도 마찬가지다. 따라서 $S$의 최소성으로 $abs(X)>=h$이다. 기댓값을 취하면
]
$ h(g-h)<=32 ln(2+floor(log_2 (h+1))) abs(A). quad (2) $
#t[
If $S$ contains a cycle, take $h=floor(g/2)$ to get the order lower bound in Theorem 1.
][
$S$에 순환이 있으면 $h=floor(g/2)$를 택해 정리 1의 정점 수 하한을 얻는다.
]

#pagebreak()
#set par(leading:t(.75em,.91em),spacing:t(.94em,1.06em))
#sec(4,[A cut bound for every retained subset],[남은 단말이 어느 집합이든 성립하는 절단 하한])
#t[
To attain the order in (2) we build a directed network with lengths and cut costs. Any path in the wrong direction has length at least one. Cutting even a fraction of the designated pairs costs proportionally to that fraction. Ordered pairs as in #link(<ckkv>)[[3]] and the interlacing construction of Lupini #link(<lupini>)[[4]] motivate the use of overlapping windows. We need a bound uniform in the subset chosen after the network is built.
][
(2)의 차수를 달성하려고 길이와 절단 비용이 있는 유향 그래프를 만든다. 순서를 거스르는 경로의 길이는 1 이상이다. 지정한 단말쌍 중 일부만 끊어도 그 비율에 비례하는 비용이 든다. #link(<ckkv>)[[3]]의 순서가 있는 단말쌍과 Lupini #link(<lupini>)[[4]]의 교차 배열을 바탕으로 겹치는 구간을 쓴다. 그래프를 만든 뒤 어느 부분집합을 택하든 성립하는 하한이 필요하다.
]
#sub([Arcs and costs],[간선과 비용])
#t[
For an integer $d>=2$, define
][
정수 $d>=2$에 대해 다음 수를 정한다.
]
$ b=16, quad L=b^(2d), quad B=L^4, quad D_j=B^(L+1-j) quad (1<=j<=L+1), quad K=D_1. $
#t[
Take all $N$ nondecreasing $d$-tuples in $[2K]$, allowing repetitions, and write $u_m=(m,dots,m)$. For $x!=y$ with $x<=y$ coordinatewise, the arc $x arrow.r y$ is undeletable of length zero. Add $u_(2K) arrow.r u_1$ of length one and cost $1/d$. To define the remaining arcs, sample $m$ uniformly in $U=\{K+1,dots,2K\}$. Independently choose nested integer intervals $I_0=[1,L],I_1,dots,I_(2d)$. At each step partition the preceding interval into $b$ consecutive equal parts and select one uniformly, with fresh randomness. Put
][
$[2K]$에서 중복을 허용해 원소 $d$개를 뽑아 오름차순으로 정렬한 모든 튜플을 택한다. 그 수를 $N$이라 하자. $u_m=(m,dots,m)$으로 쓴다. 서로 다른 $x,y$의 각 좌표에서 $x<=y$이면 길이가 0이고 지울 수 없는 간선 $x arrow.r y$를 둔다. 길이가 1이고 비용이 $1/d$인 간선 $u_(2K) arrow.r u_1$을 더한다. 나머지 간선은 다음 실험으로 정한다. $U=\{K+1,dots,2K\}$에서 $m$을 균등하게 뽑고 이와 독립으로 중첩된 정수 구간 $I_0=[1,L],I_1,dots,I_(2d)$를 고른다. 매번 앞 구간을 길이가 같은 연속 구간 $b$개로 나눈 뒤 새 난수로 하나를 균등하게 고른다.
]
$ s_i=min I_i, quad a_i=m-D_(s_i) quad (1<=i<=2d), \
 X_z=(a_(z+1),dots,a_(z+d)) quad (0<=z<=d). $
#t[
For independent uniform $z in [d]$ assign the probability of $X_z arrow.r X_(z-1)$ as its cost, combining equal arcs and omitting loops. Its length is $1/d$. All marks $a_i$ are below $2K$. Thus the total paid cost is at most $1+1/d$ and the sum of cost times length is at most $2/d$.
][
독립으로 $[d]$에서 $z$를 균등하게 뽑는다. $X_z arrow.r X_(z-1)$이 나올 확률을 그 간선의 비용으로 하고 길이는 $1/d$로 둔다. 같은 간선의 확률은 더하고 자기 고리는 뺀다. 모든 $a_i$가 $2K$보다 작다. 따라서 유료 간선의 비용 합은 $1+1/d$ 이하이고 비용과 길이의 곱의 합은 $2/d$ 이하다.
]
#t[
From $u_m$ to $u_j$ with $m>j$ the count of entries at most $j$ must rise from zero to $d$. It cannot rise along undeletable arcs and rises by at most one on a window arc. Thus any such path has length at least one.
][
$m>j$일 때 $u_m$에서 $u_j$로 가려면 $j$ 이하인 항의 수가 0에서 $d$까지 늘어야 한다. 지울 수 없는 간선에서는 이 수가 늘지 않고 구간으로 만든 간선에서는 최대 1만큼 는다. 따라서 모든 이런 경로의 길이는 1 이상이다.
]
#thm(t[Lemma 4][보조정리 4],t[
For any nonempty $T subset.eq U$ a cut separating $u_m$ from $u_(m-1)$ for every $m in T$ costs at least $max(1/d,p/2)$, where $p=abs(T)/K$.
][
공집합이 아닌 임의의 $T subset.eq U$에 대해 모든 $m in T$에서 $u_m$으로부터 $u_(m-1)$로 가는 경로를 막는 비용은 $max(1/d,p/2)$ 이상이다. 여기서 $p=abs(T)/K$이다.
])
#t[
The long paid arc must be cut since the constant tuples can move forward freely. Assume $p>=1/d$. For a fixed cut put
][
상수 튜플 사이에서는 앞으로 자유롭게 갈 수 있으므로 긴 유료 간선을 반드시 잘라야 한다. 이제 $p>=1/d$라 하자. 절단을 고정하고 다음과 같이 둔다.
]
$ F(x)=max(\{1\}union\{m in T : u_m #t[reaches][에서] x #t[][에 도달한다]\}). $
#t[
Allow empty paths. On every surviving arc $F$ is nondecreasing. Thus it is coordinatewise nondecreasing. It satisfies $F(x)<=max x$ since any higher reaching index $m$ could continue to $u_(m-1)$. In particular $F(u_m)=m$ for $m in T$.
][
길이 0의 빈 경로를 허용한다. 남은 각 간선에서 $F$는 감소하지 않으므로 좌표별로도 감소하지 않는다. $m>max x$에서 도달하면 $u_(m-1)$까지 갈 수 있으므로 $F(x)<=max x$이다. 특히 $m in T$이면 $F(u_m)=m$이다.
]

#sub([Partial windows],[항을 순서대로 넣은 구간])
#t[
At stage $i$ keep marks $a_1,dots,a_i$ and replace the rest by $m$. Write $Y_z^i$ for $F$ of the resulting window at $z$. These outputs are nondecreasing in $z$. Inserting one more mark only lowers entries, and shifting one place offsets this change. Coordinatewise comparison gives
][
$i$단계에서는 처음 $i$개 항 $a_1,dots,a_i$만 두고 나머지를 $m$으로 바꾼다. 이때 위치 $z$의 구간에 $F$를 적용한 값을 $Y_z^i$라 하자. 이 값은 $z$에 따라 감소하지 않는다. 한 항을 더 넣으면 각 좌표는 커지지 않으며 한 칸 이동하면 그 변화를 상쇄한다. 좌표별로 비교하면
]
$ Y_z^i<=Y_z^(i-1), quad Y_z^i>=Y_(z-1)^(i-1) quad (z>=1 #t[in the second inequality][은 둘째 부등식에만 필요하다]). $
#pagebreak()
#sec(5,[Counting changes after choosing the subset],[부분집합을 고른 뒤의 증가 횟수])
#t[
Independently of all choices and each other draw real thresholds $t_j$ uniformly on $[D_j / 2,D_j]$ for $1<=j<=L$. Put
][
$1<=j<=L$마다 실수 $t_j$를 $[D_j / 2,D_j]$에서 균등하게 뽑는다. 이들은 서로 독립이고 앞의 모든 선택과도 독립이다. 다음과 같이 놓는다.
]
$ W_0^i=0, quad W_j^i= #sym.hash \{0<=z<=d : Y_z^i<=m-t_j\}. $
#t[
Each sequence is nondecreasing in $j$. In one stage,
][
각 수열은 $j$에 따라 감소하지 않는다. 한 단계의 변화는
]
$ 0<=W_j^i-W_j^(i-1)<=1. quad (3) $
#t[
Indeed, counting $z>=1$ implies that $z-1$ was previously counted. For $I_i=[l,r]$ let $V_i=W_r^(i-1)-W_(l-1)^(i-1)$. Conditional on any fixed $m in T$, we have $W^0=0$ and $V_1=0$. For $i>=2$, given also all thresholds and the intervals through $I_(i-1)$, the $b$ possible variations sum to the previous sequence's variation on the parent. By (3) this is at most $V_(i-1)+1$. Induction gives
][
$z>=1$을 셌다면 직전에는 $z-1$을 셌기 때문이다. $I_i=[l,r]$에 대해 $V_i=W_r^(i-1)-W_(l-1)^(i-1)$로 둔다. $m in T$인 값을 고정하면 $W^0=0$이고 $V_1=0$이다. $i>=2$일 때 모든 문턱값과 $I_(i-1)$까지의 구간도 고정하자. 가능한 변화량 $b$개를 더하면 직전 수열의 부모 구간에서의 변화량이다. (3)에 따라 이 값은 $V_(i-1)+1$ 이하다. 귀납법으로
]
$ EE[V_i divides m in T]<=1/(b-1). $
#sub([Averaging over all indices],[모든 번호에 대한 평균])
#t[
Now use all $m in U$. Put $i(j)=#sym.hash\{i in [2d]:s_i<=j\}$. Let $cal(A)$ be the event that $W_j^(2d)=W_j^(i(j))$ for every $j$. Fix the interval chain, $z$ and $j$. Put $f(m)=Y_z^(2d)$ and $h(m)=Y_z^(i(j))$. Extend $f$ by $2K$ above $2K$. Then
][
이제 $U$의 모든 $m$을 쓴다. $i(j)=#sym.hash\{i in [2d]:s_i<=j\}$로 둔다. 모든 $j$에서 $W_j^(2d)=W_j^(i(j))$인 사건을 $cal(A)$라 하자. 구간들, $z$, $j$를 고정하고 $f(m)=Y_z^(2d)$, $h(m)=Y_z^(i(j))$로 놓는다. $2K$보다 큰 입력에서 $f$를 $2K$로 연장하면
]
$ f(m)<=h(m)<=f(m+D_(j+1)). $
#t[
Adding $D_(j+1)$ to all final marks raises every later mark to at least $m$. Telescoping over the $K$ consecutive indices gives $EE_m (h(m)-f(m))<=2D_(j+1)$. At fixed $m$ the probability that $m-t_j$ distinguishes the two outputs is at most $(2(h(m)-f(m)))/D_j$. Summing over $(d+1)L$ choices gives
][
최종 항에 모두 $D_(j+1)$을 더하면 나중에 넣은 항은 모두 $m$ 이상이 된다. 연속한 $K$개 번호에서 합을 취하면 중간 항이 소거돼 $EE_m (h(m)-f(m))<=2D_(j+1)$이다. $m$을 고정했을 때 $m-t_j$가 두 값을 구분할 확률은 $(2(h(m)-f(m)))/D_j$ 이하다. $(d+1)L$가지 경우에 대해 더하면
]
$ PP[not cal(A)]<=eta=(4(d+1)L)/B. quad (4) $

#sub([Where the count rises],[개수가 늘어나는 구간])
#t[
On $cal(A)$ with $m in T$ write $W=W^(2d)$. Before $s_1$ it vanishes. Every final output is at most $a_(2d)=m-D_(s_(2d))<=m-t_(s_(2d))$. Thus $W$ reaches $d+1$ by $s_(2d)$ and stays there. Put $s_(2d+1)=s_(2d)+1$. Every nonempty $[s_i,s_(i+1)-1]$ lies in $I_i$ by nesting, including the last singleton. On this interval $W$ agrees with $W^i$. By (3) at the right endpoint and $W_(s_i-1)>=W_(s_i-1)^(i-1)$,
][
$cal(A)$와 $m in T$가 성립할 때 $W=W^(2d)$로 두자. $s_1$ 전에는 0이다. 모든 최종 출력은 $a_(2d)=m-D_(s_(2d))<=m-t_(s_(2d))$ 이하다. 따라서 $s_(2d)$에서는 이미 $W=d+1$이고 이후에도 그대로다. $s_(2d+1)=s_(2d)+1$로 놓는다. 비어 있지 않은 구간 $[s_i,s_(i+1)-1]$은 중첩 관계에 따라 $I_i$에 속한다. 마지막 구간도 한 점이므로 마찬가지다. 이 구간에서 $W$는 $W^i$와 같다. 오른쪽 끝에서 (3)을 쓰고 $W_(s_i-1)>=W_(s_i-1)^(i-1)$을 적용하면
]
$ W_(s_(i+1)-1)-W_(s_i-1)<=1+V_i. quad (5) $
#t[
This also holds for empty intervals. Sum only over positive increments. Their number is at most the number of distinct final outputs, since an output value enters only once. Thus at least $d-sum_i V_i$ of the $d$ successive comparisons are strict increases. By (4) and the conditional expectation bound, the unconditional expected number is at least
][
빈 구간에서도 (5)는 성립한다. 증가량이 양수인 구간에 대해서만 더하자. 출력값 하나는 한 번만 집계되기 시작하므로 이런 구간 수는 서로 다른 최종 출력값 수 이하다. 따라서 연속한 $d$개 비교 중 $d-sum_i V_i$개 이상에서 값이 증가한다. (4)와 조건부 기댓값 상한에 따라 전체 증가 횟수의 기댓값은 다음 값 이상이다.
]
$ d(p-eta)-(2d p)/(b-1)>=(d p)/2. $
#t[
Here $p>=1/d$ and $d eta=4d(d+1)2^(-24d)<=1/4$. Every increase requires cutting its window arc. Averaging over $z$ proves Lemma 4.
][
$p>=1/d$이고 $d eta=4d(d+1)2^(-24d)<=1/4$를 썼다. 증가한 곳에서는 해당 간선을 잘라야 한다. $z$에 대해 평균을 취하면 보조정리 4가 나온다.
]

#pagebreak()
#sec(6,[From ordered pairs to a single cycle],[순서가 있는 단말쌍과 하나의 순환])
#sub([Making the network acyclic],[네트워크의 순환 제거])
#t[
Take $J=2K N$ transitions. Copy each vertex into layers $0,dots,J$. At each transition copy all arcs forward to the next layer, preserving cost and length. Add undeletable waits of length zero to the next copy of the same vertex. Let $a(m)$ be the initial copy of $u_m$, and $b(m)$ the final copy of $u_(m-1)$. A path from $a(m)$ to $b(j)$ for $m>=j$ has length at least one by projection.
][
$J=2K N$번의 전이를 사용한다. 각 정점을 $0,dots,J$층에 복사한다. 전이마다 간선을 다음 층으로 향하게 복사하고 비용과 길이를 유지한다. 같은 정점의 다음 층 복사본을 잇는 대기 간선은 길이가 0이며 지울 수 없다. $u_m$의 첫 복사본을 $a(m)$, $u_(m-1)$의 마지막 복사본을 $b(m)$이라 하자. $m>=j$일 때 $a(m)$에서 $b(j)$로 가는 경로를 원래 그래프에 옮기면 길이가 1 이상이다.
]
#t[
If a deletion separates $a(m)$ from $b(m)$ for every $m$ in a nonempty $T subset.eq U$, its cost is at least
][
공집합이 아닌 $T subset.eq U$의 모든 $m$에 대해 $a(m)$에서 $b(m)$으로 가는 경로를 끊는 비용은
]
$ J/2 max(1/d, abs(T)/(2K)). quad (6) $
#t[
For each tuple, the sets of indices in $T$ whose sources reach its copies only grow, by the waits. At most $N K=J/2$ transitions see a change anywhere. In each unchanged transition, surviving arcs on projection preserve set inclusion. The set at $u_m$ contains $m$, and that at $u_(m-1)$ lacks $m$, at every layer for $m in T$. Hence this transition alone cuts the demands on projection and Lemma 4 gives (6) by summation.
][
이상이다. 대기 간선이 있으므로 각 튜플의 복사본에 도달하는 출발점 번호의 집합은 층이 바뀔 때 줄지 않는다. $T$의 번호만 추적하면 어디서든 변화가 생기는 전이는 $N K=J/2$개 이하다. 변화가 없는 전이의 남은 간선을 원래 그래프에 옮기면 이 집합의 포함 관계가 유지된다. $m in T$일 때 모든 층에서 $u_m$의 집합은 $m$을 포함하고 $u_(m-1)$의 집합은 $m$을 포함하지 않는다. 따라서 이 전이 하나가 원래 그래프에서 요구한 경로를 모두 끊는다. 보조정리 4를 적용해 더하면 (6)을 얻는다.
]
#sub([Independent copies for consecutive blocks],[연속한 구간마다 붙이는 그래프])
#t[
Put $M=3J N^2$, $H=K d M$ and $R=H/K$. The layered network has at most $M$ arcs and at most $M$ vertices. For any integer $g>=H^4$, start with a directed $g$-cycle $C$. Divide it into consecutive blocks of sizes in $[H,2H]$, putting a remainder below $H$ into the last block. Within each block distribute its vertices as evenly as possible among $K$ consecutive nonempty groups in order of $m in U$. Each has size at most $2R$.
][
$M=3J N^2$, $H=K d M$, $R=H/K$로 두자. 층을 나눈 그래프의 간선 수와 정점 수는 모두 $M$ 이하다. 정수 $g>=H^4$에 대해 길이 $g$인 유향 순환 $C$를 만든다. 연속한 정점 $H$개씩 구간을 나누고 나머지는 마지막 구간에 넣어 크기를 $H$ 이상 $2H$ 이하로 맞춘다. 각 구간에서 $U$의 번호 순으로 연속한 묶음 $K$개를 만들되 크기가 최대한 고르게 한다. 각 묶음의 크기는 1 이상 $2R$ 이하다.
]
#t[
Give each block its own layered network, replacing lengths and costs by vertices. All joins below use every possible arc in the indicated direction. Each network vertex becomes an independent set of size $2H+1$. An undeletable arc joins the corresponding sets. For each paid arc $e$ of cost $c_e$ and length $ell_e$, insert a private sequence of $ceil(g ell_e)$ independent layers of width
][
각 구간에 층 구조 그래프를 하나씩 붙인다. 아래에서 두 집합을 잇는다는 말은 지정한 방향의 모든 간선을 넣는다는 뜻이다. 각 정점을 크기 $2H+1$인 독립집합으로 바꾸고 지울 수 없는 간선은 해당 집합들을 잇는다. 비용이 $c_e$, 길이가 $ell_e$인 유료 간선 $e$는 독립집합 $ceil(g ell_e)$개를 사이에 넣어 대체한다. 각 독립집합의 크기는
]
$ w_e=ceil((16 H c_e)/J). $
#t[
Join the tail through this sequence to the head by consecutive joins. For each $m$ join group $m$ through $2H$ private independent layers of size $2H+1$ to $a(m)$. Join $b(m)$ to group $m$. No other arcs are added. The digraph is simple, and deleting $C$ leaves an acyclic graph.
][
이다. 시작 집합에서 끝 집합까지 이들을 순서대로 잇는다. 각 묶음 $m$에서 크기 $2H+1$인 별도의 독립집합 $2H$개를 거쳐 $a(m)$까지 잇는다. $b(m)$에서 묶음 $m$으로 잇는다. 그 외에는 간선을 더하지 않는다. 단순 유향 그래프이며 $C$를 지우면 순환이 없다.
]

#sub([No shorter cycle],[다른 순환의 길이])
#t[
An excursion from $C$ through a network back to $C$ stays in one block and takes more than $2H$ arcs. If the ending group index is at most the starting one then (by projection and the inserted lengths) the excursion takes more than $g$ arcs. Otherwise it advances by a positive number of positions less than $2H$. On a cycle with no excursion of the former kind, count each step on $C$ as one position. Advances sum to a positive multiple of $g$. The length strictly exceeds this sum if any excursion is used. Hence $C$ is the unique shortest cycle.
][
$C$에서 네트워크를 거쳐 $C$로 돌아오는 경로는 한 구간에 머물며 간선을 $2H$개보다 많이 지난다. 끝 묶음의 번호가 시작 번호 이하이면 원래 네트워크에서 길이가 1 이상이므로 새 경로에는 간선이 $g$개보다 많다. 그렇지 않으면 $C$를 따라 1칸 이상 $2H$칸 미만 전진한 셈이다. 전자의 경로를 안 쓰는 순환에서 $C$의 간선은 한 칸으로 센다. 전진한 칸 수의 합은 양수이고 $g$의 배수다. 네트워크를 한 번이라도 거치면 길이는 이 합보다 크다. 따라서 $C$가 유일한 최단 순환이다.
]
#pagebreak()
#sec(7,[Uniqueness and size],[최소 집합의 유일성과 정점 수])
#t[
Let $Z$ meet every cycle. In one block let $T$ index the groups with a vertex of $C$ left after deleting $Z$. If $T!=emptyset$, we show that the number deleted off $C$ within this block is strictly larger than the number left on $C$ in the block. This is immediate if more than $2H$ vertices off $C$ were deleted. Otherwise every set of size $2H+1$ has a representative.
][
모든 순환과 만나는 집합을 $Z$라 하자. 한 구간에서 $Z$를 지운 뒤 $C$의 정점이 남은 묶음들의 번호 집합을 $T$라 하자. $T!=emptyset$이면 이 구간에서 $C$ 밖에서 지운 정점 수가 $C$에 남은 정점 수보다 많음을 보이자. 밖에서 $2H$개를 초과해 지웠으면 자명하다. 그렇지 않으면 크기 $2H+1$인 집합마다 적어도 한 정점이 남는다.
]
#t[
In the layered network mark as cut each paid arc for which an entire private layer was deleted. No path from $a(m)$ to $b(m)$ can remain for $m in T$. Such a path lifts, by choosing surviving representatives, to a positive closed walk through a remaining vertex of group $m$. This contradicts the definition of $Z$. Since the paid arcs have disjoint private layers, (6) gives a lower bound on the number deleted off $C$,
][
층 구조 그래프에서 전용 층 하나가 통째로 지워진 유료 간선을 잘린 것으로 표시한다. $m in T$일 때 $a(m)$에서 $b(m)$으로 가는 경로가 남을 수 없다. 남은 정점을 한 개씩 고르면 묶음 $m$의 남은 정점을 지나는 양의 길이의 닫힌 보행이 생겨 $Z$의 정의에 어긋난다. 유료 간선들의 전용 층이 서로 겹치지 않으므로 (6)에 따라 $C$ 밖에서 지운 정점 수는
]
$ (16H)/J J/2 abs(T)/(2K)=4R abs(T)>2R abs(T). $
#t[
The last quantity bounds the number left on $C$ in this block. Summing proves that $V(C)$ is the unique minimum feedback set.
][
왼쪽 값 이상이다. 오른쪽 끝은 이 구간에서 $C$에 남은 정점 수의 상한이다. 모든 구간에 대해 더하면 $V(C)$가 유일한 최소 피드백 정점 집합이다.
]
#sub([Two acyclic sets],[두 비순환 집합])
#t[
Color one vertex of $C$ and all vertices off $C$ blue except for the second entry layer of its group. Color that layer and the rest of $C$ red. Any blue cycle would have to use that entry layer, since the vertices off $C$ alone are acyclic. The red layer is isolated in red, and the red cycle vertices induce a path.
][
$C$의 정점 하나와 $C$ 밖의 정점들을 파란색으로 칠하되 그 정점의 묶음에서 들어가는 두 번째 층은 뺀다. 이 층과 나머지 $C$를 빨간색으로 칠한다. $C$ 밖에만 있는 순환은 없으므로 파란 순환은 반드시 이 진입 층을 써야 한다. 빨간 정점 사이에서 이 층은 고립되고 $C$의 빨간 정점들은 경로를 이룬다.
]
#sub([Choosing the parameters],[매개변수 선택])
#t[
Per block the internal vertices for paid arcs number at most
][
구간마다 유료 간선에 넣는 내부 정점 수는 다음과 같이 제한된다.
]
$ sum_e ((16H c_e)/J+1)(g ell_e+1)
 <=16H((2g)/d+2)+M(g+1)=O((H g)/d). $
#t[
Use the cost bounds at each transition and $M<=H/d$. The other vertices per block number $O(M H+K H^2)=O((H g)/d)$ since $g>=H^4$ and $K,d<=H$. With at most $g/H$ blocks the total is $O(g^2 / d)$.
][
각 전이의 비용 상한과 $M<=H/d$를 썼다. $g>=H^4$이고 $K,d<=H$이므로 구간당 나머지 정점 수는 $O(M H+K H^2)=O((H g)/d)$이다. 구간이 최대 $g/H$개이므로 전체 정점 수는 $O(g^2 / d)$이다.
]
#t[
Write $H_d$ for $H$. For each sufficiently large $g$ take the largest $d>=2$ with $H_d^4<=g$. Since $N<=(2K)^d$ and $log_2 K=32d times 2^(8d)$,
][
$H=H_d$로 쓰자. 큰 $g$마다 $H_d^4<=g$인 최대 $d>=2$를 택한다. $N<=(2K)^d$이고 $log_2 K=32d times 2^(8d)$이므로
]
$ ln ln g<=ln ln(H_(d+1)^4)=O(d). $
#t[
Finally restrict to the strongly connected component containing $C$. Every cycle meets $C$ and hence lies there. All claims survive restriction, completing Theorem 1.
][
끝으로 $C$가 속한 강연결 성분만 남긴다. 모든 순환이 $C$와 만나므로 이 성분 안에 있다. 따라서 결론이 유지된다. 정리 1의 증명을 마쳤다.
]

#sub([Forcing an extra layer],[한 층을 더 지우게 하는 방법])
#t[
For $k=1$ in Theorem 3, choose $C'$ so the graph above has at most $n/4$ vertices. Divide the remaining vertices evenly, up to one, among $g$ independent layers. Join all of $C$ to the first layer, each layer to the next and the last back to all of $C$. This preserves strong connectivity and adds only cycles longer than $g$. The original unique minimum set still hits all cycles. But an acyclic feedback set must miss a vertex of $C$, so must contain a whole new layer, besides at least $g$ original vertices. This costs at least $floor((3n)/(4g))$ extra. Two colors still suffice by coloring the first two new layers differently.
][
정리 3에서 $k=1$일 때 위 그래프가 정점 $n/4$개 이하를 쓰도록 $C'$를 고른다. 남은 정점을 크기 차이가 1 이하인 독립집합 $g$개로 나눠 층을 만든다. $C$ 전체에서 첫 층으로, 각 층에서 다음 층으로, 마지막 층에서 $C$ 전체로 잇는다. 강연결성이 유지되고 새 순환은 모두 $g$보다 길다. 원래의 유일한 최소 집합이 여전히 모든 순환과 만난다. 그러나 비순환 피드백 정점 집합은 $C$에서 한 정점 이상을 남겨야 하므로 원래 정점 $g$개 이상에 더해 새 층 하나를 통째로 포함해야 한다. 따라서 최소 $floor((3n)/(4g))$개가 더 필요하다. 새 층 중 처음 두 층을 서로 다른 색으로 칠하면 여전히 두 색이면 충분하다.
]
#pagebreak()
#sec(8,[A feedback set just above the girth],[최단 순환보다 조금 큰 피드백 정점 집합])
#t[
We prove the explicit bound in Theorem 2. Suppose $g>=32$, $n<=g^2 / 256$ and $s=abs(S)<=(9g)/8$. If $S$ is acyclic the result is immediate. Otherwise take a vertex $v$ on a cycle in $S$ and put $f(x)=dist_G (v,x)$, counting arcs and allowing infinity. Every arc from a finite level ends at a finite level at most one higher. The predecessor of $v$ on the cycle has distance at least $g-1$, since a shorter path followed by the last arc would contradict girth. The cycle therefore visits every level from zero to $g-1$.
][
정리 2의 첫 부등식을 보이자. $g>=32$, $n<=g^2 / 256$, $s=abs(S)<=(9g)/8$로 놓는다. $S$가 비순환이면 자명하다. 그렇지 않으면 $S$ 안의 순환 위에서 정점 $v$를 고른다. $f(x)=dist_G (v,x)$를 간선 수로 재고 도달할 수 없으면 무한대로 둔다. 유한한 거리의 정점에서 간선 하나로 가면 거리는 여전히 유한하고 최대 1만큼 증가한다. 순환에서 $v$의 직전 정점까지의 거리는 $g-1$ 이상이다. 그보다 짧은 경로에 마지막 간선을 붙이면 최단 순환 길이에 어긋나기 때문이다. 따라서 순환은 거리가 0부터 $g-1$까지인 각 층을 모두 지난다.
]
#sub([A level meeting the set once],[집합과 한 번만 만나는 층])
#t[
Consider the integers from $ceil(g/3)$ through $floor((2g)/3)$. There are at least $g/3-1$ choices. At most $s-g<=g/8$ of these levels contain two or more vertices of $S$. At least $g/8$ levels therefore contain exactly one. Among the latter choose $t$ such that
][
$ceil(g/3)$부터 $floor((2g)/3)$까지의 정수를 생각하자. 선택지는 $g/3-1$개 이상이다. 이 중 $S$의 정점이 둘 이상인 층은 최대 $s-g<=g/8$개다. 따라서 적어도 $g/8$개 층에는 $S$의 정점이 하나뿐이다. 이들 중 다음을 만족하는 층 $t$를 택한다.
]
$ Y=\{x:f(x)=t\}, quad Y inter S=\{p\}, quad abs(Y)<=(8n)/g. $
#t[
The last bound follows by averaging over disjoint levels. We will let $p$ leave $S$ while keeping the entire level $Y$ outside the new set.
][
마지막 부등식은 서로 겹치지 않는 층의 크기를 평균해 얻는다. 이제 $S$에서 $p$를 빼고 새 집합이 $Y$ 전체를 피하도록 하자.
]
#sub([A second level avoiding the first],[첫 층을 피하는 두 번째 층])
#t[
Write $A=V without S$. Take distances from $p$ in the graph induced by $A union \{p\}$. For $1<=i<=g-1$ write $X_i subset.eq A$ for the vertices at distance $i$, allowing empty levels. Every cycle here contains $p$ and visits every such level by the same predecessor argument. At most $(8n)/g$ levels meet $Y$, and at most $g/4$ have more than $(4n)/g$ vertices. Since $(8n)/g+g/4<g-1$, choose a level $X$ with neither defect.
][
$A=V without S$로 두자. $A union \{p\}$가 유도하는 그래프에서 $p$로부터의 거리를 잰다. $1<=i<=g-1$일 때 거리 $i$인 정점 집합을 $X_i subset.eq A$라 하자. 빈 층도 허용한다. 모든 순환이 $p$를 지나므로 직전 정점에 대한 같은 논증에 따라 이 층들을 전부 지난다. $Y$와 만나는 층은 최대 $(8n)/g$개이고 크기가 $(4n)/g$를 넘는 층은 최대 $g/4$개다. $(8n)/g+g/4<g-1$이므로 두 조건에 모두 걸리지 않는 층 $X$를 택할 수 있다.
]
#t[
Then $(S without \{p\}) union X$ meets every cycle. Since it misses $Y$, a cycle inside it would have to stay wholly below $t$ or wholly above $t$, counting infinity above. The lower side misses at least $g-t$ members of $S$, and the upper misses at least $t+1$. Either side thus contains at most
][
그러면 $(S without \{p\}) union X$는 모든 순환과 만난다. 이 집합은 $Y$를 피하므로 그 안의 순환은 $t$ 아래나 위 한쪽에만 있어야 한다. 무한대는 위로 센다. 아래쪽에는 $S$의 정점이 $g-t$개 이상 빠지고 위쪽에는 $t+1$개 이상 빠진다. 따라서 어느 쪽에서든 새 집합의 정점 수는
]
$ (9g)/8+(4n)/g-g/3 <g $
#t[
vertices of the new set, so neither side has a cycle. Its size is at most $s-1+(4n)/g$.
][
이므로 순환이 없다. 새 집합의 크기는 $s-1+(4n)/g$ 이하다.
]

#sub([What changes for larger sets],[집합이 클 때 필요한 조건])
#t[
When $s/g$ is large, a useful level can meet $S$ many times. Cutting return paths separately for each of those vertices would charge the same region repeatedly. Instead we maintain two properties. Every cycle missing $Y$ should use at least $g/8$ vertices outside $S$. The set $X$ should avoid $Y$, meet every cycle in $A union (Y inter S)$, and have size less than $g/8$. Then the same exchange works with $Y inter S$ in place of $p$.
][
$s/g$가 크면 한 층에서 $S$의 정점을 여러 개 만날 수 있다. 이 정점으로 돌아오는 경로를 하나씩 막으면 같은 영역의 비용을 여러 번 셀 수 있다. 그래서 두 가지를 확보한다. $Y$를 피하는 순환은 $S$ 밖의 정점을 적어도 $g/8$개 지나게 한다. 또 $X$가 $Y$를 피하면서 $A union (Y inter S)$ 안의 모든 순환과 만나고 크기가 $g/8$ 미만이게 한다. 그러면 $p$ 대신 $Y inter S$를 써서 같은 교환을 할 수 있다.
]
#t[
The next estimate adapts the metric partition methods of Even, Naor, Schieber and Sudan #link(<enss>)[[5]] and Bringmann, Fischer, Haeupler and Latypov #link(<bfhl>)[[6]]. The relevant size parameter will come from the mass of a ball about the chosen cycle.
][
다음 절에서는 Even, Naor, Schieber, Sudan #link(<enss>)[[5]]과 Bringmann, Fischer, Haeupler, Latypov #link(<bfhl>)[[6]]의 거리 분할 방법을 응용한다. 선택한 순환 위의 한 점을 중심으로 한 공의 질량으로 크기 매개변수를 정한다.
]
#pagebreak()
#sec(9,[A separator for selected cycles],[선택한 순환들을 끊는 정점 집합])
#t[
Put a probability measure $mu$ on the vertices. We may work in an induced subgraph and keep the original masses. Assign each vertex length zero or one. A walk pays the lengths after its starting vertex. Fix a family of cycles of positive length to be hit. Call a strongly connected component active if it still contains a requested cycle. Put
][
정점에 확률측도 $mu$를 둔다. 유도 부분그래프에서도 원래 질량을 유지한다. 각 정점의 길이를 0 또는 1로 두고 보행은 시작점 다음부터 길이를 합산한다. 끊으려는 순환들의 집합을 고정한다. 이들은 모두 길이가 양수라고 하자. 이런 순환이 남아 있는 강연결 성분을 활성 성분이라 부른다. 다음과 같이 놓는다.
]
$ a=ceil(g/3), quad b=floor((5g)/12), quad g>=32, quad q>=2. $
#t[
In any active component $U$ arising under vertex deletions, let $m=mu(U)$. Require $m>=1/q$ and a vertex $v$ on a requested cycle with one of two properties.
][
정점을 지우는 과정에서 나올 수 있는 임의의 활성 성분 $U$에서 $m=mu(U)$라 하자. $m>=1/q$이고 끊으려는 순환 위의 정점 $v$ 중 다음 두 조건 가운데 하나를 만족하는 정점이 있다고 가정한다.
]
#t[
*I.* In $U$ or its reversal let $f_i$ be the mass at distance less than $i$ from $v$. In one orientation $f_a>=1/q$ and $f_(b+1)<=(7m)/8$.
][
*I.* $U$ 또는 간선을 모두 뒤집은 그래프에서 $v$로부터 거리가 $i$ 미만인 정점의 질량을 $f_i$라 하자. 두 방향 중 하나에서 $f_a>=1/q$이고 $f_(b+1)<=(7m)/8$이다.
]

#t[
*II.* $mu(v)>m/4$ and every cycle through $v$ in $U$ has length at least $(3g)/4$.
][
*II.* $mu(v)>m/4$이고 $U$ 안에서 $v$를 지나는 모든 순환의 길이가 $(3g)/4$ 이상이다.
]
#thm(t[Lemma 5][보조정리 5],t[
Under these conditions, a set of length-one vertices of mass $O(L(q)/g)$ hits every requested cycle.
][
이 조건 아래 길이가 1인 정점들 중에서 질량이 $O(L(q)/g)$이고 지정한 모든 순환과 만나는 집합을 고를 수 있다.
])
#t[
If $g<200L(q)$ take all length-one vertices. Otherwise set $h=(200 ln(2+ln(2+q)))/g$, so $h ln q<=1$. Use $Z_i$ for the length-one vertices at distance exactly $i$. In case I some integer $a<=i<=b$ satisfies
][
$g<200L(q)$이면 길이가 1인 정점을 모두 택한다. 아니면 $h=(200 ln(2+ln(2+q)))/g$로 놓는다. 그러면 $h ln q<=1$이다. 거리 $i$에서 길이가 1인 정점들의 집합을 $Z_i$라 하자. I의 경우 어떤 정수 $a<=i<=b$에 대해
]
$ mu(Z_i)<=h f_i ln(m/f_i). quad (7) $
#t[
Otherwise with $u_i=ln(m/f_i)$ we have $f_(i+1)>f_i (1+h u_i)$ and hence $u_(i+1)<=(1-h/2)u_i$ by $ln(1+x)>=x/2$ on $[0,1]$. This gives
][
그렇지 않으면 $u_i=ln(m/f_i)$라 할 때 $f_(i+1)>f_i (1+h u_i)$이다. $[0,1]$에서 $ln(1+x)>=x/2$이므로 $u_(i+1)<=(1-h/2)u_i$를 얻는다. 따라서
]
$ ln(8/7)<=u_(b+1)<=ln(q) exp(-h(g/12-1)/2)<ln(8/7), $
#t[
a contradiction. For the last step use $g/12-1>=(5g)/96$ and $x/(2+x)^5<1/16$ for $x>=0$.
][
가 되어 모순이다. 마지막 부등식에는 $g/12-1>=(5g)/96$과 $x>=0$일 때 $x/(2+x)^5<1/16$을 쓴다.
]
#sub([Paying for a split],[분할 비용의 합])
#t[
Delete $Z_i$ and recurse on active components. No remaining component straddles distance $i$. An arc in the chosen orientation crossing from below to at least $i$ must land in $Z_i$. Pay (7) by assigning $h ln(m/f_i)$ times its mass to each vertex on the side below $i$. Along any vertex history the charged logarithms sum to at most $ln q$. The next component containing a charged vertex has mass at most $f_i$, and each charged $f_i$ is at least $1/q$.
][
$Z_i$를 지우고 활성 성분마다 반복한다. 남은 성분은 거리 $i$를 경계로 양쪽에 걸칠 수 없다. 선택한 방향에서 거리 $i$ 미만에서 $i$ 이상으로 건너가는 간선은 반드시 $Z_i$에 닿는다. 거리 $i$ 미만인 정점마다 그 질량의 $h ln(m/f_i)$배를 배정해 (7)의 비용을 낸다. 한 정점을 따라가면 배정된 로그들의 합은 $ln q$ 이하다. 배정을 받은 정점이 남은 다음 성분의 질량은 $f_i$ 이하이고 배정할 때마다 $f_i>=1/q$이기 때문이다.
]

#t[
In case II use either orientation. On every cycle through $v$ the predecessor of $v$ has distance at least $(3g)/4-1$, by appending the return arc to a simple shortest path. Thus $Z_i$ hits all these cycles for every $i$ in our range. Pick one of mass at most $(20m)/g$ by disjointness. After deletion no active child contains $v$, so each has mass at most $(3m)/4$. Assign $20/g$ times each vertex's mass in $U$. There are at most $1+ln(q)/ln(4/3)$ such charges along a history. Both cases strictly reduce active component size. Adding their costs gives $O(L(q)/g)$.
][
II에서는 어느 방향이든 쓴다. $v$를 지나는 각 순환에서 $v$의 직전 정점까지의 거리는 $(3g)/4-1$ 이상이다. 단순 최단 경로에 돌아오는 간선을 붙이면 알 수 있다. 따라서 범위 안의 모든 $Z_i$가 이 순환들을 다 끊는다. 층들이 겹치지 않으므로 질량이 $(20m)/g$ 이하인 층을 골라 지운다. 남은 활성 성분은 $v$를 포함하지 않으므로 각각 질량이 $(3m)/4$ 이하다. $U$의 각 정점에 질량의 $20/g$배를 배정한다. 한 정점이 이 배정을 받는 횟수는 최대 $1+ln(q)/ln(4/3)$이다. 두 경우 모두 활성 성분의 크기가 줄어든다. 비용 합은 $O(L(q)/g)$이다.
]
#pagebreak()
#sec(10,[Two applications of the separator],[두 번의 분리로 얻는 비순환 집합])
#t[
We finish Theorem 2. Assume $g<=s<=k g$ since $S$ is acyclic when $s<g$. Write $A=V without S$. Let $n L(k)<=g^2 /C$ where the absolute constant $C$ will be taken sufficiently large.
][
정리 2의 남은 부분을 보이자. $s<g$이면 $S$가 비순환이므로 $g<=s<=k g$라 가정해도 된다. $A=V without S$라 하고 충분히 큰 절대상수 $C$에 대해 $n L(k)<=g^2 /C$로 놓는다.
]
#sub([Cycles with few vertices outside the set],[집합 밖의 정점이 적은 순환])
#t[
Give every vertex length one and average the uniform measures on $V$ and $S$ with equal weights. Request all cycles with fewer than $g/8$ vertices in $A$. In an active component choose $v$ on such a cycle. The cycle meets the levels from zero to $g-1$ in both orientations. In either one we have
][
모든 정점에 길이 1을 주고 $V$와 $S$의 균등측도를 반씩 섞는다. $A$의 정점이 $g/8$개 미만인 모든 순환을 끊으려 한다. 활성 성분에서 이런 순환 위의 정점 $v$를 택한다. 어느 방향에서든 이 순환은 거리 0부터 $g-1$까지의 층을 모두 지난다. 따라서 양쪽 모두
]
$ f_a>=(a-g/8)/(2s)>=1/(12k). $
#t[
The two balls of radius $b$ have only $v$ in common, since any other common vertex yields a positive closed walk of at most $2b<g$ arcs. If $mu(v)<=m/4$ the smaller ball has mass at most $(m+mu(v))/2<=(5m)/8$. Otherwise case II applies. Use Lemma 5 with $q=12k$. We obtain a set $Y$ meeting all the requested cycles, with
][
반지름이 $b$인 두 공은 $v$에서만 만난다. 다른 공통 정점이 있다면 간선 수가 $2b<g$ 이하인 양의 길이의 닫힌 보행이 생긴다. $mu(v)<=m/4$이면 작은 공의 질량은 $(m+mu(v))/2<=(5m)/8$이다. 아니면 II가 적용된다. $q=12k$로 보조정리 5를 써서 지정한 순환과 모두 만나는 집합 $Y$를 얻는다. 이때
]
$ abs(Y)=O((n L(k))/g)<g/8, quad abs(T)=O(k L(k)), quad T=Y inter S. $
#sub([Return paths through the exceptional vertices],[선택한 정점으로 돌아오는 경로])
#t[
Now work in $G[A union T]$. Every cycle uses $T$. If there are none, take $X=emptyset$. Otherwise ask to hit all cycles here. Give length zero to $Y$ and one elsewhere. Every cycle has length above $(7g)/8$. Average the uniform measures on $V$ and $T$. Pick $v in T$ on a cycle in the active component. In either orientation $f_a>=1/(2 abs(T))$.
][
이제 $G[A union T]$에서 모든 순환을 끊는다. 각 순환은 $T$를 지난다. 순환이 없다면 $X=emptyset$으로 둔다. 있다면 $Y$에 길이 0을, 나머지에 길이 1을 준다. 각 순환의 길이는 $(7g)/8$을 넘는다. $V$와 $T$의 균등측도를 반씩 섞는다. 활성 성분 안에서 순환 위의 $v in T$를 택하면 두 방향 모두 $f_a>=1/(2 abs(T))$이다.
]

#t[
The two radius-$b$ balls again meet only at $v$. For a second common vertex $x$, joining the two paths would give a nonempty closed walk of length at most $2b$. Indeed, its length is the sum of the two distances plus the vertex length of $v$ (zero) minus that of $x$. But $2b< (7g)/8$. Use the smaller ball or case II as before, with $q=2abs(T)$. Since $L(2abs(T))=O(L(k))$ for nonempty $T$, Lemma 5 yields a set $X subset.eq A without Y$ hitting every cycle in this subgraph with
][
두 공은 이번에도 $v$에서만 만난다. 다른 공통 정점 $x$가 있다면 두 경로를 이어 길이가 $2b$ 이하인 비어 있지 않은 닫힌 보행을 만든다. 그 길이는 두 거리의 합에 $v$의 길이 0을 더하고 $x$의 길이를 뺀 값이기 때문이다. 이는 $2b<(7g)/8$에 어긋난다. $q=2abs(T)$로 두고 앞처럼 작은 공이나 II를 쓴다. $T$가 비어 있지 않을 때 $L(2abs(T))=O(L(k))$이므로 보조정리 5에 따라 이 부분그래프의 모든 순환과 만나는 $X subset.eq A without Y$를 다음 크기로 얻는다.
]
$ abs(X)=O((n L(k))/g)<g/8. $
#t[
The complement of $(S without T) union X$ is now acyclic. A cycle in the set itself would avoid $Y$ and meet $A$ fewer than $g/8$ times. This contradicts the first application. Increasing $C$ to cover the constants in both steps proves the bound.
][
이제 $(S without T) union X$의 여집합에는 순환이 없다. 이 집합 안에 순환이 있다면 $Y$를 피하면서 $A$의 정점을 $g/8$개 미만 지나므로 첫 단계에 어긋난다. 두 단계의 상수를 모두 포괄하도록 $C$를 크게 잡으면 결론이 나온다.
]

#sub([Where the size assumption enters],[정점 수 조건의 역할])
#t[
The two smallness tests do different jobs. The first leaves long cycles after assigning length zero to $Y$. The second prevents the new set from containing a cycle missed in the first step. Either test would lose its force if the corresponding set could be as large as $g$. Thus the estimate alone does not extend to all orders $n$.
][
두 번 쓰는 크기 조건은 역할이 다르다. 처음에는 $Y$의 길이를 0으로 바꾸어도 순환이 충분히 길도록 한다. 두 번째에는 첫 단계에서 놓친 순환이 새 집합 안에 들어가지 못하게 한다. 각각의 집합이 $g$만큼 커질 수 있다면 이 논증은 성립하지 않는다. 따라서 이 추정만으로는 모든 정점 수 $n$을 처리할 수 없다.
]
#pagebreak()
#sec(11,[Several disjoint shortest cycles],[정점이 겹치지 않는 여러 최단 순환])
#sub([An auxiliary digraph],[보조 그래프])
#t[
For every $k$ there is a digraph $R$ on $k$ vertices, loops allowed, with $tau(R)>=k/4$ and girth at least an integer $r>=c_0 ln(k+2)$ for an absolute $c_0>0$. For large $k$, take each ordered pair of distinct vertices independently with probability $64/k$. With positive probability both properties below hold.
][
모든 $k$에 대해 정점이 $k$개이고 $tau(R)>=k/4$이며 최단 순환 길이가 어떤 정수 $r>=c_0 ln(k+2)$ 이상인 유향 그래프 $R$이 있다. 여기서 $c_0>0$은 절대상수이고 자기 고리도 허용한다. 큰 $k$에 대해 서로 다른 정점의 순서쌍마다 독립적으로 확률 $64/k$로 간선을 넣는다. 다음 두 성질이 동시에 성립할 확률이 양수다.
]

#t[
*1.* From any set of $floor(k/4)$ vertices to any disjoint set of the same size there is an arc. The failure probability is at most $3^k exp(-(64k)/25)$, by the union bound and $floor(k/4)>=k/5$.
][
*1.* 정점 $floor(k/4)$개를 어떻게 골라도 그 집합에서 같은 크기의 서로 겹치지 않는 다른 집합으로 가는 간선이 있다. $floor(k/4)>=k/5$이고 모든 경우의 확률을 더하면 실패 확률은 $3^k exp(-(64k)/25)$ 이하다.
]

#t[
*2.* There are at most $k/8$ cycles shorter than $r=floor(ln(k)/(2ln(64)))$. Their expected number is bounded by $sum_(i=1)^(r-1) 64^i<=sqrt(k)$, so the failure probability tends to zero.
][
*2.* 길이가 $r=floor(ln(k)/(2ln(64)))$보다 짧은 순환은 최대 $k/8$개다. 그 수의 기댓값은 $sum_(i=1)^(r-1) 64^i<=sqrt(k)$로 제한되므로 실패 확률은 0으로 간다.
]

#t[
The first property excludes an acyclic set of size at least $k/2$ by taking the last and first $floor(k/4)$ vertices of a topological order. Isolate one vertex per short cycle, reducing $tau$ by at most $k/8$. For bounded $k$ use a loop at every vertex and $r=1$.
][
비순환 집합의 크기가 $k/2$ 이상이라면 위상 순서의 끝과 처음에서 각각 $floor(k/4)$개를 택해 첫 성질에 모순을 얻는다. 짧은 순환마다 정점 하나를 고립시키면 $tau$는 최대 $k/8$만큼 줄어든다. 작은 $k$에는 각 정점에 고리를 두고 $r=1$로 택한다.
]
#sub([A layer for each step],[이동을 위한 층])
#t[
Use $k$ disjoint copies from Theorem 1, indexed by $R$, occupying at most $n/4$ vertices by the choice of $C'$. Call the vertices of their respective shortest cycles $C_i$ portals. For each $i$ with positive outdegree make a separate sequence of
][
정리 1의 그래프를 $R$의 정점마다 따로 만든다. $C'$를 크게 잡아 정점을 모두 합쳐 $n/4$개 이하로 쓴다. 각 최단 순환 $C_i$의 정점을 연결점이라 하자. 나가는 간선이 있는 각 $i$에 다음 개수와 크기로 별도의 독립집합들을 둔다.
]
$ h=max(3,ceil(g/r)) quad #t[layers of width][개의 층, 각 층의 크기] quad w=floor(n/(2k h)). $
#t[
Use complete forward joins from $C_i$ through the sequence to each $C_j$ with $i arrow.r j$ in $R$. Divide the remaining vertices, at least $n/4$, evenly up to one among $g$ common layers. Join all portals through these layers back to all portals. This is feasible since $n>=4k g$ for large $g$, $h<=g$ and $w>=n/(4k h)$. The resulting digraph is simple and strongly connected.
][
$R$에서 $i arrow.r j$이면 $C_i$에서 이 층들을 거쳐 $C_j$로 잇는다. 연속한 두 집합 사이에는 앞에서 뒤로 모든 간선을 둔다. 정점이 적어도 $n/4$개 남는다. 이들을 공통 층 $g$개에 최대한 고르게 나누고 모든 연결점에서 이 층들을 거쳐 모든 연결점으로 잇는다. 큰 $g$에서 $n>=4k g$이고 $h<=g$, $w>=n/(4k h)$이므로 가능하다. 이 그래프는 단순하고 강연결이다.
]
#t[
A cycle using the common sequence takes more than $g$ arcs. On any other cycle using new layers, ignore motion inside the copies. The projection to $R$ is a positive closed walk with at least $r$ steps, each costing $h+1$ arcs. So the shortest cycles are exactly the $C_i$. Their union hits every cycle and is uniquely minimum by restriction to copies. Extend their two-colorings by using different colors on the first two layers of each sequence, coloring all other new vertices arbitrarily.
][
공통 층을 쓰는 순환의 간선은 $g$개보다 많다. 공통 층 없이 전용 층을 쓰는 순환에서 원래 그래프 안의 이동을 생략하면 $R$에서 길이 $r$ 이상의 닫힌 보행을 얻는다. 한 번 이동하는 데 간선이 $h+1$개 든다. 따라서 최단 순환은 정확히 $C_i$들이다. 합집합이 모든 순환과 만나며 각 그래프로 제한하면 최소 집합의 유일성이 나온다. 두 색을 쓰는 각 색칠을 확장할 때는 층을 이은 열마다 처음 두 층을 서로 다르게 칠하고 나머지 새 정점은 마음대로 칠한다.
]

#t[
An acyclic feedback set leaves at least one portal in each copy. The indices with a whole separate layer deleted must hit every cycle of $R$. Otherwise surviving portals and a vertex in each layer lift a cycle missing the set. The copies also require $k g$ deletions in total. Hence $tau_a>=k g+(k w)/4>=k g+n/(16 h)$. Since $ln(k+2)<=2g$ and $r>=c_0 ln(k+2)$, this proves Theorem 3.
][
비순환 피드백 정점 집합은 각 그래프에서 연결점을 하나 이상 남긴다. 전용 층이 하나라도 통째로 지워진 번호들은 $R$의 모든 순환과 만나야 한다. 아니면 남은 연결점과 각 층의 정점을 써서 이 집합과 만나지 않는 순환을 만든다. 원래 그래프들에서도 총 $k g$개 이상을 지워야 한다. 따라서 $tau_a>=k g+(k w)/4>=k g+n/(16 h)$이다. $ln(k+2)<=2g$, $r>=c_0 ln(k+2)$이므로 정리 3을 얻는다.
]

#pagebreak()
#sec(12,[Scope and references],[결과의 범위와 참고문헌])
#t[
Theorem 1 determines an extremal order up to absolute constants. The relation between $d$ and $g$ is especially costly. Even at $d=2$, $log_2 K=4","194","304$ and one needs $g>=H^4$. The finite checks exercise small parts of the proofs using reduced parameters. The proofs are independent of those checks.
][
정리 1은 상수배 범위에서 극값의 차수를 정한다. 특히 $d$와 $g$의 관계 때문에 예가 매우 커진다. $d=2$만 해도 $log_2 K=4","194","304$이고 $g>=H^4$가 필요하다. 계산 검사는 매개변수를 줄여 증명의 일부 단계를 확인한다. 증명은 계산에 의존하지 않는다.
]

#t[
The examples explain a limitation of using a minimum feedback set as one color class. Forcing a cycle inside that particular set still allows two acyclic colors. To rule out all partitions into two acyclic sets is a stronger requirement. Our estimates leave open whether the double logarithm is necessary in the general exchange bound. They also leave open the optimal loss of directed low-diameter decomposition.
][
최소 피드백 정점 집합을 한 색으로 쓰는 방법에는 한계가 있다. 예에서 보듯 그 집합 안에 반드시 순환이 있어도 다른 방식으로 두 비순환 집합을 만들 수 있다. 어떤 두 집합으로도 비순환 분할을 할 수 없다는 조건은 더 강하다. 일반적인 교환 비용에서 이중로그 인자가 필요한지와 유향 저지름 분해의 최적 손실은 이 결과만으로 결정되지 않는다.
]
#sub([Ordered cuts in prior work],[순서를 정한 절단 문제의 선행 연구])
#t[
Theorem 4 of #link(<ckkv>)[[3]] gives a logarithmic bound by randomized rounding. Lupini #link(<lupini>)[[4]] uses strictly interlacing tuples, Ramsey theory and minimax for an iterated-logarithm lower bound on the full demand pattern. The count of entries below a threshold is related. Here coordinatewise arcs force monotonicity, and nested windows handle every retained subset with the same costs. We found no earlier double-logarithmic rounding bound for these directed ordered demands or matching simultaneous estimate in the literature we checked. Priority remains unverified.
][
#link(<ckkv>)[[3]]의 정리 4는 무작위 반올림으로 로그 상한을 준다. Lupini #link(<lupini>)[[4]]는 두 튜플의 항이 엄격히 교차하는 배열과 램지 이론, 최소최대 정리로 전체 단말쌍에 반복로그 하한을 보였다. 문턱값 이하인 항을 세는 발상은 서로 가깝다. 여기서는 좌표별 비교 간선으로 단조성을 강제하고 구간을 차례로 좁혀 같은 비용으로 모든 부분집합을 다룬다. 조사한 문헌에서는 단말 순서로 방향을 정한 이 문제의 이중로그 반올림 상한이나 보조정리 4와 같은 동시 추정을 찾지 못했다. 선후 관계는 확정하지 않았다.
]
#sub([References],[참고문헌])
#block[
  #set par(justify:false,leading:.69em,spacing:1.05em,hanging-indent:1.65em)
  #set text(font:("Libertinus Serif","New Computer Modern"),size:11.8pt,lang:"en")
  \[1\] #h(.26em) Peter Keevash, Zhentao Li, Bojan Mohar and Bruce Reed.
  _Digraph Girth via Chromatic Number._ SIAM Journal on Discrete Mathematics 27 (2013), 693-696.
  #link("https://doi.org/10.1137/120875892")[DOI 10.1137/120875892].
  #link("https://people.maths.ox.ac.uk/keevash/papers/digraph-girth-chromatic-journal.pdf")[Full text], Theorems 1 and 2. <klmr>

  \[2\] #h(.26em) Irena Rusu.
  _Min (a)cyclic feedback vertex sets and min ones monotone 3-SAT._ Theoretical Computer Science 771 (2019), 23-38.
  #link("https://doi.org/10.1016/j.tcs.2018.11.009")[DOI 10.1016/j.tcs.2018.11.009].
  #link("https://arxiv.org/pdf/1809.01998")[Full text], Section 1. <rusu>

  \[3\] #h(.26em) Chandra Chekuri, Sudeep Kamath, Sreeram Kannan and Pramod Viswanath.
  _Delay-Constrained Unicast and the Triangle-Cast Problem._ IEEE ISIT 2015, 804-808.
  #link("https://doi.org/10.1109/ISIT.2015.7282566")[DOI 10.1109/ISIT.2015.7282566].
  #link("https://chekuri.cs.illinois.edu/papers/CKKV15.pdf")[Full version]. <ckkv>

  \[4\] #h(.26em) Martino Lupini.
  _Unbounded integrality gaps for skew multicut and directed linear cut._ Zenodo (2026).
  #link("https://doi.org/10.5281/zenodo.25157468")[DOI 10.5281/zenodo.25157468].
  Theorem 1.1 and Section 2. <lupini>

  \[5\] #h(.26em) Guy Even, Joseph Naor, Baruch Schieber and Madhu Sudan.
  _Approximating Minimum Feedback Sets and Multicuts in Directed Graphs._ Algorithmica 20 (1998), 151-174.
  #link("https://doi.org/10.1007/PL00009191")[DOI 10.1007/PL00009191].
  #link("https://people.csail.mit.edu/madhu/papers/1995/fes-journ.pdf")[Full text]. <enss>

  \[6\] #h(.26em) Karl Bringmann, Nick Fischer, Bernhard Haeupler and Rustam Latypov.
  _Near-Optimal Directed Low-Diameter Decompositions._ ICALP 2025, Article 35.
  #link("https://doi.org/10.4230/LIPIcs.ICALP.2025.35")[DOI 10.4230/LIPIcs.ICALP.2025.35].
  #link("https://arxiv.org/pdf/2502.05687v1")[arXiv version], Lemmas 2.5 and 2.6. <bfhl>
]
  ]
}
