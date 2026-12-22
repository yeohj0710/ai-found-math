#let ko = sys.inputs.at("lang", default:"en") == "ko"
#let tr(e,k) = if ko { k } else { e }
#let title-e = "Run-length grammars and unary outputs"
#let title-k = "반복 규칙 문법과 단일문자 출력"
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
#let ds = math.op("dist")
#let val = math.op("val")
#let wt = math.op("wt")

#titleblock(tr(title-e,title-k),[#tr[Approximating the smallest grammar with and without power rules][반복을 한 규칙에 적을 때와 연결만 허용할 때의 최소 문법]],tr[22 December 2026][2026년 12월 22일])
#abstract(tr[
Let $G$ be the smallest run-length grammar size and $L=1+ln(n/G)$⁠. We construct a run-length grammar of size $O(G sqrt(L) ln(2+L))$ in polynomial time. For ordinary grammars we isolate the cost of producing a set of unary words in a common grammar. A polynomial-time approximation of ratio $o((log n)/(log log n))$ exists for general words exactly when it exists for this simultaneous unary problem with explicit input.
][
길이 $n$⁠의 문자열에서 반복 규칙을 허용한 최소 문법의 크기를 $G$⁠라 하고 $L=1+ln(n/G)$⁠로 놓는다. 크기가 $O(G sqrt(L) ln(2+L))$⁠인 반복 문법을 다항 시간에 만든다. 연결 규칙만 허용할 때는 한 글자를 여러 길이로 반복한 문자열들을 문법 하나로 만드는 비용을 분리한다. 이 문제와 일반 문자열의 최소 문법 문제에서 $o((log n)/(log log n))$⁠의 근사비를 다항 시간에 달성할 수 있는 조건이 서로 같음을 보인다.
])
#section(none,tr[Main results][주요 결과])
#tr[
Let $T$ be an explicit nonempty word of length $n$⁠. An ordinary straight-line grammar builds it by concatenation. Its size is the sum of all right-hand side lengths, including the start rule. A run-length grammar can also use $X -> Y^k$ at cost two. Write $g$ and $G$ for the respective minimum sizes, so $G<=g$⁠. Put
][
길이 $n>=1$⁠인 원문 $T$⁠가 주어진다. 일반 직선형 문법은 문자를 이어 붙여 원문을 만든다. 시작 규칙을 포함한 모든 규칙의 우변 길이 합으로 크기를 잰다. 반복 문법은 $X -> Y^k$⁠도 쓸 수 있고 이 규칙의 비용은 2다. 두 최소 크기를 각각 $g$⁠와 $G$⁠라 하면 $G<=g$⁠이다. 다음 함수를 쓴다.
]
$ L(x)=1+ln(n/x), quad F(x)=sqrt(L(x)) ln(2+L(x)). $
#boxnote[
#step(tr[Theorem 1 (Run-length grammar).][정리 1 (반복 문법).]) #tr[There is a deterministic polynomial-time algorithm producing a run-length grammar of size $O(G F(G))$⁠. The algorithm needs neither optimum.][결정적 다항 시간 알고리즘으로 크기가 $O(G F(G))$⁠인 반복 문법을 구할 수 있다. 두 최솟값 모두 입력으로 받을 필요가 없다.]]

#tr[
A simultaneous unary instance asks for one ordinary grammar with outputs $a^e$ for all lengths $e$ in a finite set $cal(E)$⁠, paying one additional unit per output. Its input size is $sum_(e in cal(E)) e$⁠. Let $rho$ be a nondecreasing approximation ratio for these instances.
][
여러 길이의 단일문자 문법 문제에서는 유한집합 $cal(E)$⁠의 모든 $e$⁠에 대해 $a^e$⁠를 뽑아낼 수 있는 일반 문법 하나를 구한다. 출력마다 비용 1을 더한다. 입력 크기는 $sum_(e in cal(E)) e$⁠이다. 이 문제에 대한 비감소 근사비를 $rho$⁠라 하자.
]
#boxnote[
#step(tr[Theorem 2 (Ordinary grammar).][정리 2 (일반 문법).]) #tr[A polynomial-time unary algorithm of ratio $rho$ gives a polynomial-time ordinary grammar of size][단일문자 문제에 근사비 $rho$⁠의 다항 시간 알고리즘이 있으면 다음 크기의 일반 문법을 다항 시간에 만들 수 있다.]
$ O(G F(G)+g rho(n)). $
#tr[In particular, a polynomial-time approximation of ratio $o(frac(log n,log log n))$ exists for arbitrary words if and only if it exists for simultaneous unary instances. Binary words suffice for the reverse implication.][따라서 일반 문자열에서 근사비 $o(frac(log n,log log n))$⁠를 다항 시간에 달성할 수 있는 조건은 여러 길이의 단일문자 문제에서 그 근사비를 달성할 수 있는 조건과 같다. 역방향에는 이진 문자열만 필요하다.]]
#sub[When long powers are absent][긴 반복이 없는 경우]

#tr[
If no nonempty $X$ has $X^1024$ occurring in $T$⁠, the first construction already produces an ordinary grammar. More generally, the only additional subproblems have a total explicit input length of $O(n)$⁠. The ordinary optimum bounds the sum of their optima, even if their repeated words overlap or nest.
][
어떤 비어 있지 않은 문자열 $X$⁠에 대해서도 $X^1024$⁠가 원문에 나타나지 않으면 첫 번째 구성으로 일반 문법까지 얻는다. 일반적인 경우에도 추가로 푸는 문제들의 입력 길이 합은 $O(n)$⁠이다. 대상 반복이 서로 겹치거나 포개져도 이 문제들의 최소 비용 합은 $O(g)$⁠이다.
]
#localnote[#tr[The second theorem isolates the cost of spelling out long powers. It leaves constant-factor approximation open in both models.][정리 2는 긴 반복을 연결 규칙으로 만드는 비용을 분리한다. 두 문법 모두 상수배 근사 가능성은 열려 있다.]]

#tr[
The proof was found by an AI system (GPT-6.3 Astra) working for the author. A second AI system (Claude Opus 5.6) re-derived both theorems step by step and wrote separate programs for the partitions, the periodic part and the covering step. It found a missing case in Section 17, which is repaired here in the text and in the code. It did not reimplement the full construction. No human expert has verified the argument, and there is no formal proof.
][
저자를 위해 작업한 AI(GPT-6.3 Astra)가 증명을 찾았다. 두 번째 AI(Claude Opus 5.6)가 두 정리를 단계마다 다시 유도하고 분할, 주기, 묶음 선택 단계를 시험하는 프로그램을 따로 작성했다. 이 과정에서 17절에 빠진 경우가 하나 나와 본문과 코드에 모두 보충했다. 전체 구성을 새로 구현하지는 않았다. 아직 어떤 전문가도 이 논증을 확인하지 않았고, 형식 증명도 없다.
]

#hd[1][The two cost models][문법의 비용과 선행 결과]

#tr[
Each variable has one rule referring to letters and earlier variables. Expansions are nonempty. A power rule repeats one symbol $k>=2$ times. An entire string may also be written literally, so $1<=G<=g<=n$⁠. We can binarize concatenations and suppress unit aliases with constant cost overhead, using a single terminal vertex per letter. A vertex denotes a word, and an occurrence of that vertex denotes an interval in the unfolded tree. The same vertex may have many occurrences.
][
변수마다 규칙이 하나 있고 문자와 앞선 변수만 참조한다. 모든 전개 결과는 비어 있지 않다. 반복 규칙은 기호 하나를 $k>=2$⁠번 잇는다. 원문을 그대로 적을 수도 있어 $1<=G<=g<=n$⁠이다. 같은 문자는 정점 하나로 합치고 연결을 이항 연산으로 바꾸며 다른 변수 하나만 가리키는 규칙은 없앤다. 비용은 상수배 이내로 늘어난다. 정점은 문자열을 나타낸다. 전개 트리에서 그 정점이 등장하는 구간은 여러 곳일 수 있다.
]
#sub[Known bounds and the question here][알려진 상한과 이 연구의 질문]

#tr[
One direction of Theorem 2 is known. Charikar et al. #ref(1) reduced producing many unary lengths to the smallest grammar problem, so a better grammar approximation gives a better one for unary lengths. Theorem 2 supplies the converse at ratios $o(frac(log n,log log n))$⁠. Logarithmic approximations for ordinary grammars include #ref(1), #ref(2) and the recompression algorithm of Jeż #ref(10). For the Greedy algorithm Hucke #ref(11) proves that the ratio is $Omega(frac(log n,log log n))$ in the worst case. Kociumaka, Navarro and Prezza #ref(3) give run-length size $O(delta L(delta))$⁠, where $delta$ is the maximum number of distinct length-$k$ factors divided by $k$⁠. Since $delta=O(G)$⁠, this implies $O(G L(G))$ with shifted logarithms. Our comparison is with $G$ itself. When $delta$ is small their bound can still be preferable.
][
정리 2의 두 방향 중 하나는 이미 알려져 있다. Charikar 등 #ref(1)⁠은 여러 길이의 단일문자 문제를 최소 문법 문제로 바꾸는 방법을 제시했다. 그래서 문법의 근사비를 낮추면 단일문자 문제의 근사비도 낮아진다. 정리 2는 근사비가 $o(frac(log n,log log n))$⁠일 때 그 반대 방향을 증명한다. 일반 문법의 로그 근사에는 #ref(1), #ref(2)⁠와 재압축을 쓰는 Jeż의 알고리즘 #ref(10)⁠이 있다. Hucke #ref(11)⁠는 Greedy 알고리즘의 근사비가 최악의 경우 $Omega(frac(log n,log log n))$⁠임을 증명했다. Kociumaka, Navarro, Prezza #ref(3)⁠는 반복 문법의 크기를 $O(delta L(delta))$⁠로 제한했다. $delta$⁠는 길이 $k$⁠인 서로 다른 부분문자열 수를 $k$⁠로 나눈 값의 최댓값이다. $delta=O(G)$⁠이므로 이 결과에서 $O(G L(G))$⁠가 나온다. 여기서는 $G$ 자체에 대한 근사비를 구한다. $delta$⁠가 작을 때는 기존 상한이 더 낮을 수 있다.
]

#tr[
We use the restricted local parsing of Kociumaka, Navarro and Olivares #ref(4) as a starting point. Our analysis permits arbitrary bases in an input grammar, including nonprimitive words, as in the general setting of Navarro and Pacheco #ref(5). A recent exact algorithm #ref(6) concerns a different time bound. A companion manuscript #ref(7) obtains an ordinary approximation of order $frac(L(g),ln(2+L(g)))$ directly. Below we give the full argument for a converse reduction at that scale. A literature search run with AI up to 22 December 2026 found no earlier proof of Theorem 1 or of this converse. It cannot establish priority.
][
분할은 Kociumaka, Navarro, Olivares #ref(4)⁠의 국소 파싱에서 출발한다. Navarro와 Pacheco #ref(5)⁠가 다룬 일반 반복 문법처럼 입력 문법에서 이미 반복된 문자열도 반복 규칙의 밑으로 허용한다. 최근의 정확 알고리즘 #ref(6)⁠은 시간 조건이 다르다. 함께 공개한 원고 #ref(7)⁠은 일반 문법의 근사비 $O(frac(L(g),ln(2+L(g))))$⁠를 직접 구한다. 여기서는 그 수준을 더 낮추는 데 필요한 역방향 환원을 독립적으로 증명한다. 2026년 12월 22일까지 AI로 문헌을 찾아보았으나 정리 1이나 이 역방향을 먼저 증명한 글은 나오지 않았다. 이 조사만으로 최초라고 확정할 수는 없다.
]
#sub[A binary encoding][이진 문자열로의 변환]

#tr[
For distinct positive lengths $e_1,...,e_m$ write $b a^(e_1) b ... b a^(e_m) b$⁠, with one $b$ between successive runs. A simultaneous grammar plus $O(m)$ symbols generates it. Conversely, at each binary vertex generate the lengths of its initial and final runs of $a$⁠, and the sum of the two runs touching at its split. A lowest vertex containing both bounding letters of any desired run records that length. Omit zeros. This converts any grammar at constant overhead, including all $m$ handles, since each distinct positive target occurs in the recorded list.
][
서로 다른 양의 길이 $e_1,...,e_m$⁠에 대해 각 반복 사이와 양 끝에 $b$⁠를 하나씩 넣어 $b a^(e_1) b ... b a^(e_m) b$⁠를 만든다. 공동 문법에 $O(m)$⁠개 기호를 더하면 된다. 반대로 이항 문법의 각 정점에서 맨 앞과 끝의 $a$ 반복 길이와 분할점에서 맞닿은 두 반복 길이의 합을 만든다. 원하는 반복 양쪽의 $b$⁠를 모두 담는 가장 아래 정점에서 그 길이를 얻는다. 0은 생략한다. 서로 다른 모든 길이가 이 목록에 들어 있어 출력 $m$⁠개의 비용까지 상수배로 제한된다.
]

#sub[Why sharing lengths matters][서로 다른 길이를 함께 만드는 이유]

#tr[
For $cal(E)={q+1,...,q+m}$⁠, first double and add to build $a^q$ using $O(1+log q)$ symbols. Then append one $a$ per length. The total is $O(m+log q)$⁠. Rebuilding a binary expansion for each output can use $Theta(m log q)$ symbols for $m<=q$⁠. The reduction must preserve savings of this kind across all the periodic parts of a general word.
][
$cal(E)={q+1,...,q+m}$⁠이라 하자. 두 배로 늘리거나 문자 하나를 붙이는 방법으로 $O(1+log q)$⁠개 기호를 써서 $a^q$⁠를 만든다. 이후 길이마다 $a$⁠를 하나씩 붙이면 총비용은 $O(m+log q)$⁠이다. 길이마다 이진 전개를 새로 만들면 $m<=q$⁠에서 $Theta(m log q)$⁠개 기호를 쓸 수 있다. 일반 문자열의 반복을 모을 때도 이렇게 절약한 비용을 보존해야 한다.
]
#hd[2][A reduction with a free integer parameter][간격을 조절하는 환원]

#tr[
A string attractor is a set of text positions such that each nonempty substring has an occurrence meeting the set #ref(8). Let $gamma$ be the minimum size. In a binary graph with powers, mark a fixed occurrence of each terminal, the last letter before each binary split and the last letter of the first copy at each power rule. A factor inside one child descends to it. A factor crossing copies can be shifted by whole copies to cross the first seam. These sites therefore suffice. In particular $delta<=gamma=O(G)$⁠, by counting the at most $k$ length-$k$ windows per site.
][
문자열 어트랙터는 원문에 표시한 위치의 집합이다. 모든 비어 있지 않은 부분문자열이 표시를 지나는 곳에 한 번 이상 나타나야 한다 #ref(8). 그 최소 크기를 $gamma$⁠라 하자. 반복을 허용한 이항 그래프에서 각 정점의 등장 구간을 하나씩 잡고, 문자 정점의 위치와 이항 분할 직전 문자, 반복 규칙의 첫 사본 끝 문자를 표시한다. 자식에 포함된 조각은 그 자식으로 내려간다. 여러 사본에 걸친 조각은 사본 단위로 옮겨 첫 경계를 지나게 할 수 있다. 따라서 이 표시들로 충분하다. 표시를 지나는 길이 $k$⁠의 구간이 최대 $k$⁠개라서 $delta<=gamma=O(G)$⁠이다.
]
#boxnote[
#step(tr[Proposition 3 (Cost before choosing the stride).][명제 3 (간격을 선택하기 전의 비용).]) #tr[Put $A=gamma L(gamma)$⁠. For every integer $2<=b<=2+ceil(log_2 n)$ construct rules of total size][$A=gamma L(gamma)$⁠로 둔다. 정수 $2<=b<=2+ceil(log_2 n)$⁠마다 아래 크기의 규칙을 만들 수 있다.]
$ O(A/b+G b ln^2(2+b)) quad + quad cal(P). $
#tr[Here $cal(P)$ is the cost of the selected high powers. It is $O(G)$ with power rules. For ordinary rules the sum of the unary optima is $O(g)$ and each unary input has length at most $n$⁠.][$cal(P)$⁠는 긴 반복의 비용이다. 반복 규칙을 쓰면 $O(G)$⁠이다. 일반 규칙을 쓰면 단일문자 문제들의 최소 비용 합이 $O(g)$⁠이고 각 입력 길이는 $n$ 이하이다.]]
#sub[Where the savings enter][비용을 줄이는 세 단계]

#tr[
Sample a nested partition every $b$ steps. The number of sampled names is small, yet expanding each name directly can be expensive. First isolate long periodic blocks and charge their lengths jointly by primitive period class. Second, group many usable ends of a row under one source word. The unknown optimum witnesses a small family of sources. We find another family using two tries. Third, subdivide each purchased source once, so overlapping uses can end at different cuts without paying for a new derivation each time.
][
중첩된 분할에서 $b$⁠단계마다 한 번씩 블록 이름을 기록한다. 이름 수가 적어도 이름마다 직접 전개하면 비용이 커진다. 먼저 긴 반복을 분리하고, 기본 주기가 같은 반복의 길이를 한꺼번에 계산한다. 다음으로 블록열의 끝부분을 만들 수 있는 여러 조각을 출처 문자열 하나로 묶는다. 최적 문법에 출처가 적게 필요하다는 사실을 이용해 두 접두사 트리에서 실제로 쓸 출처를 고른다. 마지막으로 출처마다 한 번씩 경계를 나눈다. 여러 곳에서 다른 길이로 잘라 쓸 때 공통 규칙을 재사용한다.
]
#localnote[#tr[All cuts are positions between letters, numbered from 0 to $n$⁠. The distance between two cuts is the length of the text between them. Unless stated otherwise, lengths refer to original characters.][경계에는 처음부터 끝까지 0에서 $n$⁠까지 번호를 매긴다. 두 경계 사이의 거리는 그 사이의 문자 수다. 따로 단위를 밝히지 않은 길이는 원문 글자 수를 뜻한다.]]

#sub[Proof guide][증명의 순서]

#tr[
Sections 3 and 4 give the partitions. Sections 5 to 7 concern the periodic subproblems alone. Sections 8 to 11 show which source words would suffice if we knew an optimum grammar. Section 12 recovers usable sources without knowing that grammar. Sections 13 to 17 build actual rules and reconcile the overlaps. Section 18 adds the costs. The two independent uses of the optimum graph are important. It bounds the unary work once, and the number of source words once. It is never reconstructed.
][
3절과 4절에서 분할을 만든다. 5절부터 7절은 반복 길이만 다룬다. 8절부터 11절은 최적 문법을 안다면 어떤 출처가 충분한지 보인다. 12절은 최적 문법 없이 출처를 찾는 방법이다. 13절부터 17절까지 실제 규칙을 만들고 서로 겹치는 조각을 처리한다. 18절에서 비용을 합산한다. 최적 문법 그래프는 반복 길이의 비용과 출처 수를 각각 제한하는 데만 쓴다. 알고리즘이 이 그래프를 알아낼 필요는 없다.
]

#hd[3][Nested partitions][중첩 분할]

#tr[
At step $j>=0$ put $s_j=(3/2)^j$ and $u_j=floor(s_j)$⁠. Start with $P_0$ consisting of single letters. In each pass a block is active when it has at most $u_j$ original letters. Inactive blocks pass through alone. New labels are ordered lists of child labels, including singletons, interned within each partition. In particular a label determines the entire earlier sequence of cuts within it.
][
$j>=0$⁠에서 $s_j=(3/2)^j$⁠, $u_j=floor(s_j)$⁠라 하자. 첫 분할 $P_0$⁠은 문자 하나씩 나눈다. 각 과정에서 원문 길이가 $u_j$ 이하인 블록만 활성 상태다. 나머지는 혼자 다음 분할로 넘어간다. 같은 분할에서 자식 이름의 순서열이 같을 때에만 같은 새 이름을 부여한다. 자식이 하나인 경우도 기록한다. 따라서 한 이름에서 그 안의 이전 경계를 모두 읽을 수 있다.
]
#boxnote[
#step(tr[Run pass.][반복 병합.]) $P_j -> I_j$ \
#tr[Merge each maximal run of equal active labels. After recomputing activity, adjacent active labels are different.][같은 활성 이름이 연속하면 최대한 길게 묶는다. 활성 여부를 다시 정하면 이웃한 활성 블록은 이름이 서로 다르다.]
#v(5pt)
#step(tr[Group pass.][그룹 병합.]) $I_j -> P_(j+1)$ \
#tr[Fix a total order on the active labels. In each active stretch retain both ends, and cut immediately before each strict internal local minimum of rank. Merge between cuts.][활성 이름에 전체 순위를 매긴다. 활성 블록이 이어진 구간에서 두 끝을 남기고, 양쪽 이웃보다 순위값이 작은 내부 블록 바로 앞에 경계를 둔다. 경계 사이를 합친다.]]
#sub[Lemma 4. Density and locality][보조정리 4. 밀도와 국소성]

#tr[
An interval of $x>=1$ letters meets at most $9(1+x/s_j)$ blocks of $P_j$ or $I_j$⁠, counting positive overlap. If its count at $P_j$ is $N_j$⁠, at most $f<=2+x/s_j$ interim blocks meeting it are inactive. A portion of $t$ active blocks meets at most $t/2+1$ groups, since successive internal minima are separated. There are at most $f+1$ portions. Thus
][
문자 $x>=1$⁠개로 이루어진 구간과 한 글자 이상 겹치는 $P_j$ 또는 $I_j$ 블록 수는 $9(1+x/s_j)$ 이하이다. $P_j$⁠에서 그 수를 $N_j$⁠라 하자. 구간과 만나는 중간 블록 중 비활성 블록 수는 $f<=2+x/s_j$⁠이다. 활성 블록 $t$⁠개가 이어진 부분은 극소가 이웃할 수 없어 최대 $t/2+1$⁠개 그룹과 만난다. 이런 부분은 $f+1$⁠개 이하다. 따라서
]
$ N_(j+1)<=f+(N_j-f)/2+f+1 <= N_j/2 +4+3x/(2s_j). $
#tr[
This proves the claim by induction. For $P_j$ and $I_j$ respectively use locality radii $r_j$ and $r'_j$⁠, where
][
이를 귀납하면 밀도 상한을 얻는다. $P_j$⁠와 $I_j$⁠에 각각 아래 국소성 반경 $r_j$⁠와 $r'_j$⁠를 쓴다.
]
$ r_0=0, quad r'_j=r_j+u_j, quad r_(j+1)=r_j+3u_j<=6s_(j+1). $
#tr[
In equal fragments all cuts through that pass agree at distances at least the given radius from both ends. At an old cut, looking $u_j$ each way suffices to identify active neighbors or detect inactivity. To decide on a group cut one needs one interim neighbor on the left and at most two on the right. This uses another $2u_j$⁠. Earlier cuts and letters identify any whole active label being compared. This proves locality inductively, without reading the far end of a long inactive block.
][
같은 조각에서 양 끝까지의 거리가 해당 반경 이상인 곳은 그 단계까지의 경계가 모두 같다. 이전 경계에서 양쪽을 $u_j$⁠만큼 보면 이웃이 비활성인지 알 수 있고 활성이면 그 이름도 안다. 그룹 경계는 왼쪽 중간 블록 하나와 오른쪽 두 개까지 보면 되므로 $2u_j$⁠를 더 쓴다. 이전 경계와 문자로 비교할 활성 이름을 복원할 수 있다. 긴 비활성 블록의 먼 끝을 읽지 않고도 귀납이 성립한다.
]

#hd[4][Ranks and sampled levels][순위와 표본 단계]

#tr[
There are $O(min((k+1)gamma,1+n/s_j))$ distinct consecutive $k$-tuples of labels at either pass. Enlarge a tuple by its locality radius at each end and move it to an occurrence meeting an attractor site. At most $k$ windows actually contain that site, and by density only $O(1)$ more start or end within the margin. If enlargement is impossible at a text end, density there gives $O(1)$ choices. The other bound counts every block. Splitting the sum at $s_j=n/gamma$ gives $O(A)$ labels overall and $O(gamma+A/b)$ at multiples of $b$ through the first sampled scale at least $n$⁠. The final partition has at most 18 blocks.
][
각 분할에서 연속한 이름 $k$⁠개의 서로 다른 열은 $O(min((k+1)gamma,1+n/s_j))$⁠개다. 해당 열을 양쪽으로 국소성 반경만큼 늘려 어트랙터 표시를 지나는 곳으로 옮긴다. 표시를 포함하는 열은 최대 $k$⁠개다. 여백 안에서 시작하거나 끝나는 열은 밀도 상한에 따라 $O(1)$⁠개뿐이다. 원문 끝에서 늘리지 못하는 경우도 $O(1)$⁠개다. 나머지 상한은 블록 전체를 센다. $s_j=n/gamma$⁠에서 합을 나누면 전체 이름 수는 $O(A)$⁠이다. $b$⁠의 배수에서 처음으로 크기가 $n$ 이상이 되는 단계까지 뽑으면 $O(gamma+A/b)$⁠개다. 마지막에는 블록이 18개 이하로 남는다.
]
#sub[Suppressing groups with many children][자식이 많은 그룹의 비용 제한]

#tr[
For each distinct active interim window of length $k>=3$ put weight $w_k=k floor(k/4)!$ on each of two events. Its first $ceil(k/2)$ ranks increase strictly, or its last $ceil(k/2)$ decrease strictly. A group satisfies at least one event since its internal ranks have no strict valley. Under uniform order each event has probability at most $frac(1,ceil(k/2)!)$⁠. The series $sum_(k>=3) frac((k+1)w_k,ceil(k/2)!)$ converges. Thus over all steps the sum of $w_k$ for distinct groups is $O(A)$ for suitable orders.
][
길이 $k>=3$⁠인 활성 중간 블록열마다 두 사건에 각각 가중치 $w_k=k floor(k/4)!$⁠을 준다. 앞 $ceil(k/2)$⁠개의 순위가 엄격히 증가하거나 뒤 $ceil(k/2)$⁠개가 엄격히 감소하는 사건이다. 그룹 안쪽에는 극소가 없어 둘 중 하나는 성립한다. 균등한 순위에서 각 확률은 $frac(1,ceil(k/2)!)$ 이하이다. 급수 $sum_(k>=3) frac((k+1)w_k,ceil(k/2)!)$⁠가 수렴하므로 순위를 잘 고르면 모든 단계에서 서로 다른 그룹의 $w_k$ 합이 $O(A)$⁠이다.
]

#tr[
Choose each next smallest label to avoid increasing the conditional mean. A required order with duplicates is impossible. Otherwise the chosen labels in the event must form its initial segment in order, leaving probability $frac(1,t!)$ for $t$ remaining labels. Enumerating the windows and using factorials of at most $n$ takes polynomial bit complexity.
][
다음으로 작은 이름을 정할 때 조건부 기댓값을 늘리지 않는 것을 고른다. 엄격한 순서에 중복 이름이 있으면 불가능하다. 그 외에는 이미 뽑은 이름들이 요구 순서의 첫 부분을 이뤄야 하며, 남은 이름이 $t$⁠개면 확률은 $frac(1,t!)$⁠이다. 모든 열을 열거하고 $n$⁠까지의 계승을 써도 비트 계산량은 다항식이다.
]
#sub[One band][한 구간의 단계들]

#tr[
Set $h=i+b$ for a sampled $i$⁠, $s=s_i$⁠, $R=s_h=B s$⁠, $B=(3/2)^b$⁠. Let $f$ be least with $f!>=(2+b)^6$⁠. Set $K=max(1024,4f)$ and $H=K R$⁠. Then $K=O(frac(ln(2+b),ln ln(4+b)))$ by the largest half of the factors. A group with $k>K$ is exceptional. Its table of all child ranges costs $O(k^2)$ by successive append. Their combined cost is $O(A/b^4)$ since $frac(k,floor(k/4)!) = O(1/b^4)$ for $k>K$⁠. A run is exceptional at exponent 1024 or more. A coarse $P_h$ row longer than $H$ is either one fine $P_i$ symbol or has an exceptional last nonsingleton merge, because all children of such a merge have length at most $R$⁠.
][
표본 단계 $i$⁠에서 $h=i+b$⁠, $s=s_i$⁠, $R=s_h=B s$⁠, $B=(3/2)^b$⁠로 둔다. $f!>=(2+b)^6$⁠을 만족하는 최소 $f$⁠를 택하고 $K=max(1024,4f)$⁠, $H=K R$⁠로 둔다. 계승의 큰 쪽 절반만 써도 $K=O(frac(ln(2+b),ln ln(4+b)))$⁠이다. 자식 수 $k>K$⁠인 그룹을 예외로 둔다. 자식의 모든 연속 부분열을 하나씩 연장해 표로 만들면 비용은 $O(k^2)$⁠이다. $k>K$⁠이면 $frac(k,floor(k/4)!) = O(1/b^4)$⁠이므로 총비용은 $O(A/b^4)$⁠이다. 반복은 지수가 1024 이상이면 예외다. 길이가 $H$⁠를 넘는 $P_h$⁠의 열은 $P_i$ 기호 하나이거나 마지막 실질 병합이 예외다. 병합에 참여한 각 자식의 길이가 $R$ 이하이기 때문이다.
]

#sub[The transition to be built][한 단계 구간에서 만들 규칙]

#tr[
Begin a band with all fine symbols available. For each distinct coarse label choose one occurrence and construct its row of fine symbols. Full history ensures that all occurrences give the same row. Use the resulting labels as fine symbols of the next band. At the end, concatenate the remaining top labels. Increasing the last step by fewer than $b$ beyond the first scale at least $n$ adds at most $O(b)=O(A)$ labels to the unsampled sum.
][
구간을 시작할 때는 하위 기호가 모두 준비되어 있다. 상위 이름마다 실제 등장 구간 하나를 골라 하위 기호의 열로 만든다. 전체 이력을 기록했으므로 어느 등장 구간에서든 같은 열을 얻는다. 이 결과를 다음 구간의 하위 기호로 쓰고 마지막에 남은 이름들을 잇는다. 크기가 $n$ 이상이 된 뒤 $b$⁠단계 미만을 더 가더라도 전체 이름 수에는 $O(b)=O(A)$⁠개만 추가된다.
]

#hd[5][Charging powers by primitive period][기본 주기별로 반복 비용 합산]

#tr[
A primitive word is not a proper power. Its cyclic rotations define one class $C$ of period $p$⁠, the word length. A $C$-interval follows some phase of the two-sided infinite periodic sequence. It is maximal if neither end can be extended in that phase inside the text. Two infinite periodic sequences of periods $p,q$ agreeing on $p+q$ positions are identical. Indeed $p$ consecutive positions match their translates by $q$ in the first sequence, so it also has period $q$⁠. Agreement on $q$ positions now suffices.
][
더 짧은 문자열의 반복으로 쓸 수 없는 문자열을 원시어라 한다. 길이 $p$⁠인 원시어와 그 순환 이동을 한 부류 $C$⁠로 묶는다. $C$ 구간은 양쪽으로 무한히 반복한 문자열의 일부다. 위상을 그대로 두고 원문 안에서 어느 쪽으로도 늘릴 수 없으면 최대 구간이다. 주기가 $p,q$⁠인 두 무한 반복이 연속 $p+q$⁠개 위치에서 같으면 전체가 같다. 첫 무한 반복에서 $p$⁠개 위치가 $q$⁠만큼 이동한 위치와 각각 같아 $q$⁠도 주기가 된다. 이제 $q$⁠개의 일치로 충분하다.
]
#boxnote[
#step(tr[Lemma 5 (Simultaneous costs).][보조정리 5 (공동 문법의 비용 합).]) #tr[
For each label $X$ of $P_j$ let $cal(E)(j,X)$ contain the distinct exponents $e>=1024$ of its active runs at that step. The sum of the numbers of these targets over $(j,X)$ is $O(G)$⁠. The sum of the optimum simultaneous unary sizes is $O(g)$⁠.
][
$P_j$ 이름 $X$⁠의 활성 반복 중 지수 $e>=1024$⁠인 것을 골라 서로 다른 지수를 $cal(E)(j,X)$⁠에 모은다. 모든 $(j,X)$⁠를 합쳐 목표 길이 수는 $O(G)$⁠이다. 각 단일문자 공동 문법의 최소 비용 합은 $O(g)$⁠이다.
]]
#sub[From labels to maximal intervals][블록 이름에서 최대 구간으로]

#tr[
Let $p=abs(X)$⁠. Activity and $e<=9(1+e p/s_j)$ give $p<=s_j<=18p$⁠, hence $r_j<=108p$⁠. If $X$ had a shorter root, a shift by that root inside the power would move a deep interior cut inside a block, contradicting locality. Thus $X$ is primitive. At fixed $C,j$⁠, phase alignment copies a complete interior block of one run deep into any other, with both margins intact. Its cuts and history transfer, so there is only one label and only $O(1)$ possible steps per class.
][
$p=abs(X)$⁠라 하자. 활성 조건과 $e<=9(1+e p/s_j)$⁠에 의해 $p<=s_j<=18p$⁠, $r_j<=108p$⁠이다. $X$⁠가 더 짧은 문자열의 반복이라면 안쪽의 경계를 그 길이만큼 옮겨 한 블록 안에 새 경계를 얻게 되므로 국소성과 모순이다. 따라서 $X$⁠는 원시어다. $C,j$⁠가 같으면 위상을 맞춰 한 반복 안쪽의 온전한 블록을 다른 반복 안쪽에 여백과 함께 복사할 수 있다. 경계와 이력이 같으므로 이름은 하나다. 부류마다 가능한 단계 수도 $O(1)$⁠이다.
]

#tr[
In the enclosing maximal interval of length $D$⁠, each extra end has length below $r_j+p$ or one more whole $X$ would be forced. Thus $D/p-218<=e<=D/p$⁠. It suffices to supply every integer in this range jointly within each class for all $D>=1024p$⁠. Repeating a class grammar for the bounded number of steps changes only a constant factor. The total explicit unary input length is $O(n)$ since it is at most the sum of the lengths of the $P_j$ sequences in symbols, bounded by density.
][
길이 $D$⁠인 최대 구간에서 양 끝의 추가 길이는 각각 $r_j+p$ 미만이다. 그 이상이면 $X$⁠가 하나 더 복사된다. 따라서 $D/p-218<=e<=D/p$⁠이다. 같은 부류의 $D>=1024p$⁠마다 이 범위의 모든 정수를 함께 만들면 충분하다. 단계별로 문법을 복사해도 상수배만 든다. 단일문자 입력의 총길이는 각 $P_j$⁠의 기호 수 합 이하이므로 밀도에 따라 $O(n)$⁠이다.
]

#sub[What is counted separately][서로 다른 비용의 구분]

#tr[
The classes need not be computed. The algorithm groups actual exponents by their step and base label. In the proof we may include extra lengths in the interval of width 218 to avoid choosing one particular alignment. A class may contain many maximal intervals of the same length, or many different lengths. We pay once per distinct requested integer in that class. In particular it would not suffice to bound only the largest exponent of the class.
][
알고리즘은 주기 부류를 계산하지 않는다. 실제 지수를 단계와 밑의 이름에 따라 묶는다. 증명에서는 특정 정렬 위치에 의존하지 않도록 폭 218인 구간의 나머지 정수까지 포함한다. 한 부류에 길이가 같은 최대 구간이 여러 개 있을 수도 있고 길이가 제각각일 수도 있다. 이 부류에서 요청한 서로 다른 정수마다 한 번만 비용을 낸다. 부류의 최대 지수만 제한해서는 이 합을 계산할 수 없다.
]
#hd[6][Periodic prefixes in a grammar graph][문법 그래프의 주기적 접두사]

#tr[
Pad $T$ with two new, different letters, one at each end. Use a graph of size $M=O(g)$ for ordinary costs and $M=O(G)$ to count targets. For each power $A^k$⁠, make the first two and, when possible, three copies available by binary rules before this vertex. Use those rules directly for $k=2,3$⁠. This adds constant work per power.
][
원문 양쪽에 서로 다른 새 문자를 하나씩 붙인다. 일반 문법의 비용을 계산할 때 그래프 크기는 $M=O(g)$⁠, 길이 수를 셀 때는 $M=O(G)$⁠로 잡는다. $A^k$⁠가 나오기 전에 두 사본과, 가능하면 세 사본을 연결하는 이항 규칙을 둔다. $k=2,3$⁠은 해당 이항 규칙으로 직접 만든다. 반복 하나당 추가 비용은 상수다.
]

#tr[
For a vertex $v$ let $lambda_(C)(v)$ be the longest prefix length following any phase of $C$⁠. Define, for each class separately,
][
정점 $v$⁠의 접두사 중 $C$⁠의 어떤 위상과 일치하는 가장 긴 길이를 $lambda_(C)(v)$⁠라 하자. 부류마다 아래 값을 정의한다.
]
$ f(v)=max(0,frac(lambda_(C)(v),p)-256), quad z(v)=floor(f(v)). $
#tr[
We count the distinct positive integers $z$ and, for an ordinary graph, produce them by unary rules. Handle suffixes by reversal. At $v=A B$ put $w=abs(A)$⁠. If $lambda_(C)(v)<=w$ then reuse the value of $A$⁠. Otherwise $A$ follows the phase. Consider only positive $f(v)$⁠.
][
서로 다른 양의 정수 $z$⁠를 세고 일반 그래프에서는 단일문자 규칙으로 만든다. 접미사는 방향을 뒤집어 처리한다. $v=A B$⁠에서 $w=abs(A)$⁠로 두자. $lambda_(C)(v)<=w$⁠이면 $A$⁠의 값을 그대로 쓴다. 그 외에는 $A$ 전체가 해당 위상과 맞는다. $f(v)>0$⁠인 경우만 더 보면 된다.
]
#sub[Two kinds of extensions][두 가지 연장]

#tr[
If $w>=3p$⁠, at most one class is possible by periodic agreement on $A$⁠. Call $f(v)$ an origin. If fewer than $p$ letters are added, $z(v)$ differs from $z(A)$ by at most one. Otherwise $p$ letters fix the phase of $B$⁠, so $lambda_(C)(v)=w+lambda_(C)(B)$⁠. Then $z(v)=z(A)+z(B)+d$ with $0<=d<=513$⁠, by the floor and truncation formula. A zero summand is omitted.
][
$w>=3p$⁠이면 $A$⁠에서의 주기 일치로 가능한 부류가 최대 하나다. 이 $f(v)$⁠를 시작값이라 하자. 덧붙인 길이가 $p$ 미만이면 $z(v)$⁠와 $z(A)$⁠는 1 이하로 차이 난다. 그 이상이면 문자 $p$⁠개로 $B$⁠의 위상이 정해지므로 $lambda_(C)(v)=w+lambda_(C)(B)$⁠이다. 내림과 0에서의 절단에 따라 $z(v)=z(A)+z(B)+d$⁠, $0<=d<=513$⁠이다. 0인 항은 생략한다.
]

#tr[
If $w<3p$⁠, the extension in $B$ exceeds $253p$⁠. Draw the interval $[f(B),f(v)]$ of length at most $w/p$⁠. Its integer extension uses at most three letters. Candidate periods satisfy $p>w/3$⁠. For two such periods $p<q$ the common prefix in $B$ forces $p+q>253p$ or the classes coincide. Hence their $w/p$ sum is bounded by a constant per vertex. There is at most one class per period.
][
$w<3p$⁠이면 $B$⁠로 연장한 길이가 $253p$⁠를 넘는다. 길이가 $w/p$ 이하인 구간 $[f(B),f(v)]$⁠를 그린다. 정수로는 최대 세 글자를 더한다. 후보 주기는 $p>w/3$⁠이다. 두 후보 $p<q$⁠가 있으면 $B$⁠의 공통 접두사에서 $p+q>253p$⁠여야 한다. 아니면 같은 부류다. 따라서 한 정점에서 $w/p$⁠의 합은 상수 이하다. 한 주기마다 부류도 최대 하나다.
]

#tr[At a power $A^k$ set $w=abs(A)$ again. Reuse the value of $A$ if $lambda_(C)(v)<=w$⁠. Count each extending positive value as an origin. There may be two classes. One has $w>=3p$⁠. For $w<3p$⁠, agreement beyond $w+p$ identifies the primitive class of the infinite repetition of $A$⁠.][반복 $A^k$⁠에서도 $w=abs(A)$⁠이다. $lambda_(C)(v)<=w$⁠이면 $A$⁠의 값을 쓰고 양수로 연장되는 값은 시작값으로 둔다. 부류가 두 개일 수 있다. 하나는 $w>=3p$⁠인 경우다. $w<3p$⁠이면 $w+p$⁠를 넘어 일치하므로 $A$⁠를 무한히 반복한 문자열의 기본 주기 부류로 정해진다.]

#sub[Why a power may contribute twice][반복 하나에서 두 부류가 생기는 예]

#tr[
Take $A=(a a a b)^1200 a$ and repeat $A$ at least 1024 times. The period-four prefix continues for two more letters after the first copy and then fails. Also $A$ is primitive. A shorter root of length at most $abs(A)/2$ would agree with the period-four continuation through 4800 letters, forcing its length to be a multiple of four, impossible for a divisor of 4801. The two extending prefix classes therefore differ. Only the target count is needed at a power vertex.
][
$A=(a a a b)^1200 a$⁠를 1024번 이상 반복하자. 주기 4인 접두사는 첫 사본 다음 두 글자까지 이어지다가 깨진다. 한편 $A$⁠는 원시어다. 길이가 $abs(A)/2$ 이하인 더 짧은 밑이 있다면 주기 4인 무한 반복과 4800자까지 일치해 그 길이가 4의 배수여야 한다. 4801의 약수에는 그럴 수 없다. 따라서 연장되는 접두사의 두 부류가 다르다. 반복 정점에서는 목표 길이 수만 계산한다.
]
#hd[7][From prefixes to flanked runs][접두사에서 양 끝이 막힌 반복으로]
#sub[Counting the rounded values][내림한 값의 개수]

#tr[
For each class and orientation take the union of the point 0, the origins and the drawn intervals. Every $f(v)$ lies in the union by induction. Every component contains 0 or an origin, since each new interval touches an earlier value. A component of length $l$ contains at most $l+2$ positive floors, and one at 0 contains at most $l$⁠. The total number of distinct positive $z$ values, summed over classes, is therefore $O(M)$⁠. For ordinary rules build each new integer once in topological order by Section 6. Each costs a constant. When one summand equals the desired value, it is already available.
][
부류와 방향마다 0, 시작값들, 앞에서 그린 구간들의 합집합을 잡는다. 귀납하면 모든 $f(v)$⁠가 여기에 들어간다. 새 구간이 이전 값과 만나므로 각 연결 성분에는 0 또는 시작값이 있다. 길이 $l$⁠인 성분에는 서로 다른 양의 내림값이 최대 $l+2$⁠개이고 0을 포함한 성분에는 최대 $l$⁠개다. 모든 부류의 서로 다른 양의 $z$⁠를 합하면 $O(M)$⁠개다. 일반 문법에서는 6절에 따라 위상 정렬 순서로 새 정수마다 한 번씩 상수 비용으로 만든다. 한 항이 목표값과 같으면 이미 그 값을 쓸 수 있다.
]
#sub[The earliest vertex containing both flanks][양쪽 문자를 처음 함께 담는 정점]

#tr[
Take a maximal interval of length $D>=1024p$ and include one mismatching letter at each end. Choose the first vertex in topological order containing that flanked word. This vertex is binary. Indeed if a power $A^k$ contains it, then $D<w+p$ for $w=abs(A)$ or periodic agreement precludes mismatches. Thus $p<w$ and the flanked word has length at most $2w+1$⁠. It occurs in the earlier $A^3$ by shifting copies.
][
길이 $D>=1024p$⁠인 최대 구간 양쪽에 주기가 어긋나는 문자를 하나씩 더한다. 이 문자열을 담는 위상 정렬상 첫 정점을 잡는다. 이 정점은 이항이다. 반복 $A^k$ 안에 있다면 $w=abs(A)$⁠에 대해 $D<w+p$⁠여야 한다. 그 이상이면 주기가 일치해 양쪽에서 어긋날 수 없다. 따라서 $p<w$⁠이고 양쪽 문자를 포함해도 길이가 $2w+1$ 이하라서 사본 단위로 옮기면 앞서 만든 $A^3$ 안에 있다.
]

#tr[
The split cuts the inner interval into lengths $x,y>=0$⁠. A side of length at least $p$ is exactly a periodic suffix or prefix of the child, since the mismatch is present. At most one interval with $x,y>=3p$ can be assigned to the vertex. Equal periods force the same maximal interval. For $p<q$ the smaller-period interval must lie inside the larger one or the overlap has length at least $3q$⁠. Its length must be below $p+q$ by periodic agreement. Both flanks then lie inside the larger interval, and their whole word recurs by a shift of period $q$ inside the $3q$ letters next to the split in one child. This contradicts earliest choice.
][
안쪽 구간은 분할점에서 $x,y>=0$⁠으로 나뉜다. 한쪽 길이가 $p$ 이상이면 그쪽에 불일치 문자가 있어 자식의 주기적 접미사 또는 접두사 길이와 정확히 같다. $x,y>=3p$⁠인 구간은 정점마다 최대 하나다. 주기가 같으면 최대 구간도 같다. $p<q$⁠이면 작은 주기의 구간은 큰 쪽 안에 들어간다. 아니면 겹친 길이가 $3q$ 이상이다. 주기 일치에 의해 작은 쪽 길이는 $p+q$ 미만이다. 그러면 양쪽 문자도 큰 구간 안에 있다. 이를 주기 $q$⁠만큼씩 옮기면 한 자식의 분할점 쪽 $3q$⁠자 안에 복사되므로 첫 정점이라는 조건에 어긋난다.
]

#tr[For two long sides add both $z$ values. Otherwise use the long side alone. At least one side has length $>=512p$⁠. Every desired exponent in Section 5 is the indicated sum plus 0 to 514 letters. In the one-short-side case provide those extensions once per distinct positive $z$ per class. The total number, and the ordinary cost when applicable, is $O(M)$⁠. This proves Lemma 5.][양쪽이 길면 두 $z$⁠를 더하고 아니면 긴 쪽 값만 쓴다. 한쪽은 적어도 $512p$⁠이다. 5절의 지수는 이 합에 0개에서 514개의 문자를 더해 얻는다. 한쪽이 짧을 때는 같은 부류의 양의 $z$⁠마다 한 번만 연장한다. 전체 길이 수와 일반 문법 비용은 각각 $O(M)$⁠이다. 보조정리 5를 얻는다.]

#localnote[#tr[
For the constant in the last paragraph, the sum of the two floors after subtracting 256 from each loses at most 514 and at least 256 from $D/p$⁠. Using one long side loses less than $256+1+3$⁠. These losses dominate the alignment uncertainty 218 from Section 5.
][
마지막 단락의 상수는 두 내림값에서 각각 256을 빼면 $D/p$⁠에 비해 적어도 256, 많아도 514가 줄어드는 데서 나온다. 긴 쪽만 쓰면 줄어든 양이 $256+1+3$ 미만이다. 어느 쪽이든 5절의 정렬 오차 218을 흡수할 수 있다.
]]

#hd[8][A list from the unknown optimum][최적 문법으로 만든 목록]

#tr[
Return to a graph of size $O(G)$ for $T$⁠, without padding. For every band we list words with designated occurrences and length at most $3H$⁠. A listed word can be used at any actual occurrence when proving that a row is covered. Its designated occurrence will later supply the interior cuts. All lists together will have $O(G)$ entries. Only the proof uses them.
][
이제 원문 $T$⁠를 생성하는 크기 $O(G)$⁠의 그래프를 쓴다. 양 끝의 추가 문자는 뺀다. 단계 구간마다 길이 $3H$ 이하인 문자열을 목록에 넣고 실제 등장 구간 한 곳을 지정한다. 특정 열을 덮을 때는 해당 문자열이 나타나는 다른 구간도 쓸 수 있다. 나중에 내부 경계는 지정한 구간에서 읽는다. 모든 목록의 항목 수 합은 $O(G)$⁠가 된다. 목록은 증명에만 쓴다.
]
#sub[Short-period powers as small gaps][기본 주기가 짧은 반복의 처리]

#tr[
We will regard strings of length below $s$ as gaps. Also allow a whole power $U^m$ or a piece of it as a gap if $w=abs(U)<s/16$⁠. It meets only a constant number of fine blocks in any occurrence, even when its length is very large.
][
길이가 $s$ 미만이면 빈틈으로 처리한다. $w=abs(U)<s/16$⁠이면 $U^m$ 전체나 그 일부도 빈틈으로 처리할 수 있다. 아무리 길어도 어느 등장 구간에서든 만나는 하위 블록 수가 상수 이하이기 때문이다.
]

#tr[
To prove this, run the same partitions on the infinite repetition of $U$ with primitive period $p<=w$⁠, extending the orders consistently to absent labels. Until a run pass sees one uniform active label throughout, the cuts are periodic and nonempty. Inactive blocks preserve cuts. Otherwise the cyclic sequence after a finite run pass has a strict rank minimum. At least one cut per period survives. Density on arbitrarily long intervals then gives $s_j<=9p$ at every such $P_j$⁠, including the first uniform one. Thus the uniform pass must occur. Its block length is exactly $p$⁠, by primitivity and periodicity of the cuts.
][
이를 보이기 위해 $U$⁠를 양방향으로 무한히 반복한 문자열을 같은 방법으로 분할한다. 기본 주기는 $p<=w$⁠이다. 원문에 없는 이름에는 기존 순서를 보존하며 순위를 추가한다. 전체에 같은 활성 이름만 남는 반복 병합 전까지 경계는 주기적이며 사라지지 않는다. 비활성 블록이 있으면 그 경계가 남는다. 모두 활성이면 유한한 반복을 합친 뒤 순환 순서에서 엄격한 극소가 생긴다. 주기마다 경계가 하나 이상 남는다. 임의로 긴 구간에 밀도 상한을 쓰면 처음으로 모두 같아지는 $P_j$⁠까지 $s_j<=9p$⁠이다. 따라서 그런 단계가 반드시 온다. 원시성과 경계의 주기성 때문에 그때의 블록 길이는 $p$⁠이다.
]

#tr[
At that pass every cut at distance at least $r_j+p<=55p$ from both ends of a finite occurrence disappears, by locality on the two neighbors. With $w<s/16$ this happens before $P_i$⁠. The two margins together with at most one intervening block meet at most $1+18(1+55/16)<82$ fine blocks. The same argument will be used at the coarse scale.
][
유한한 등장 구간에서 두 끝까지 거리가 $r_j+p<=55p$ 이상인 경계는 이웃 두 블록의 국소성에 의해 이때 사라진다. $w<s/16$⁠이면 $P_i$ 전에 사라진다. 양쪽 여백과 그 사이에 남을 수 있는 블록 하나까지 합쳐 만나는 하위 블록은 $1+18(1+55/16)<82$⁠개다. 상위 단계에서도 같은 논증을 쓴다.
]
#sub[Full entries][전체 문자열 항목]

#tr[List the expansion of each graph vertex whose length is in $[s,H]$⁠. A vertex appears in this range in only a bounded number of bands, since $H=K B s=O(B^2 s)$ and $B>=2$⁠.][그래프에서 길이가 $[s,H]$⁠인 정점의 전체 문자열을 넣는다. $H=K B s=O(B^2 s)$⁠이고 $B>=2$⁠이므로 각 정점은 상수 개의 단계 구간에서만 여기에 든다.]

#hd[9][Covering prefixes and suffixes][접두사와 접미사 덮기]

#tr[
Call vertices longer than $H$ large. In the graph on large vertices, point a binary vertex to its first large child if one exists. The weight of the edge is the skipped sibling length or zero. A power points to its base with weight zero if the base is large. The resulting forest points towards sinks. Write $d(v)$ for the weighted distance to its sink.
][
길이가 $H$⁠를 넘는 정점을 긴 정점이라 하자. 긴 정점만 남긴 그래프에서 이항 정점은 첫 번째 긴 자식에 간선을 잇는다. 그런 자식이 있어야 간선을 둔다. 가중치는 앞에서 건너뛴 형제의 길이 또는 0이다. 반복 정점은 밑이 긴 경우에만 가중치 0으로 그 밑을 가리킨다. 이렇게 얻은 숲에서 가는 방향 끝의 정점까지 가중 거리를 $d(v)$⁠라 하자.
]
#sub[Marking paths][경로 표시]

#tr[
Mark every sink. Visit the remaining vertices in nonincreasing $d$⁠. If no mark is reachable from $v$ at distance strictly below $s$⁠, mark the last vertex $u$ reachable within that distance, including $v$ as an option. Charge all edges from $v$ through the outgoing edge of $u$⁠. That edge exists because the sink was marked. The charge, summing $min(1,w/s)$ for edge weights $w$⁠, is at least one.
][
끝 정점을 모두 표시한다. 나머지는 $d$⁠가 큰 순서로 처리한다. $v$⁠에서 거리 $s$ 미만에 표시가 없다면 그 거리 안에서 가장 뒤까지 갈 수 있는 정점 $u$⁠를 표시한다. 자기 자신도 후보에 넣는다. $v$⁠부터 $u$⁠에서 나가는 간선까지 비용을 매긴다. 끝 정점은 이미 표시해 두었으므로 마지막 간선도 존재한다. 가중치 $w$⁠마다 $min(1,w/s)$⁠를 더한 값은 1 이상이다.
]

#tr[
Charged paths are edge-disjoint. A later path sharing an edge could reach the earlier $u$⁠. Its source has no larger $d$⁠, so that mark was already within distance less than $s$⁠. Each positive skip $w$ is a sibling of length at most $H$⁠. It lies in $[s,H]$ for $O(1)$ bands, and the sum of $w/s$ at $s>w$ is at most two. The charges sum to $O(G)$ over all bands.
][
비용을 매긴 두 경로가 간선을 공유하면 나중 경로에서도 먼저 표시한 $u$⁠로 갈 수 있다. 나중 출발점의 $d$⁠는 더 크지 않으므로 이 표시가 이미 거리 $s$ 미만에 있어 모순이다. 양의 가중치 $w$⁠는 길이가 $H$ 이하인 형제의 길이다. $[s,H]$⁠에 드는 구간은 $O(1)$⁠개이고 $s>w$⁠에서 $w/s$⁠의 합은 2 이하이다. 모든 단계 구간의 비용 합은 $O(G)$⁠이다.
]
#sub[Entries at the marks][표시한 정점의 항목]

#tr[
At each nonsink mark and binary sink list the prefix of length $floor(H)$⁠. Binary sinks have length in $(H,2H]$⁠. For a power sink $U^m$ use a gap when $w=abs(U)<s/16$⁠. Otherwise list a window of
][
표시한 정점 중 끝 정점이 아닌 곳과 이항 끝 정점에서는 길이 $floor(H)$⁠인 접두사를 넣는다. 이항 끝 정점 길이는 $(H,2H]$⁠이다. 반복 끝 정점 $U^m$⁠에서 $w=abs(U)<s/16$⁠이면 빈틈으로 처리한다. 나머지는 다음 개수의 사본을 묶어 넣는다.
]
$ t=min(m,ceil(H/w)+1). $
#tr[
This costs one entry in only $O(1)$ bands per such vertex, since $s/16<=w<=H$⁠. The window length is at most $3H$⁠. Use the initial window for a prefix. Reflect the whole procedure for suffixes. Every large vertex can now follow edges to a mark with total skip below $s$⁠, leaving enough letters to supply the rest of any requested initial or final piece of length at most $H$⁠.
][
$s/16<=w<=H$⁠이므로 각 정점에서 $O(1)$⁠개 구간에만 항목 하나씩 든다. 창 길이는 $3H$ 이하이다. 접두사에는 맨 앞 창을 쓴다. 접미사는 전체 과정을 좌우로 뒤집는다. 이제 모든 긴 정점에서 표시까지 건너뛰는 길이가 $s$ 미만이다. 표시한 정점에는 길이 $H$ 이하인 접두사나 접미사의 나머지를 공급할 문자가 충분히 남아 있다.
]

#sub[Two uses of a listed window][창을 쓰는 두 경우]

#tr[
A window at a power sink can be placed around any specified interval of length at most $H$ in the power. That interval meets at most $ceil(H/w)+1$ copies, and we can extend a consecutive set of copies to $t$ copies within the power. For an arbitrary interior interval we use such an actual containing window. Moving that interval to an initial window without its context would not in general preserve the chosen cuts.
][
반복 끝 정점에서는 길이가 $H$ 이하인 구간을 포함하도록 창을 놓을 수 있다. 그 구간이 만나는 사본은 많아도 $ceil(H/w)+1$⁠개다. 연속한 사본을 원래 반복 안에서 $t$⁠개까지 늘려 창을 잡는다. 중간 구간에 대해서는 실제로 그 구간을 담는 창을 쓴다. 주변 문자 없이 중간 구간만 맨 앞 창으로 옮기면 선택한 경계를 잃을 수 있다.
]

#hd[10][A bounded number of pivots][목록 항목마다 필요한 분할점 수]

#tr[
For each short coarse row, of length at most $H$⁠, descend in the unfolded optimum to a lowest vertex containing the row interval. If that vertex is shorter than $s$⁠, use a gap. At a binary split the row crosses the split strictly. If the vertex is full, use that pivot inside the listed word. Otherwise its two sides are a suffix and a prefix of the children. Each side is a gap, lies in a full child, or follows the corresponding marks after a skip below $s$⁠. There can also be a gap after the skip. In a list entry obtained on one side the pivot is the relevant end of that entry.
][
원문 길이가 $H$ 이하인 상위 블록열을 짧은 열이라 하자. 최적 문법을 펼친 트리에서 그 열 전체를 담는 가장 아래 정점까지 내려간다. 정점이 $s$⁠보다 짧으면 빈틈으로 처리한다. 이항 정점에서는 열이 분할점 양쪽에 걸친다. 전체 문자열이 목록에 있으면 이 분할점을 쓴다. 긴 정점이면 왼쪽 자식의 접미사와 오른쪽 자식의 접두사로 나뉜다. 각 쪽은 빈틈이거나, 자식의 전체 항목에 들어가거나, $s$ 미만을 건너뛰고 표시를 따른다. 건너뛴 뒤 빈틈에 이를 수도 있다. 한쪽에서만 쓰는 항목에서는 해당 항목의 끝이 분할점이다.
]
#sub[At powers][반복 정점의 경우]

#tr[
At $U^m$ with $w=abs(U)>H$ the row crosses just one seam and we use the two sides as above. For $w<s/16$ use a gap. Otherwise use the full power or a window of Section 9 containing the row. It crosses a copy seam. Keep the first and last 120 seams as possible pivots. If none is crossed, both row ends have distance at least $120w$ from the window ends.
][
$U^m$⁠에서 $w=abs(U)>H$⁠이면 열이 사본 경계 하나에만 걸치므로 양쪽을 위와 같이 처리한다. $w<s/16$⁠이면 빈틈을 쓴다. 나머지는 전체 반복이나 열을 담는 9절의 창을 쓴다. 이 열은 사본 경계에 걸친다. 앞뒤에서 각각 120개씩의 경계를 분할점 후보로 남긴다. 이 중 어느 것도 가로지르지 않으면 열의 양 끝은 창 양 끝에서 적어도 $120w$ 떨어져 있다.
]

#tr[
For $w<R/16$ such deep coarse cuts are impossible by Section 8 applied at scale $R$⁠. Otherwise shift the row by whole copies until its left endpoint lies at distance in $[100w,101w)$ from the left edge. Both new margins are at least $100w>=r_h$⁠, and the original margins were larger than $r_h$ as well. Periodicity and locality transfer all cuts and labels. The shifted row crosses one of the first 120 seams. This is the only case requiring a translation inside a window.
][
$w<R/16$⁠이면 8절을 크기 $R$⁠에 적용할 때 그만큼 깊은 상위 경계는 남지 않는다. 그 외에는 왼쪽 끝까지 거리가 $[100w,101w)$⁠가 되도록 사본 단위로 열을 옮긴다. 이동 후 두 여백이 모두 $100w>=r_h$ 이상이고 이동 전에도 $r_h$⁠보다 컸다. 주기성과 국소성에 따라 모든 경계와 이름이 옮겨진다. 옮긴 열은 처음 120개 안의 사본 경계를 가로지른다. 창 안에서 이동이 필요한 경우는 이것뿐이다.
]
#sub[The literal allowance][낱개 기호의 한도]

#tr[
The fine core of an entry consists of whole $P_i$ blocks at distance at least $r_i$ from its ends. Keep whole core blocks on each side of the pivot inside the row. At the outer end at most $6s$ letters are lost and at the inner end at most $7s$ including a skip. Density, allowing two more boundary blocks, gives $9(1+6)+9(1+7)+2=137$ fine symbols per side. A gap after a skip costs at most $82+18$⁠. Thus $c=512$ suffices for the total loss, even if a whole side vanishes.
][
각 항목의 양 끝에서 $r_i$ 이상 떨어진 온전한 $P_i$ 블록들을 내부열이라 하자. 분할점 양쪽에서 열 안에 온전히 들어간 내부열 블록만 남긴다. 바깥쪽 끝에서 최대 $6s$⁠자, 안쪽 끝에서는 건너뛴 부분까지 최대 $7s$⁠자를 잃는다. 경계에 걸친 블록 두 개를 더해도 한쪽에서 잃는 하위 기호는 $9(1+6)+9(1+7)+2=137$⁠개 이하다. 건너뛴 뒤 빈틈이면 최대 $82+18$⁠개다. 한쪽이 사라져도 전체 손실을 $c=512$⁠개로 제한할 수 있다.
]

#hd[11][Grouping the possible names][여러 이름을 한 출처로 묶는 방법]

#tr[
Pay rows of at most $3c$ fine symbols literally. For other short rows remove exactly $c$ fine symbols at each end and call the result a body. Section 10 writes a body as $P M S$ with at most $c$ literal symbols in $M$⁠. Either $P$ or $S$ may be empty. Indeed the original two retained pieces had at most $c$ discarded symbols in total before, between and after them. The two trims remove all exterior losses and at most $c$ more symbols from either end of a piece. The body has more than $c$ symbols.
][
하위 기호 수가 $3c$ 이하인 열은 그대로 적는다. 나머지 짧은 열의 양 끝에서 하위 기호를 정확히 $c$⁠개씩 빼고 남은 부분을 본문이라 하자. 10절에 따라 본문을 $P M S$⁠로 적을 수 있고 $M$⁠에는 낱개 기호가 $c$⁠개 이하이다. $P$⁠나 $S$⁠가 비어도 된다. 보존한 두 조각의 앞과 사이와 뒤에서 버린 기호가 총 $c$⁠개 이하다. 양 끝을 자르면 바깥쪽 손실은 모두 사라지고 한 조각의 각 끝에서 더 잘리는 양은 $c$⁠개 이하이다. 본문에는 기호가 $c$⁠개보다 많이 남는다.
]
#sub[The enumerable family][열거할 수 있는 출처]

#tr[
Use two prefix tries of the bodies, one as read and one reversed. Each nonroot vertex is one nonempty prefix in its orientation. A source $Q=[U,E]$ is an actual interval of length at most $3H$ between fine cuts, read in either orientation. Coordinates increase in the chosen direction. It offers a suffix $[z,E]$ as a trie vertex when that name is present and the following condition holds.
][
본문을 그대로 읽는 접두사 트리와 거꾸로 읽는 접두사 트리를 만든다. 뿌리를 뺀 각 정점은 해당 방향의 비어 있지 않은 접두사 하나다. 출처 $Q=[U,E]$⁠는 하위 경계 두 곳 사이에서 길이가 $3H$ 이하인 실제 구간이다. 두 방향을 모두 허용하며 선택한 방향으로 좌표가 증가한다. 접미사 $[z,E]$⁠가 해당 트리에 있고 아래 조건을 만족하면 이 출처에서 그 이름을 쓸 수 있다.
]
#boxnote[#tr[
There is a cut $z_0$ in $Q$ at most $c$ fine symbols before $z$⁠, possibly $z$ itself, and a level $i<=u<=h$ such that $z_0$ is a $P_u$ cut. Either $u=h$ or $z_0$ is within $9s_u$ of an end of $Q$⁠.
][
$Q$ 안에서 $z$⁠보다 하위 기호 $c$⁠개 이내로 앞선 $z_0$⁠가 어떤 $i<=u<=h$⁠에서 $P_u$ 경계다. $z_0=z$⁠도 된다. 이때 $u=h$⁠이거나 $z_0$⁠가 $Q$⁠의 한쪽 끝까지 $9s_u$ 이내에 있다.
]]

#tr[
These vertices form one group of size $d=O(b+K)=O(b)$ by density, since $c$ is constant. All sources and witnesses can be enumerated directly. Every single name is available using its own occurrence.
][
이 정점들을 한 묶음으로 둔다. $c$⁠는 상수여서 밀도에 따라 크기는 $d=O(b+K)=O(b)$⁠이다. 출처와 증거 경계는 모두 직접 열거할 수 있다. 각 이름 자체가 나타나는 곳을 택하면 그 이름을 얻을 수도 있다.
]
#sub[Lemma 6. Few groups suffice][보조정리 6. 필요한 묶음 수]

#tr[
At a listed pivot take the core up to the pivot, ending before a block straddling it. A retained initial piece is a suffix of this word. Its start is the core start or a coarse cut in the entry. In the latter case take the largest $u<=h$ with $r_u$ at most the distance to both entry ends. It is at least $i$⁠. The cut transfers to the designated occurrence at level $u$⁠. If $u<h$⁠, its distance to a nearer end is below $r_(u+1)<=9s_u$⁠. Restricting the word cannot increase that distance. Enumerate at most $c+1$ shortened right ends for the final trims. The start allowance accounts for the other trim. Reflect for $S$⁠. Each pivot therefore costs only a constant number of groups, for $O(G)$ overall.
][
목록의 분할점까지 내부열을 취하되 분할점에 걸친 블록은 뺀다. 보존한 앞 조각은 이 문자열의 접미사다. 시작은 내부열의 처음이거나 항목 안의 상위 경계다. 후자이면 항목 양 끝까지 거리가 모두 $r_u$ 이상인 가장 큰 $u<=h$⁠를 택한다. $u>=i$⁠이다. 이 경계는 지정한 등장 구간의 $u$⁠단계로 옮겨진다. $u<h$⁠이면 가까운 끝까지 거리가 $r_(u+1)<=9s_u$ 미만이다. 문자열을 좁히면 이 거리는 늘지 않는다. 마지막으로 잘릴 오른쪽 끝을 최대 $c+1$⁠가지로 나누고 왼쪽은 시작 여유분으로 처리한다. $S$⁠에는 방향을 뒤집는다. 분할점마다 상수 개, 전체에서 $O(G)$⁠개 묶음이면 충분하다.
]

#hd[12][Hitting pairs of tree paths][트리의 두 경로 중 하나 고르기]

#tr[
For a body of $m$ symbols and $c<t<=m$⁠, require a selected prefix of length at least $t-c$ or a selected suffix of length at least $m-t+1$⁠. These are two vertical paths in the tries. Together the requirements say exactly that the longest available matches have total length at least $m-c$⁠, with empty matches free. Lemma 6 gives a feasible solution.
][
기호가 $m$⁠개인 본문의 $c<t<=m$⁠마다 길이 $t-c$ 이상인 접두사 또는 길이 $m-t+1$ 이상인 접미사를 하나 선택한다. 두 후보군은 트리에서 조상과 자손을 잇는 두 경로다. 이 조건들을 모두 만족하는 것은 가장 긴 양쪽 일치 부분의 길이 합이 $m-c$ 이상인 것과 같다. 빈 일치는 무료다. 보조정리 6은 해의 존재를 보장한다.
]
#boxnote[#step(tr[Lemma 7 (Grouped path cover).][보조정리 7 (경로를 덮는 묶음 선택).]) \
#tr[In a rooted forest each requirement is the union of at most two vertical paths. Given sets of at most $d$ vertices, we can hit every feasible requirement family with $O(log(2+d))$ times the minimum number of sets in deterministic polynomial time.][뿌리 있는 숲에서 각 조건이 조상과 자손을 잇는 경로 두 개 이하의 합집합이라 하자. 정점 $d$⁠개 이하로 된 묶음들이 주어지면, 해가 있을 때 결정적 다항 시간에 최소 묶음 수의 $O(log(2+d))$⁠배로 모든 조건을 만족시킬 수 있다.]]
#sub[Fractional weights][분수 가중치]

#tr[
Ignore an empty problem. Guess $q=1,2,4,...$ starting each time with unit weights on all $N$ groups. If a requirement is hit by groups of weight less than $W/(2q)$⁠, with $W$ the total, double their weights. Count a group only once. Abandon after $8q(1+ceil(log_2 N))$ doublings. If $q$ groups suffice, after $t$ doublings $2^(t/q)<=W<=N exp(t/(2q))$⁠, impossible at the limit. The first successful guess is at most twice optimum. Normalize to total $X=2q$⁠. Write $mu(P)$ for the total weight of groups hitting $P$⁠, and $w(v)=mu({v})$⁠. Then $sum_v w(v)<=d X$ and every requirement has mass at least one.
][
조건이 없는 경우는 생략한다. $q=1,2,4,...$⁠를 시도할 때마다 $N$⁠개 묶음의 가중치를 모두 1로 둔다. 총합이 $W$⁠일 때 어떤 조건과 만나는 묶음의 가중치 합이 $W/(2q)$ 미만이면 이들의 가중치를 두 배로 한다. 각 묶음은 한 번만 센다. $8q(1+ceil(log_2 N))$⁠회에 이르면 다음 $q$⁠를 쓴다. $q$⁠개로 충분하다면 $t$⁠회 후 $2^(t/q)<=W<=N exp(t/(2q))$⁠이므로 한도에 이를 수 없다. 처음 성공한 $q$⁠는 최솟값의 두 배 이하다. 총합을 $X=2q$⁠로 정규화한다. $P$⁠와 만나는 묶음의 가중치 합을 $mu(P)$⁠, $w(v)=mu({v})$⁠라 하면 $sum_v w(v)<=d X$⁠이고 모든 조건의 가중치는 1 이상이다.
]
#sub[A greedy step and an exact repair][탐욕 선택과 남은 경로 처리]

#tr[
At each vertex $v$ take the shortest upward segment starting there with mass at least $1/4$⁠, if it exists. Greedily select groups maximizing the $w$-weight of newly hit segments, weighted by their starting vertex. Averaging over normalized group weights shows that each step removes at least $1/(4X)$ of the remaining weight. After $O(X log(2+d))$ steps it is at most $X$⁠.
][
각 정점 $v$⁠에서 위로 가며 가중치가 처음 $1/4$ 이상이 되는 구간을 잡는다. 그런 구간이 있을 때만 쓴다. 새로 만나는 구간의 시작 정점 $w$ 합이 최대인 묶음을 반복해 고른다. 정규화한 묶음 가중치로 평균을 내면 한 번마다 남은 무게의 $1/(4X)$ 이상을 없앤다. $O(X log(2+d))$⁠번 안에 $X$ 이하가 된다.
]

#tr[
An unhit requirement has an arm of mass at least $1/2$⁠. Read down to the first prefix of mass at least $1/4$⁠. From its last vertex through the bottom, $w$ sums to at least $1/4$⁠, and all their upward segments lie in the arm, still unhit. Put intervals of length $w(v)$ on those vertices with unhit segments, starting at the sum on their strict ancestors. A common grid of spacing $1/4$ hits every such tail. Half-open intervals and averaging over shifts give at most $4X$ vertices for some shift. Try endpoint residues and choose one containing group per hit. This proves Lemma 7.
][
아직 덮지 못한 조건에서 한 경로의 가중치는 $1/2$ 이상이다. 위에서 아래로 가며 누적값이 처음 $1/4$ 이상인 점을 찾는다. 그 점부터 끝까지 $w$⁠의 합은 $1/4$ 이상이고 각 점의 위쪽 구간은 경로 안에 있어 아직 덮이지 않았다. 덮이지 않은 구간의 시작점마다 길이 $w(v)$⁠인 반열린 구간을 만들고, 그 앞에 조상들의 길이 합을 둔다. 간격 $1/4$⁠인 공통 격자가 모든 꼬리 부분과 만난다. 평행 이동한 격자에 대해 평균을 내면 어떤 이동에서는 최대 $4X$⁠개 정점이 선택된다. 양 끝점의 나머지를 시도하고, 선택한 정점마다 포함하는 묶음 하나를 고르면 된다.
]

#hd[13][Complete blocks of the chosen sources][선택한 출처 안의 온전한 블록]

#tr[
Apply Lemma 7 separately in each band. In total we obtain $O(G ln(2+b))$ source words. Keep a witness source for each name used. Add as reference intervals all these sources, one occurrence of each high power base at the step where needed, and each child of every distinct exceptional group. Each of the latter two kinds has length at most $R$⁠. With $W$ the combined number of references,
][
보조정리 7을 각 단계 구간에 적용하면 전체에서 $O(G ln(2+b))$⁠개 출처를 얻는다. 실제로 쓰는 이름마다 출처 하나를 기록한다. 이 출처와 함께 긴 반복의 밑이 필요한 단계에서 그 밑의 등장 구간 하나씩, 서로 다른 예외 그룹의 자식들을 참조 구간으로 둔다. 뒤의 두 종류는 길이가 $R$ 이하이다. 참조 구간 수의 총합 $W$⁠는 다음을 만족한다.
]
$ W=O(G ln(2+b)+A/b^4). $
#boxnote[#step(tr[Lemma 8 (Complete labels).][보조정리 8 (온전한 이름의 수).]) \
#tr[
Count all distinct labels at the fine, intermediate and coarse partitions whose blocks lie wholly in the reference intervals for their own band. The sum over the bands is $O((G+W)b)$⁠.
][
각 단계 구간에서 참조 구간에 온전히 든 하위, 중간, 상위 블록의 서로 다른 이름을 센다. 모든 단계 구간에서 합한 값은 $O((G+W)b)$⁠이다.
]]
#sub[A descent on the listed words][목록 항목을 따라 내려가는 방법]

#tr[
A reference of length at most $3H$ splits into at most four intervals of length at most $H$⁠. Each has a description by a constant number of pieces of listed words and gaps by the same lowest-vertex argument. No coarse alignment is needed. A listed word itself has a similar description by lower vertices. At a full binary vertex or binary sink use the children. At a nonsink prefix mark use the skipped sibling, the additional skip below $s$ to the next mark in its large child, and the marked prefix there, cutting the sequence to the requested length. A free sink gives a gap. Reflect for suffixes. At a power of a large child use the first or last copy in the same manner. At a stored power window or full power use its copies, with each copy a full word or a gap.
][
길이가 $3H$ 이하인 참조 구간은 길이가 $H$ 이하인 구간 네 개 이내로 나뉜다. 각 구간은 가장 아래 정점을 찾는 논증으로 상수 개의 목록 조각과 빈틈으로 쓸 수 있다. 상위 경계에 맞출 필요는 없다. 목록 항목 자체도 더 아래 정점으로 표현할 수 있다. 전체 이항 정점이나 이항 끝 정점에서는 자식들을 쓴다. 끝 정점이 아닌 접두사 표시에서는 건너뛴 형제, 긴 자식 안의 다음 표시까지 더 건너뛴 $s$ 미만의 부분, 그 표시의 접두사를 쓰고 필요한 길이에서 자른다. 비용을 세지 않는 끝 정점은 빈틈이다. 접미사는 좌우를 뒤집는다. 긴 자식을 반복하면 첫 사본이나 끝 사본에 같은 방법을 쓴다. 반복 창이나 전체 반복의 사본은 각각 전체 문자열 항목이거나 빈틈이다.
]

#tr[
Fix one partition. At most $O(1)$ blocks per reference lack the locality margins. For another block move its enlarged word down these descriptions until it meets a seam, lies in a gap or reaches a letter. In a power, shift an enlarged word crossing copies to cross the first seam. Otherwise descend into a single copy. Each seam or gap in its fixed occurrence accounts for $O(1)$ labels by locality, density and Section 8. There are only $O(1)$ such sites per reference or list entry. Summing over the $2b+1$ partitions proves Lemma 8.
][
분할 하나를 고정한다. 국소성 여백이 부족한 블록은 참조 구간마다 $O(1)$⁠개다. 다른 블록은 여백을 붙인 문자열을 아래로 옮기다가 이음새를 만나거나 빈틈이나 문자에 이르면 멈춘다. 여러 사본에 걸치면 여백까지 붙인 그대로 첫 이음새로 옮긴다. 아니면 한 사본으로 내려간다. 고정한 등장 구간에서 이음새나 빈틈 하나당 이름은 국소성, 밀도와 8절에 따라 $O(1)$⁠개다. 참조 구간이나 목록 항목마다 이런 위치는 $O(1)$⁠개다. 분할 $2b+1$⁠개에 대해 합하면 보조정리 8을 얻는다.
]

#hd[14][An ordered set of cuts for each source][출처마다 함께 쓸 경계]

#tr[
Build every complete label of Lemma 8. Its children are complete too. Ordinary group rules and short runs cost $O(K)$ each. At each run pass build the high powers together for each base by Lemma 5. At every exceptional group build all consecutive child ranges. Their inputs are available as references. Process the passes in order, forwarding singletons as aliases. Including all exceptional nodes, the total so far apart from high powers is
][
보조정리 8의 이름을 모두 만든다. 자식도 참조 구간에 온전히 든다. 보통 그룹과 짧은 반복은 각각 $O(K)$⁠면 된다. 반복 병합마다 밑이 같은 긴 반복을 모아 보조정리 5로 처리한다. 예외 그룹에서는 자식의 모든 연속 부분열을 만든다. 이때 필요한 입력은 참조 구간으로 마련해 두었다. 단계 순서로 처리하고 자식이 하나이면 그 이름을 재사용한다. 긴 반복 규칙을 제외하고 나머지 예외까지 포함한 비용은 다음과 같다.
]
$ O((G+W)b K + A/b^4). $
#sub[One subdivision for all matches][모든 일치 부분에 쓰는 공통 분할]

#tr[
At a chosen source $Q=[U,E]$ form an ordered set $J$ of cuts. Include $U,E$ and all coarse cuts in the source. At each $P_j,I_j$ in the band, excluding $I_h$⁠, include the cuts in the two end strips of width
][
선택한 출처 $Q=[U,E]$⁠마다 경계의 순서집합 $J$⁠를 만든다. $U,E$⁠와 출처 안의 모든 상위 경계를 넣는다. 해당 단계 구간의 $P_j,I_j$⁠에서 $I_h$⁠를 제외하고 양 끝에서 다음 폭 이내에 있는 경계를 넣는다.
]
$ D_j=24 K s_j. $
#tr[
At each strip include also the first cut beyond it toward the interior, if it lies in $Q$⁠. By density $abs(J)=O(K b)$⁠. Each raw start $z_0$ of Section 11 belongs to $J$⁠. A gap between consecutive cuts of $J$ will be called an atom.
][
각 여백에서 안쪽으로 더 나아가 처음 만나는 경계도 $Q$ 안에 있으면 넣는다. 밀도에 의해 $abs(J)=O(K b)$⁠이다. 11절의 원래 시작점 $z_0$⁠는 모두 $J$⁠에 속한다. $J$⁠의 이웃한 경계 사이를 기본 조각이라 하자.
]
#sub[Building the atoms][기본 조각의 구성]

#tr[
Start at coarse blocks meeting $Q$⁠. Open a block only if a cut of $J$ lies strictly inside it. Ignore parts outside $Q$⁠. In each opened block concatenate consecutive complete children up to the next cut of $J$ or the next child needing to be opened. Unopened whole blocks already have names. Recursing and joining these ranges in order constructs the atoms.
][
$Q$⁠와 만나는 상위 블록에서 시작한다. $J$⁠의 경계가 블록 내부에 있어야만 그 블록을 자식들로 펼친다. $Q$ 바깥은 무시한다. 펼친 블록 안에서 다음 $J$ 경계나 다시 펼쳐야 할 자식을 만날 때까지 온전한 자식들을 잇는다. 펼치지 않은 온전한 블록은 이미 이름이 있다. 재귀적으로 내려간 뒤 이 부분열들을 순서대로 이으면 기본 조각이 된다.
]

#tr[
An opened parent from a pass at $j$ meets a strip of width $D_j$ or an endpoint. Indeed an interior cut can come only from the child partition or a finer one. If it was the first cut past a finer strip, a parent boundary strictly between it and that strip would also have been a finer cut. Thus there are $O(K)$ opened parents per pass. The total number of child ranges is $O(K b)$⁠. Charge their starts to a parent, a preceding opened child, or a cut first exposed at this pass. Each cut is exposed only once.
][
$j$⁠단계에서 만든 부모를 펼쳤다면 폭 $D_j$⁠인 여백이나 끝점에 닿는다. 내부 경계는 자식 분할이나 그보다 아래에서만 온다. 더 아래 여백을 지난 첫 경계라면 그 여백과 경계 사이에 부모의 끝이 있을 수 없다. 그 끝도 아래 분할의 경계이기 때문이다. 따라서 과정마다 펼치는 부모는 $O(K)$⁠개다. 자식 부분열의 시작은 부모, 직전에 펼친 자식, 이 과정에서 처음 드러나는 경계 중 하나에 배정한다. 각 경계는 한 번 드러나므로 자식 부분열은 총 $O(K b)$⁠개다.
]

#hd[15][Long powers cut inside a source][출처 안에서 잘리는 긴 반복]

#tr[
We claim that all atoms of one source cost $O(K b)$ additional symbols even with ordinary rules. Child ranges of exceptional groups take one table reference each. All children meeting the strips together number $O(K)$ per pass by density. Only constantly many opened parents can protrude beyond the strips, as they must meet a strip and cross its inner edge. At ordinary groups or low powers each protruding parent has at most $K$ children. Count ranges over all atoms without repetition, since their text intervals are disjoint at this pass.
][
한 출처의 모든 기본 조각을 일반 규칙으로도 추가 기호 $O(K b)$⁠개에 만들 수 있음을 보인다. 예외 그룹의 자식 부분열은 표에서 한 번 참조한다. 두 여백에 닿는 자식 수의 합은 밀도에 따라 과정마다 $O(K)$⁠이다. 여백과 만나면서 안쪽 경계를 넘는 부모는 상수 개뿐이다. 보통 그룹이나 짧은 반복이면 이렇게 넘어간 부모마다 자식이 $K$⁠개 이하다. 이 과정에서는 서로 다른 기본 조각에 쓰는 자식 구간이 겹치지 않아 한 번씩만 센다.
]
#sub[Where a long range can begin or end][긴 부분열의 한쪽 끝 위치]

#tr[
Consider an opened high power of child length $p$ at step $j$⁠. We have $s_j/18<=p<=s_j$⁠. Any separator within the parent between ranges of complete children is a cut of $J$ or an opened child. An interior cut of $J$ lies in a strip or is at distance at most one child length beyond it. Indeed, for the first cut beyond a finer strip there cannot be an intervening child cut. An opened child itself meets a strip. Thus a protruding parent has at most one consecutive range extending beyond both enlarged end strips into the middle of $Q$⁠, and one end of this range is within
][
$j$⁠단계에서 자식 길이 $p$⁠인 긴 반복을 펼쳤다고 하자. $s_j/18<=p<=s_j$⁠이다. 부모 내부에서 온전한 자식 부분열을 나누는 것은 $J$⁠의 경계나 펼친 자식이다. 내부의 $J$ 경계는 여백에 있거나 여백을 자식 길이 이하만큼 벗어난다. 더 아래 여백을 지난 첫 경계라면 그사이에 다른 자식 경계가 있을 수 없다. 펼치는 자식도 여백에 닿는다. 따라서 여백 밖으로 뻗은 한 부모에서 양쪽 여백을 조금 늘려도 그 바깥의 가운데까지 이어지는 연속 부분열은 하나 이하다. 그 부분열의 한쪽 끝과 $Q$⁠의 가까운 끝 사이 거리를 $d$⁠라 두면
]

#tr[$ (24K+2)s_j $][$ d <= (24K+2)s_j $]

#tr[
of an end of $Q$⁠. The same holds if the range starts or ends exactly at $U$ or $E$⁠. Ranges of at most $1000K$ copies in this middle case cost $O(K)$ per pass in total. For longer ranges pay $O(1+log q)$ by doubling for $q$ copies. Assign each to the nearer end as above. At most one can be assigned to each end per step by disjointness, since its length is at least $q s_j/18>(24K+2)s_j$⁠.
][
가 성립한다. $U$⁠나 $E$⁠에서 바로 시작하거나 끝나도 이 조건을 만족한다. 가운데까지 뻗은 경우 중 사본이 $1000K$⁠개 이하인 것들은 과정마다 합쳐 $O(K)$⁠에 처리한다. 이보다 긴 $q$⁠개 사본은 두 배씩 늘려 $O(1+log q)$⁠를 쓴다. 위에서 정한 가까운 끝에 하나씩 배정한다. 길이가 $q s_j/18>(24K+2)s_j$ 이상이고 서로 겹치지 않으므로 한 단계에서 한쪽 끝에 하나만 배정된다.
]
#sub[The total cost of doublings][두 배씩 늘리는 비용의 합]

#tr[
For successive assigned steps $j<j'$ at the same end, if the later parent contains the earlier one, activity gives $s_(j')>=q s_j/18$⁠. Otherwise they are disjoint. The later range cannot fit between the end and the earlier range. Hence $(24K+2)s_(j')>=q s_j/18$⁠. For the last one use $q s_j/18<=3H$⁠. Taking logs telescopes the scale ratios, giving $O(b log(2+K))$ in total. This proves the claim.
][
같은 쪽에 연속으로 배정된 단계가 $j<j'$⁠일 때 뒤의 부모가 앞의 부모를 포함하면 활성 조건에서 $s_(j')>=q s_j/18$⁠이다. 그 외에는 서로 겹치지 않는다. 뒤의 부분열은 끝점과 앞의 부분열 사이에 들어갈 수 없다. 따라서 $(24K+2)s_(j')>=q s_j/18$⁠이다. 마지막에는 $q s_j/18<=3H$⁠를 쓴다. 로그를 더하면 단계 크기의 비가 약분되어 총비용은 $O(b log(2+K))$⁠이다. 이로써 주장을 얻는다.
]

#sub[Why there is no charge at each possible cut][경계마다 비용을 다시 내지 않는 이유]

#tr[
Every remaining range of a high power is contained in an enlarged strip. All such ranges at one pass together have $O(K)$ children by density. The possibly expensive power in the middle is paid for once at its own step. This accounts for all the ranges of Section 14, including the case where an end of $Q$ cuts through a very long power and only a small part of that power is retained.
][
긴 반복의 나머지 부분열은 모두 늘린 여백에 들어간다. 한 과정에서 이들에 속한 자식 수의 합은 밀도에 의해 $O(K)$⁠이다. 가운데에 큰 비용이 들 수 있는 반복은 해당 단계에서 한 번만 계산한다. 이로써 출처의 끝이 매우 긴 반복을 잘라 일부만 남기는 경우까지 14절의 모든 부분열을 처리했다.
]

#hd[16][Range products and short trims][구간 연결과 짧은 끝부분 제거]
#sub[Three references for an arbitrary range][어떤 연속 구간이든 세 번 이내로 참조]

#tr[
Concatenation is associative. Use the following version of the semigroup range-product construction #ref(9). For $m$ atoms split the list into consecutive blocks of $ceil(sqrt(m))$ atoms, allowing a shorter final block. In each block prepare all prefixes and suffixes by one-symbol extensions. Also prepare every consecutive range of whole blocks by successive append. Each step costs $O(m)$ symbols, since the square of the number of blocks is $O(m)$⁠.
][
문자열 연결에는 결합법칙이 성립한다. 반군의 구간 곱을 구하는 방법 #ref(9)⁠을 다음과 같이 쓴다. 기본 조각 $m$⁠개를 $ceil(sqrt(m))$⁠개씩 묶고 마지막 묶음은 더 짧아도 된다. 묶음 안의 모든 접두사와 접미사를 한 기호씩 늘려 준비한다. 온전한 묶음으로 이루어진 모든 연속 구간도 묶음을 하나씩 덧붙여 만든다. 묶음 수의 제곱이 $O(m)$⁠이므로 이 과정의 총비용은 $O(m)$⁠이다.
]

#tr[
Recurse within blocks down to $m<=4$⁠, where all ranges are stored. A query crossing a block boundary uses a suffix, at most one whole-block range and a prefix. A query within a block recurses. Each query thus takes at most three references. The total cost for a source is
][
$m<=4$⁠에서 모든 구간을 저장하고, 그 전까지는 각 묶음 안에서 재귀적으로 반복한다. 묶음 경계를 지나는 구간은 접미사 하나와 온전한 묶음의 연속 구간 하나 이하, 접두사 하나로 쓴다. 한 묶음 안의 구간은 아래로 내려간다. 따라서 최대 세 번 참조한다. 출처마다 드는 총비용은 다음과 같다.
]
$ O(m (1+ ln ln(m+2))) = O(b ln(2+b)). $
#tr[
The depth bound follows by iterating the square root with rounding. The last equality uses $m=O(K b)$ and $K=O(frac(ln(2+b),ln ln(4+b)))$⁠. The tables for reversed sources concatenate in the opposite order to emit the original text.
][
제곱근을 올림해 계속 적용하면 위 깊이 상한을 얻는다. 마지막 식에는 $m=O(K b)$⁠와 $K=O(frac(ln(2+b),ln ln(4+b)))$⁠를 썼다. 거꾸로 읽은 출처의 표에서는 조각의 연결 순서를 뒤집어 원문 방향으로 출력한다.
]
#sub[Trimming a constant number of fine symbols][하위 기호를 상수 개만 제거하는 방법]

#tr[
Treat all inputs of this band as single symbols. Every new variable can also supply versions missing the first or last $q<=c$ fine symbols, at constant overhead. Binarize concatenations. Skip entire children and shorten at most one child recursively. At a power skip copies, shorten at most one copy, and use one new power for the remaining whole copies. Precompute only one-sided variants of the original nodes. Empty values are omitted.
][
이 단계 구간의 입력 기호는 하나씩 센다. 새 변수마다 앞이나 뒤에서 하위 기호 $q<=c$⁠개를 뺀 형태도 상수배 비용으로 만들 수 있다. 연결을 이항으로 바꾸고 자식을 통째로 건너뛴 뒤 자식 하나 이하만 재귀적으로 줄인다. 반복이면 사본들을 건너뛰고 최대 한 사본만 줄이며 온전한 나머지 사본에 반복 규칙 하나를 쓴다. 원래 정점에 대해서만 한쪽 끝을 자른 형태를 미리 만든다. 빈 결과는 생략한다.
]

#tr[
For an ordinary output the rules supplied by the unary algorithm are concatenations. The same operation therefore needs no new power rule. Trimming a sequence of constantly many references uses constantly many references again. In particular the raw start of a source name can be corrected after any range query.
][
일반 문법을 출력할 때는 단일문자 알고리즘에서 받은 규칙도 연결뿐이다. 따라서 끝을 잘라도 반복 규칙이 필요 없다. 상수 개의 참조로 쓴 열을 줄인 결과도 참조가 상수 개면 된다. 특히 구간을 조회한 후 출처 이름의 원래 시작점에서 잘라야 할 부분을 처리할 수 있다.
]

#hd[17][Resolving overlaps][겹친 조각의 결합]

#tr[
In a body let $P,S$ be the longest available prefix and suffix. A gap of at most $c$ fine symbols is written literally. For a match orient its source $Q=[U,E]$ so the matched name is $[z,E]$⁠, using reversal for $S$⁠. If an endpoint $a$ of the piece to keep belongs to the source cut set $J$⁠, use $[z_0,a]$ from the range table and trim to $[z,a]$⁠. This includes a whole match.
][
본문에서 가장 긴 접두사와 접미사 일치를 $P,S$⁠라 하자. 사이가 비면 하위 기호 $c$⁠개 이내를 그대로 쓴다. 일치한 이름이 출처 $Q=[U,E]$ 안의 $[z,E]$⁠가 되도록 방향을 잡는다. $S$⁠에서는 좌우를 바꾼다. 남길 부분의 끝 $a$⁠가 출처 경계 집합 $J$⁠에 있으면 표에서 $[z_0,a]$⁠를 찾고 $[z,a]$⁠로 자른다. 전체 이름을 쓸 때도 마찬가지다.
]
#sub[A shared cut or a single intervening block][공통 경계 또는 사이의 블록 하나]

#tr[
Measure overlap $d$ in characters. If $0<d<D_i$⁠, shorten the suffix by $d$⁠, using a fine cut in its end strip. Otherwise choose $j$ with $D_j<=d<D_(j+1)$⁠. Since $d<=H$⁠, $j<h$⁠. If a $P_j$ cut lies in the middle third of the overlap, split there. It lies at least $r_j$ from both ends of both matches. Locality transfers it to both sources, within $2d/3<=D_j$ of the overlapping ends.
][
겹친 길이 $d$⁠를 문자 수로 잰다. $0<d<D_i$⁠이면 접미사의 겹친 쪽 여백에서 하위 경계를 써서 $d$⁠만큼 줄인다. 그 외에는 $D_j<=d<D_(j+1)$⁠인 $j$⁠를 택한다. $d<=H$⁠라서 $j<h$⁠이다. 겹친 구간을 삼등분한 가운데 부분에 $P_j$ 경계가 있으면 거기서 잇는다. 두 일치 부분 각각의 양 끝에서 $r_j$ 이상 떨어져 있다. 국소성에 따라 두 출처에서 모두 옮길 수 있고 겹친 쪽 끝까지 거리는 $2d/3<=D_j$ 이하이다.
]

#tr[
Otherwise one block $Z$ spans the middle third. It is inside the original coarse row. Its length is at least $8K s_j$⁠, so it is a fine symbol or comes from an exceptional merge, already supplied. Use $Z$⁠, shortening the literal margins where necessary. Omit $P$ if $Z$ reaches its beginning. Otherwise let $a$ be the start of $Z$ in $P$ coordinates. If $a-z>=r_j$⁠, it transfers as the last cut at or before the midpoint. It belongs to $J$⁠, possibly as the cut just beyond the end strip. Reflect the same argument for $S$⁠.
][
없으면 한 블록 $Z$⁠가 가운데 부분을 덮는다. $Z$⁠는 원래 상위 열 안에 있다. 길이가 $8K s_j$ 이상이므로 하위 기호이거나 이미 준비한 예외 병합의 결과다. $Z$⁠를 넣고 필요하면 낱개로 쓰던 여백을 줄인다. $Z$⁠가 $P$⁠의 처음까지 닿으면 $P$⁠는 생략한다. 아니면 $P$⁠의 좌표에서 $Z$⁠의 시작을 $a$⁠라 하자. $a-z>=r_j$⁠이면 겹친 부분의 중점 이하인 마지막 경계로 옮겨진다. 여백을 막 벗어난 첫 경계까지 포함했으므로 $J$⁠에 든다. $S$⁠에도 방향을 뒤집어 적용한다.
]
#sub[The start too close to the other end][시작점과 너무 가까운 경우]

#tr[
Suppose $0<a-z<r_j$⁠. Both $z$ and $a$ are fine cuts of the row, since $Z$ is a union of fine symbols. First let $a-z<r_i$⁠. Then no level of the band is guaranteed to transfer $a$⁠, and $a$ need not belong to $J$⁠. Since $r_0=0$ we have $i>=1$ and $a-z<r_i<=6s_i$⁠. By Lemma 4 fewer than $9(1+6)=63$ fine symbols meet $[z,a]$⁠, and they fill it exactly. Write them literally, without using the source.
][
$0<a-z<r_j$⁠라 하자. $Z$⁠는 하위 기호를 이어 붙인 것이므로 $z$⁠와 $a$⁠는 모두 이 열의 하위 경계다. 먼저 $a-z<r_i$⁠인 경우를 본다. 이때는 이 단계 구간의 어느 단계에서도 $a$⁠를 옮길 수 있다고 보장할 수 없고 $a$⁠가 $J$⁠에 없을 수도 있다. $r_0=0$⁠이므로 $i>=1$⁠이고 $a-z<r_i<=6s_i$⁠이다. 보조정리 4에 따라 $[z,a]$⁠에 걸치는 하위 기호는 $9(1+6)=63$⁠개보다 적고, 이 기호들이 구간을 빈틈없이 채운다. 출처를 쓰지 않고 이 기호들을 그대로 적는다.
]

#tr[
Now let $a-z>=r_i$ and take the largest $t<j$ with $r_t<=a-z$⁠. Then $t>=i$⁠, so $P_t$ belongs to the band. The point $a$ transfers at $P_t$ and $a-z<9s_t$⁠. For $t<=u$ from Section 11 both $z_0$ and $a$ are $P_t$ cuts. They enclose at most $c+O(1)$ complete blocks by density after $z$⁠. Use them and trim. For $t>u$⁠, $z_0$ lies within $9s_u$ of an end. If all the fine symbols between $z_0$ and $z$ have length at most $s_t$⁠, then $a$ lies within $(c+18)s_t<=D_t$ of an end, hence in $J$⁠. Otherwise the right end of a longer symbol remains a $P_t$ cut by inactivity. Use it in place of $z_0$ as in the first case. All costs per row are constant.
][
이제 $a-z>=r_i$⁠라 하고 $r_t<=a-z$⁠인 최대 $t<j$⁠를 택한다. 그러면 $t>=i$⁠라서 $P_t$⁠는 이 단계 구간에 속한다. $a$⁠는 $P_t$ 경계로 옮겨지고 $a-z<9s_t$⁠이다. 11절의 $u$⁠에 대해 $t<=u$⁠이면 $z_0$⁠와 $a$ 모두 $P_t$ 경계다. $z$ 뒤에 밀도 상한을 쓰면 사이에 온전한 블록이 $c+O(1)$⁠개 이하다. 이들을 이어 앞을 줄인다. $t>u$⁠이면 $z_0$⁠는 한쪽 끝에서 $9s_u$ 이내다. $z_0$⁠에서 $z$⁠까지 모든 하위 기호 길이가 $s_t$ 이하이면 $a$⁠도 한쪽 끝까지 $(c+18)s_t<=D_t$ 이내라서 $J$⁠에 든다. 더 긴 기호가 있으면 비활성 상태로 남아 그 오른쪽 끝이 $P_t$ 경계다. 이 경계를 $z_0$ 대신 써서 첫 경우처럼 처리한다. 각 열의 추가 비용은 상수다.
]

#hd[18][Cost, running time and implications][비용과 시간 및 정리의 결론]

#tr[
Lemma 6 and Lemma 7 give $O(G ln(2+b))$ purchased sources. Their subdivisions and tables cost $O(b ln(2+b))$ each. Lemma 8 and the exceptional tables contribute the bound of Section 14. Section 17 adds a constant per distinct sampled row, including its literal margins. The top costs a constant. With the high powers accounted for separately, the sum is
][
보조정리 6과 7에 따라 선택한 출처는 $O(G ln(2+b))$⁠개다. 각각의 분할과 표에 $O(b ln(2+b))$⁠가 든다. 보조정리 8과 예외 표에는 14절의 비용 상한을 쓴다. 17절에서 낱개 여백까지 포함해 서로 다른 표본 열마다 상수 비용을 더한다. 마지막 연결도 상수 비용이다. 긴 반복을 따로 계산하면 합은 다음과 같다.
]
$ O(gamma+A/b + A/b^4 +(G+W)b K + G b ln^2(2+b)) $
$ = O(A/b+G b ln^2(2+b)). $
#tr[
Here $W=O(G ln(2+b)+A/b^4)$ and $K=O(ln(2+b))$⁠. This proves Proposition 3. All charged quantities count graph rules and references, including the start rule. Unused rules may be removed. The algorithm does not use $G$⁠, $g$⁠, $gamma$ or the marked lists.
][
여기서 $W=O(G ln(2+b)+A/b^4)$⁠이고 $K=O(ln(2+b))$⁠이다. 명제 3을 얻었다. 비용은 시작 규칙을 포함해 그래프의 규칙과 참조를 센 값이다. 쓰지 않는 규칙은 지워도 된다. 알고리즘은 $G$⁠, $g$⁠, $gamma$⁠와 표시한 목록을 입력으로 쓰지 않는다.
]
#sub[Choosing the stride][간격 선택]

#tr[
Since $x L(x)$ is nondecreasing on $[1,n]$ and $gamma=O(G)$⁠, we have $A=O(G L(G))$⁠. Choose $b$ of order $frac(sqrt(L(G)),ln(2+L(G)))$⁠, with minimum two. Trying all allowed strides and keeping the smallest grammar realizes this bound without knowing the parameter. Lemma 5 costs $O(G)$ with powers, proving Theorem 1. In the ordinary case call the unary algorithm once per base and step. Its size is at most $rho(n)$ times each optimum, for $O(g rho(n))$ in total.
][
$[1,n]$⁠에서 $x L(x)$⁠가 감소하지 않고 $gamma=O(G)$⁠이므로 $A=O(G L(G))$⁠이다. $b$⁠를 $frac(sqrt(L(G)),ln(2+L(G)))$ 정도로 잡되 2 이상으로 한다. 허용한 간격을 모두 시도하고 가장 작은 문법을 택하면 값을 몰라도 같은 상한을 얻는다. 반복을 쓰면 보조정리 5에 $O(G)$⁠가 들어 정리 1을 얻는다. 일반 문법에서는 밑과 단계마다 단일문자 알고리즘을 한 번 부른다. 크기는 각 최솟값의 $rho(n)$⁠배 이하라서 합이 $O(g rho(n))$⁠이다.
]

#tr[
The rank computations, direct enumeration of intervals and tries, and the set-cover steps all have polynomial bit complexity in explicit $n$⁠. The weights in Section 12 have polynomial bit length by the doubling limit. The two reductions preserve deterministic polynomial time. Since $G<=g$ and $sqrt(1+ln n) ln(3+ln n)=o(frac(log n,log log n))$⁠, Section 1 gives the equivalence of Theorem 2. Replacing a little-oh ratio by its nondecreasing upper envelope preserves this conclusion.
][
순위 계산, 구간과 트리의 직접 열거, 묶음 선택은 원문 길이 $n$⁠에 대해 비트 계산량이 다항식이다. 12절의 가중치는 두 배로 늘리는 횟수가 제한돼 비트 길이도 다항식이다. 두 환원 모두 결정적 다항 시간을 보존한다. $G<=g$⁠이고 $sqrt(1+ln n) ln(3+ln n)=o(frac(log n,log log n))$⁠이므로 1절과 합하면 정리 2의 동치를 얻는다. 근사비를 그 길이까지의 최댓값으로 바꿔도 이 결론은 유지된다.
]
#localnote[#tr[The additive term does not prove equivalence of constant-factor approximation. The unary input lengths are written out. Polynomial time in their binary encoding is a different requirement.][더해지는 비용 때문에 상수배 근사 가능성까지 동치라는 결론은 나오지 않는다. 단일문자 입력은 글자를 모두 적은 길이로 잰다. 길이를 이진수로 적은 비트 수에 대한 다항 시간은 별도 조건이다.]]

#hd[19][Verification and limitations][검산 범위와 한계]

#tr[
The accompanying Python code is for reproducibility. It deliberately enumerates candidates and, for the tests, expands intermediate rules. The time bound is polynomial in the explicit text length. The implementation is unsuitable for measuring production compression speed.
][
첨부한 파이썬 코드는 검산을 재현하기 위한 것이다. 후보 구간을 직접 열거하고 검사할 때 중간 규칙도 전개한다. 원문 길이에 대한 다항 시간 상한을 증명했다. 이 구현으로 실제 압축 제품의 성능을 판단하기는 어렵다.
]
#sub[Periodic projections and hidden lists][주기 투영과 목록]

#tr[
#raw("check_periods.py") scanned 548 graphs, including 260 with power rules. Direct period comparisons found 1,000 distinct flanked words when counted separately per graph and class. The checks include 114 two-long-side crossings and two instances of a power with both kinds of prefix origin. The code tested real intervals for floor counts and a separate calculation with every possible integer shift. For ordinary graphs it also reconstructed the required unary lengths.
][
#raw("check_periods.py")⁠는 반복 규칙이 있는 그래프 260개를 포함해 548개를 조사했다. 주기를 직접 비교해 그래프와 부류별로 양쪽 문자를 붙인 서로 다른 문자열 총 1,000개를 찾았다. 양쪽이 모두 긴 경우 114건과 한 반복 정점에 두 종류의 접두사 시작값이 생기는 경우 2건을 포함한다. 내림값 개수를 실수 구간으로 검사하고 가능한 모든 정수 이동을 적용한 계산도 따로 했다. 일반 문법에서는 요청한 단일문자 길이도 직접 만들었다.
]

#tr[
#raw("check_marks.py") uses generating graphs independent of the source selection procedure. It checked 32,231 short rows in 485 bands, 2,367 charged paths and 548 power windows. It also checked transfer of interior labels to designated seams and gaps. These graphs need not be optimal.
][
#raw("check_marks.py")⁠는 출처 선택과 별도로 만든 그래프에서 단계 구간 485개, 짧은 열 32,231개, 비용을 매긴 경로 2,367개와 반복 창 548개를 검사했다. 내부 이름을 지정한 이음새나 빈틈으로 옮기는 과정도 확인했다. 이 그래프들이 최적일 필요는 없다.
]
#sub[Cover and end-to-end tests][묶음 선택과 전체 복원]

#tr[
#raw("check_groups.py") used 1,490 path-cover instances. In 1,454 of them it computed the exact optimum by enumeration. #raw("check_generator.py") decoded 1,060 outputs in small and randomized tests, plus ten all-stride outputs with the stated thresholds. It also checked 16,571 range products and 201,616 near-start clips. Forced overlaps exercised both the shared-cut and intervening-block branches. #raw("check_cover.py") and #raw("check_reduction.py") separately exercise the individual-name version and its alternative endpoint construction.
][
#raw("check_groups.py")⁠는 경로 문제 1,490개 중 1,454개에서 열거로 최솟값을 구했다. #raw("check_generator.py")⁠는 작은 입력과 무작위 입력의 결과 1,060개와 본문의 한도로 모든 간격을 시도한 결과 10개를 복원했다. 구간 연결 16,571개와 시작점 근처 절단 201,616개도 확인했다. 강제로 겹침을 만들어 공통 경계와 사이 블록을 쓰는 두 경우를 검사했다. #raw("check_cover.py")⁠와 #raw("check_reduction.py")⁠는 이름을 하나씩 고르고 끝부분을 만드는 별도 방법을 검사한다.
]

#tr[
#raw("check_short.py") requests pieces with $a-z<r_i$⁠, the first case at the end of Section 17. It used twelve texts and 746 pieces, of which 405 end at a cut outside $J$⁠. All were restored. These pieces were requested directly. None of our assembled outputs needed one. The folder #raw("checks-2") holds the programs that the second AI system wrote from the definitions.
][
#raw("check_short.py")는 17절 끝의 첫 경우인 $a-z<r_i$⁠인 조각을 요청한다. 원문 12개에서 조각 746개를 만들었고 그중 405개는 끝이 $J$⁠에 없는 경계다. 모두 맞게 복원했다. 이 조각들은 직접 요청한 것이고, 전체 문법을 조립하는 시험에서는 이런 조각이 필요한 경우가 나오지 않았다. #raw("checks-2") 폴더에는 두 번째 AI가 정의에서 새로 짠 프로그램이 있다.
]

#tr[
We reduced thresholds and changed orders in stress tests. The bundled ordinary unary procedure just reuses halved lengths. It does not establish an improved general unary ratio. Tests are finite checks of implementations and implications. They cannot verify asymptotic constants, rule out all counterexamples or establish priority.
][
드문 경우를 검사할 때는 기준값을 낮추거나 순위를 바꿨다. 첨부한 일반 문법용 단일문자 절차는 절반 길이의 결과를 재사용한다. 이 방법으로 단일문자 문제의 일반 근사비를 낮췄다는 결론은 없다. 유한한 검사는 구현과 논증의 일부를 확인한다. 점근 상수나 모든 반례의 부재, 최초성을 보장하지 않는다.
]

#hd[20][References][참고문헌]
#let bib(n,body) = block(width:100%,above:0pt,below:12pt)[
  #set text(font:roman,size:10pt,lang:"en")
  #set par(leading:0.67em)
  #grid(columns:(28pt,1fr),[#text(font:sans,size:10pt,weight:650,fill:green)[\[#n\]]],body)
]
#bib(1)[M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat. #url("https://doi.org/10.1109/TIT.2005.850116")[The smallest grammar problem]. IEEE Transactions on Information Theory 51, 2554–2576 (2005). See #url("https://web.cs.ucla.edu/~sahai/work/web/2005%20Publications/TransOnInfoTheory2005.pdf#page=5")[Section V-B and Theorem 2].]
#bib(2)[W. Rytter. #url("https://doi.org/10.1016/S0304-3975(02)00777-6")[Application of Lempel–Ziv factorization to the approximation of grammar-based compression]. Theoretical Computer Science 302, 211–222 (2003).]
#bib(3)[T. Kociumaka, G. Navarro and N. Prezza. #url("https://arxiv.org/abs/1910.02151v3")[Towards a definitive compressibility measure for repetitive sequences]. arXiv:1910.02151v3 (2021). See Theorems V.3 and V.20.]
#bib(4)[T. Kociumaka, G. Navarro and F. Olivares. #url("https://arxiv.org/abs/2206.00781v4")[Near-optimal search time in $delta$-optimal space, and vice versa]. arXiv:2206.00781v4 (2023). See Definition 3.5, Lemmas 3.7 and 3.8, and Corollary 3.16.]
#bib(5)[G. Navarro and A. Pacheco. #url("https://arxiv.org/abs/2406.00221v4")[Counting on general run-length grammars]. arXiv:2406.00221v4 (2025).]
#bib(6)[X. Chen. #url("https://arxiv.org/abs/2610.32298v2")[Exact algorithms and complexity of the smallest grammar problem]. arXiv:2610.32298v2 (2026).]
#bib(7)[H. J. Yeo. #url("https://hyeongjunyeo.vercel.app/en/math/smallest-grammar")[A sublogarithmic approximation for the smallest grammar]. AI-assisted research draft, not peer reviewed (22 December 2026). The present proof restates the necessary constructions.]
#bib(8)[D. Kempa and N. Prezza. #url("https://arxiv.org/abs/1710.10964v4")[At the roots of dictionary compression: String attractors]. STOC 2018. arXiv:1710.10964v4.]
#bib(9)[N. Alon and B. Schieber. #url("https://arxiv.org/abs/2406.06321")[Optimal preprocessing for answering on-line product queries]. Technical report, Tel Aviv University (1987). Archived as arXiv:2406.06321 (2024).]
#bib(10)[A. Jeż. #url("https://arxiv.org/abs/1301.5842v3")[Approximation of grammar-based compression via recompression]. arXiv:1301.5842v3.]
#bib(11)[D. Hucke. #url("https://arxiv.org/abs/2609.12106v1")[A non-constant lower bound for grammar-based compression with Greedy]. arXiv:2609.12106v1 (2026).]
#localnote[#tr[Theorem numbers refer to the linked versions.][정리 번호는 연결한 판본을 따른다.]]

