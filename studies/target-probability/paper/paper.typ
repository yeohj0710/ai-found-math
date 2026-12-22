#let ko = sys.inputs.at("lang",default:"en") == "ko"
#let bi(k,e) = if ko {k} else {e}
#let title = bi("목표 달성 확률의 선택과 최적 마감일", "Choosing Success Probabilities for Targets and Promises")
#let tr(e,k) = bi(k,e)
#let running = title
#let status = tr[Working paper, not peer reviewed.][심사 전 논문이다.]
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
#let teal = ink
#let proof = text(weight:700,fill:teal,bi("증명  ","Proof  "))
#let E = math.bb("E")
#let P = math.bb("P")
#let ind = math.bb("1")
#let cite(n) = wj + super(text(fill:teal)[[#n]])
#let head(n,k,e) = section(n,bi(k,e))
#let sub(k,e) = subsection(bi(k,e))
#set math.equation(numbering:none)
#set document(title:title, author:"HyeongJun Yeo", keywords:("decision theory","deadline setting","quantiles","distributional robustness"))
#titleblock(bi("목표 달성 확률의 선택과 최적 마감일",[Choosing Success Probabilities \ for Targets and Promises]),bi[팀의 목표일과 고객에게 약속한 납기일을 나누는 조건][When to separate an internal deadline from a delivery commitment],tr[21 December 2026][2026년 12월 21일])
#abstract[#bi[팀이 금요일까지 끝낼 가능성을 절반으로 본다. 고객에게도 금요일을 약속해야 할까? 이 논문은 목표일과 납기일이 실제 완료 시점에 영향을 주는 상황에서 두 날짜를 함께 정한다. 일정 전체를 미루면 완료 시점도 일정한 비율로 늦어지되, 두 날짜의 간격에 대한 반응은 작업마다 다를 수 있다. 최적해에서 두 달성 확률의 가중평균은 일정하다. 두 날짜를 나눌지는 처음부터 늦을 작업이 여유 시간에 얼마나 민감한지에 달려 있다. 그 반응의 평균과 분산 상한만 알아도 최악의 기대비용을 최소화하는 단일 마감일의 필요충분조건을 얻는다. 가상 사례에서 두 확률은 55%와 85%로 갈리거나 70%로 합쳐진다.][A team puts even odds on finishing by Friday. Should it promise delivery on Friday? We optimize both dates when moving them together shifts completion time and opening a gap changes it differently across jobs. A weighted average of the two attainment probabilities is fixed at an optimum. Whether to separate the dates depends on how extra slack affects jobs that would already be late. Given only a mean and a variance bound for this response, we derive a necessary and sufficient condition for a common date to minimize worst-case expected cost. In a synthetic example the probabilities are 55% and 85% or a common 70%.]]

#head("1","성공 확률을 정하는 기준","Which odds are worth taking?")

#bi[머스크는 인터뷰에서 자신이 보기에 달성 가능성이 50%인 가장 이른 날을 목표로 삼는다고 설명했다.#cite(1) 이 말은 목표를 정하는 방식을 알려 준다. 실제 준수율이나 그 방식의 최적성을 확인해 주지는 않는다.][Musk described aiming for the earliest deadline he considered achievable with 50% probability.#cite(1) This describes a judgment rule. It supplies neither a measured hit rate nor evidence of optimality.]

#bi[난도 $u$⁠를 높이면 성공 확률 $p(u)$⁠가 낮아진다고 하자. 성공과 실패 때의 조건부 기대효용을 각각 $S(u), L(u)$⁠, 별도 비용을 $C(u)$⁠라 두면 다음 값을 최대화한다.][Let difficulty $u$ reduce the probability $p(u)$ of success. Write $S(u)$ and $L(u)$ for conditional expected utilities on success and failure, and $C(u)$ for a separate cost in the same units. Maximize]

$ V(u)=p(u) S(u)+(1-p(u))L(u)-C(u). $

#bi[미분 가능한 내부 최적점에서 다음 식이 성립한다.][At a differentiable interior optimum,]

$ p S' + (1-p) L' - C' = -p' (S-L). $

#bi[왼쪽은 확률을 고정했을 때 난도를 높여 얻는 한계이익이다. 오른쪽은 성공 가능성이 줄어 잃는 가치다. 경계와 도전하지 않는 선택도 비교해야 한다. 최적 성공 확률은 이 비교로 고른 난도에서 읽는다.][The marginal gain holding the odds fixed must cover the loss from worsening odds. Compare boundaries and the option to abstain as well. The selected difficulty determines the success probability.]
#block(above:18pt,below:20pt,breakable:false)[#align(center,image("reward.svg",width:88%))#v(-2pt)#block(inset:(x:15mm))[#set par(justify:false);#align(center,text(size:.92em)[#bi[*그림 1.* 성공 확률에 따른 기대효용. $R=1$⁠이고 실패 비용이 0일 때 성공 보상의 모양만 바꿔도 최적점이 옮겨간다.][*Figure 1.* Expected utility versus success probability with unit reward coefficient and no failure cost.]])]]
#head("2","도전의 보상에서 일정 비용으로","From rewards to deadline costs")

#bi[예를 들어 $0<=p<=1$⁠에서 성공 보상이 $R(1-p)^h$⁠, 실패 손실이 $F$⁠, 별도 비용이 0이면 기대효용은 다음과 같다. 여기서 $R,h>0$⁠, $F>=0$⁠이다.][Suppose every $p in [0,1]$ is attainable. Success pays $R(1-p)^h$⁠, failure costs $F$⁠, and there is no separate cost, with $R,h>0$ and $F>=0$⁠. Expected utility is]

$ V(p) = R p(1-p)^h - F(1-p). $

#bi[$F=0$⁠이면 도함수의 부호가 $1-(1+h)p$⁠의 부호와 같아 $p^*=1/(1+h)$⁠이다. $h=2$⁠이면 약 33%, $h=1/2$⁠이면 약 67%다. $h=1$⁠이면 완전제곱으로 $p^*=min(1,(1+F/R)/2)$⁠를 얻는다. 실패 비용이 보상 계수의 절반이면 75%다.][For $F=0$ the derivative has the sign of $1-(1+h)p$⁠, giving $p^*=1/(1+h)$⁠. The answer is about 33% for $h=2$ and 67% for $h=1/2$⁠. For $h=1$⁠, completing the square gives $p^*=min(1,(1+F/R)/2)$⁠. A failure cost equal to half the reward coefficient gives 75%.]

#sub("선행 연구와 이 논문의 질문","Relation to prior work")

#bi[앳킨슨의 성취동기 모형에도 성공 가능성과 성공 유인의 곱 $p(1-p)$⁠가 등장한다.#cite(2) 비대칭 선형 손실을 최소화하는 분위수와 두 경계를 함께 평가하는 구간 점수도 잘 알려져 있다.#cite(3)#cite(4) 예측이나 결정이 결과 분포를 바꾸는 문제도 연구돼 왔다.#cite(5) 확률적 작업 시간 아래에서 조기 완료와 지연 비용을 함께 줄이는 납기 연구도 있다.#cite(6) 여기서는 여유 시간을 늘릴 때 원래 늦을 작업과 빠를 작업의 반응 차이가 두 날짜를 나눌 근거가 되는지 묻는다.][The product $p(1-p)$ already appears in Atkinson’s account of achievement motivation.#cite(2) Quantiles under asymmetric loss and scores for pairs of interval endpoints are well established.#cite(3)#cite(4) Performative prediction studies decisions that change outcome distributions.#cite(5) Stochastic due-date scheduling also balances early and late penalties.#cite(6) Our question is how a difference in slack response between initially early and late jobs affects the case for separating two dates.]

#sub("두 날짜와 하나의 완료 시점","Two dates and one completion time")

#bi[팀의 목표일은 $t in RR$⁠, 납기일은 $t+s$⁠이고 $s>=0$⁠이다. 기준일을 원점으로 잡는다. $Y$⁠는 두 날짜가 원점일 때의 완료 시점이다. 두 날짜를 하루씩 늦추면 완료 시점은 $rho$⁠일 늦어진다. 납기일만 하루 늦추면 작업별로 $D$⁠일 달라진다.][Measure dates from a reference date. The team targets $t in RR$ and promises $t+s$⁠, with $s>=0$⁠. Completion at zero dates is $Y$⁠. Shifting both dates by a day delays completion by $rho$ days. Moving only the promise by a day changes completion by a job-specific $D$ days.]

$ T=Y+rho t+s D, quad 0<=rho<1, quad d=E D. $

#bi[$Y,D$⁠는 기댓값이 유한한 확률변수이며 서로 의존해도 된다. $z_+=max(z,0)$⁠이라 쓰고, 날짜 $r$⁠보다 늦거나 빠른 정도에 각각 비용을 부과한다.][Assume $Y,D$ are integrable and possibly dependent. Write $z_+=max(z,0)$⁠. Charge for late and early completion relative to a date $r$ via]

$ ell_(u)(r,T) = u (T-r)_+ + (1-u) (r-T)_+. $

#boxnote[$ J(t,s) = E [v T + A ell_(alpha)(t,T) + B ell_(b)(t+s,T)] + k s. $]

#bi[$A,B>0$⁠, $0<alpha,b<1$⁠, $v,k>=0$⁠이다. $v$⁠는 완료가 하루 늦어지는 비용, $k$⁠는 하루의 간격을 유지하는 비용이다. 조기 완료 비용에는 유휴 자원이나 보관 비용을 넣을 수 있다. 실제로 없는 비용을 넣거나 같은 손실을 두 번 세면 안 된다.][Here $A,B>0$⁠, $0<alpha,b<1$ and $v,k>=0$⁠. The cost of a later finish is $v$ per day. Maintaining a gap costs $k$ per day. Early completion may incur storage or idle capacity costs. Use distinct cost streams and exclude charges that do not arise in the application.]
#sub("한 날짜만 선택할 때","A single fixed-distribution benchmark")
#bi[약속일 하나만 정하고 완료 시점이 날짜 선택과 무관하다고 하자. 하루 일찍 끝낼 비용이 1, 하루 늦을 비용이 4라면 약속일을 하루 미룰 때의 한계비용은 $p-4(1-p)$⁠다. 연속분포에서 이를 0으로 만드는 확률은 80%다. 다음 절에서는 두 날짜가 완료 시점까지 바꾸는 경우를 다룬다.][For one promise and an unaffected continuous completion distribution, charge 1 per day early and 4 per day late. The marginal cost of postponing the promise is $p-4(1-p)$⁠, which vanishes at 80% coverage. Next we let both dates change completion itself.]
#head("3","두 확률의 관계와 마감일 분리 조건","A probability identity and a split test")

#bi[다음 기호를 쓴다. $0<a<1$⁠과 $c>=0$⁠을 가정한다.][Use the following notation and assume $0<a<1$ and $c>=0$⁠.]

$ x=(1-rho)t, quad W_s=Y+s D, quad a=alpha - (v rho)/(A(1-rho)), quad c=k+(v d)/(1-rho), $
$ H=A+B, quad m=(A a + B b)/H. $

#bi[$Y$⁠의 분포함수는 연속이고 엄격히 증가한다고 하자. $y_m$⁠은 누적확률 $m$⁠에 해당하는 값이고 $I=ind{Y<=y_m}$⁠이다.][Let $Y$ have a continuous, strictly increasing distribution function. Write $y_m$ for its $m$-quantile and $I=ind{Y<=y_m}$⁠.]

#boxnote[
#step(bi[정리 1.][Theorem 1.])#bi[간격 $s$⁠를 고정하고 $t$⁠를 최적화하자. 두 날짜에 완료 확률질량이 없으면 $p=P(T<=t)$⁠와 $q=P(T<=t+s)$⁠는 다음을 만족한다.][At a minimizing $t$ for fixed $s$⁠, with no mass at either date, the hit rates $p=P(T<=t)$ and $q=P(T<=t+s)$ satisfy]

$ A p+B q = H m. $

#bi[또한 $t=y_m/(1-rho)$⁠, $s=0$⁠이 전체 최적해일 필요충분조건은 다음과 같다.][The common date $t=y_m/(1-rho)$ with $s=0$ is globally optimal if and only if]

$ G := c-B(b-m)+H E[(m-I) D] >= 0. $
]

#proof #bi[$ell_(alpha)(x,w)-ell_(a)(x,w)=(alpha-a)(w-x)$⁠이다. 원래 비용에서 $x$⁠에 선형인 항이 상쇄된다. 상수 $v E Y/(1-rho)$⁠를 빼면 남는 목적함수는][Since $ell_(alpha)(x,w)-ell_(a)(x,w)=(alpha-a)(w-x)$⁠, the terms linear in $x$ outside the adjusted losses cancel. Removing the constant $v E Y/(1-rho)$ gives]

$ K(x,s)= A E ell_(a)(x,W_s)+B E ell_(b)(x+s,W_s)+c s. $

#bi[각 손실은 아핀 함수 두 개의 최댓값이므로 $K$⁠는 볼록하다. 두 손실을 합하면 양의 상수 배의 $E[abs(W_s-x)+abs(W_s-x-s)]$ 이상이다. 이 기댓값은 $s$ 이상이고, $s$⁠가 유계이면 $abs(x)$⁠가 커질 때 발산한다. 따라서 최솟값이 존재한다.][Each loss is the maximum of two affine functions, so $K$ is convex. It dominates a positive multiple of $E[abs(W_s-x)+abs(W_s-x-s)]$⁠. This expectation is at least $s$ and diverges with $abs(x)$ for bounded $s$⁠. Thus a minimum exists.]

#bi[차분몫은 상수 배의 $1+abs(D)$⁠로 제한된다. 지배수렴정리로 $K_x=A(p-a)+B(q-b)=0$⁠을 얻는다. $s=0$⁠이면 $p=q=m$⁠이므로 $x=y_m$⁠이다. 여기서 간격을 늘리는 방향의 미분값은][Difference quotients are bounded by a multiple of $1+abs(D)$⁠. Dominated convergence gives $K_x=A(p-a)+B(q-b)=0$⁠. At $s=0$⁠, this fixes $p=q=m$ and $x=y_m$⁠. The right derivative in the gap is]

$ c+ E[A(a-I)D+B(b-I)(D-1)] = G. $

#bi[볼록성에 따라 $G>=0$⁠이면 어느 방향으로도 비용을 줄일 수 없다. $G<0$⁠이면 $x$⁠를 고정하고 간격을 조금만 벌려도 비용이 감소한다.][By convexity, $G>=0$ precludes improvement in every feasible direction. For $G<0$⁠, opening a small gap at fixed $x$ strictly improves cost.] $square$

#bi[두 날짜에 확률질량이 있으면 가중평균 등식 대신 각 누적확률의 왼쪽 극한과 함숫값으로 만든 가중평균 사이에 $m$⁠이 놓인다. 이는 $x$⁠의 좌우 미분으로 확인할 수 있다.][With atoms, the left and right derivatives in $x$ instead bracket $m$ between the weighted averages of the strict and weak hit rates.]
#sub("어떤 작업이 늦어지는가","Which jobs slow down?")
#bi[단일 마감일을 넘길 작업과 지킬 작업의 평균 반응을 각각 $d_L,d_E$⁠라 쓰면][Let $d_L,d_E$ be mean responses for jobs that would miss and meet the common date, respectively. Then]
$ E[(m-I)D]=m(1-m)(d_L-d_E). $
#bi[이미 늦을 작업이 여유 시간에 더 크게 반응하면 이 항이 커진다. 평균 반응 $d$⁠가 같아도 어떤 작업이 늦어지느냐에 따라 결론이 달라진다.][A larger response among already late jobs raises the cost of opening a gap even if the overall mean response stays fixed.]
#head("4","반응을 정확히 모를 때의 최적 선택","A sharp test under partial information")

#bi[작업별 반응 $D$⁠를 측정하기는 어렵다. 하나의 작업에서 여유 시간을 두 가지로 정한 결과를 동시에 볼 수 없기 때문이다. 대신 $Y$⁠의 분포와 $D$⁠의 평균 $d$⁠, 표준편차 상한 $tau$⁠를 안다고 하자. 이 조건을 만족하는 모든 결합분포를 $cal(P)$⁠로 쓴다.][We cannot observe the same job under two gap policies at once. Suppose we know the distribution of $Y$⁠, the mean $d$ of $D$⁠, and an upper bound $tau$ on its standard deviation. Let $cal(P)$ contain all joint laws meeting these restrictions.]

#boxnote[
#step(bi[정리 2.][Theorem 2.])#bi[$G_0=c-B(b-m)$⁠, $R=H tau sqrt(m(1-m))$⁠라 하자. $G$⁠가 취할 수 있는 값은 닫힌구간 $[G_0-R,G_0+R]$ 전체다. 다음 문제에서 단일 마감일이 최적일 필요충분조건은 $G_0+R>=0$⁠이다.][Put $G_0=c-B(b-m)$ and $R=H tau sqrt(m(1-m))$⁠. The attainable values of $G$ fill $[G_0-R,G_0+R]$⁠. A common date solves the following problem if and only if $G_0+R>=0$⁠.]

$ min_(x in RR, s>=0) sup_(P in cal(P)) K_(P)(x,s) $

#bi[여기서 $x$⁠에는 부호 제약이 없다.][Only the gap is constrained to be nonnegative.]
]

#proof #bi[$E(m-I)=0$⁠이고 $E[(m-I)^2]=m(1-m)$⁠이다. 코시 슈바르츠 부등식으로 $abs(G-G_0)<=R$⁠을 얻는다. 다음과 같이 정하면 $z$⁠가 $-1$⁠에서 1로 움직일 때 구간의 모든 값을 얻는다.][Since $E(m-I)=0$ and $E[(m-I)^2]=m(1-m)$⁠, Cauchy–Schwarz gives $abs(G-G_0)<=R$⁠. Every value is attained by varying $z$ from $-1$ to 1 in]

$ D = d+ z tau (m-I)/sqrt(m(1-m)). $

#bi[단일 마감일에서는 모든 분포의 비용이 같다. $G_0+R>=0$⁠이면 위 식에서 $z=1$⁠인 분포에 대해 단일 마감일이 최적이다. 다른 선택의 최악 비용도 이 분포에서의 비용보다 작을 수 없으므로 충분성이 성립한다.][At a common date all laws agree on cost. If $G_0+R>=0$⁠, the law with $z=1$ makes the pooled optimum optimal by Theorem 1. Worst-case cost elsewhere is at least the cost under this law, which proves sufficiency.]

#bi[역으로 $G_0+R<0$⁠일 때는 모든 분포에 공통으로 이득을 주는 간격이 필요하다. $x=y_m$⁠을 고정한다. $U=1+abs(D)$⁠, $M=2(1+d^2+tau^2)$⁠라 두면 $E U^2<=M$⁠이다. 손실의 기울기는 오차의 부호가 바뀔 때만 달라진다. 임의의 $delta>0$⁠에 대해 다음이 성립한다.][Conversely, if $G_0+R<0$⁠, a single gap must improve cost uniformly. Fix $x=y_m$⁠. Set $U=1+abs(D)$ and $M=2(1+d^2+tau^2)$⁠, so $E U^2<=M$⁠. A hinge changes slope only when its residual crosses zero. For any $delta>0$⁠,]

$ 0 <= (K_(P)(x,s)-K_(P)(x,0))/s - G_P
<= H E [U ind{abs(Y-x)<=s U}] $
$ <= H (sqrt(M P(abs(Y-x)<=delta))+M s/delta). $

#bi[마지막 줄은 $s U<=delta$⁠인 구간에는 코시 슈바르츠 부등식을, 나머지에는 $U<=s U^2/delta$⁠를 썼다. $delta=sqrt(s)$⁠로 두면 상한은 분포에 관계없이 0으로 간다. 충분히 작은 양의 간격이 최악 비용도 낮춘다.][For $s U<=delta$ apply Cauchy–Schwarz, and otherwise use $U<=s U^2/delta$⁠. With $delta=sqrt(s)$ the bound vanishes uniformly because $Y$ has no atom at $x$⁠. A sufficiently small positive gap lowers even worst-case cost.] $square$

#bi[따라서 $G_0-R>=0$⁠이면 모든 분포에서 합치는 편이 최적이다. 구간이 0을 가로지르면 분포에 따라 결론이 달라져도 최악 비용 기준은 합치는 쪽을 택한다.][If $G_0-R>=0$⁠, pooling is optimal for every law. If the interval straddles zero, individual laws disagree even though the minimax test favors pooling.]
#sub("반응에 물리적 한계가 있는 경우","A bounded-response refinement")
#bi[$l<=D<=u$⁠이고 $l<=d<=u$⁠라면 위쪽 끝점에서 $R$⁠을 다음 값으로 바꾼다.][Under $l<=D<=u$ with $l<=d<=u$⁠, replace $R$ in the upper endpoint by]
$ min(R, H m(d-l), H (1-m)(u-d)). $
#bi[실제로 공분산 항은 $m(d-d_E)=(1-m)(d_L-d)$⁠이다. 이 두 제약을 지키는 최대 $z>=0$⁠을 위 극단 분포에 쓰면 상한에 도달한다. 따라서 수정한 상한으로 같은 최악 비용 검정을 할 수 있다.][Indeed the centered moment equals $m(d-d_E)=(1-m)(d_L-d)$⁠. Taking the largest feasible nonnegative $z$ in the extremal construction attains this bound, so the minimax test remains exact.]
#head("5","여유 시간이 바꾸는 두 날짜","How slack changes the optimal dates")

#bi[로지스틱 확률변수 $Z$⁠의 분위수 함수를 $Q(u)=ln(u/(1-u))$⁠라 하자. $Y=8+2 Z$⁠, $D=lambda Z$⁠, $lambda>=0$⁠으로 둔다. 목표일을 고정하고 간격을 하루 늘리면 평균 완료 시점은 그대로이고 분포의 척도가 $lambda$⁠만큼 커진다. 날짜의 단위는 일이다.][Let $Z$ have logistic quantile function $Q(u)=ln(u/(1-u))$⁠. Set $Y=8+2 Z$ and $D=lambda Z$ with $lambda>=0$⁠. Each extra day of slack increases the scale by $lambda$ without changing the mean at fixed $t$⁠. Dates are in days.]

$ A=B=1, quad alpha=0.6, quad b=0.9, quad rho=0.2, quad v=0.4, quad k=0.05. $

#bi[$a=0.5$⁠, $m=0.7$⁠이다. $M(u)=-integral_0^u Q(z) dif z=-u ln u-(1-u)ln(1-u)$⁠로 놓으면 정리 1에서 $G=-0.15+2 lambda M(0.7)$⁠이다. 따라서 두 날짜가 합쳐지는 경계는 $lambda_c=0.15/(2M(0.7)) approx 0.12278$⁠이다.][Here $a=0.5$ and $m=0.7$⁠. Define $M(u)=-integral_0^u Q(z) dif z=-u ln u-(1-u)ln(1-u)$⁠. Theorem 1 gives $G=-0.15+2 lambda M(0.7)$⁠. The dates merge at $lambda_c=0.15/(2M(0.7)) approx 0.12278$⁠.]
#block(above:18pt,below:20pt,breakable:false)[#align(center,image("gap.svg",width:88%))#v(-2pt)#block(inset:(x:15mm))[#set par(justify:false);#align(center,text(size:.92em)[#bi[*그림 2.* 가로축은 간격에 따른 척도 변화율이다. 위 곡선은 납기 준수율, 아래 곡선은 팀 목표 달성률이다.][*Figure 2.* Scale response on the horizontal axis. The upper curve tracks the promise, the lower the team target.]])]]
#block(above:16pt,below:18pt)[#align(center,table(columns:6,align:right,inset:(x:9pt,y:4.6pt),stroke:none,fill:(x,y)=>if y==0 {pale} else if calc.even(y) {rgb("#f5f5f5")},
[$lambda$], [#bi[목표일][Target]], [#bi[납기일][Promise]], [$p$], [$q$], [#bi[비용 절감][Cost saved]],
[0.000],[10.50],[13.57],[55.00%],[85.00%],[0.22176],
[0.050],[11.16],[13.02],[60.91%],[79.09%],[0.07964],
[0.100],[11.84],[12.39],[67.18%],[72.82%],[0.00759],
[0.150],[12.12],[12.12],[70.00%],[70.00%],[0.00000]))]

#bi[표의 절감액은 단일 마감일의 최소 비용 6.44346에서 최적 비용을 뺀 값이다. $lambda=0.1$⁠에서 두 날짜를 나눠 얻는 이득은 약 0.12%다. 두 날짜를 따로 알리는 고정비가 0.01만 돼도 한 날짜가 더 낫다.][Savings are relative to the best pooled cost of 6.44346. At $lambda=0.1$ the gain is about 0.12%. A fixed cost of just 0.01 for communicating two dates would reverse the decision.]

#bi[정리 2에서 같은 평균 $d=0$⁠과 $tau=0.2$⁠만 알면 $G$⁠의 범위는 약 $[-0.33330,0.03330]$⁠이다. 같은 평균과 분산을 갖는 양 끝의 두 분포가 정반대 결론을 낸다.][With only $d=0$ and $tau=0.2$⁠, Theorem 2 gives a range of approximately $[-0.33330,0.03330]$ for $G$⁠. The two endpoint laws have identical means and variances yet give opposite decisions.]
#sub("50%를 적용하는 두 방식","Two uses of the 50% rule")
#bi[예를 들어 $lambda=0$⁠일 때 두 날짜를 모두 중앙값인 10일로 정하면 기대비용은 약 6.77259다. 팀의 목표일만 10일로 정하고 납기일은 따로 고르면 약 6.23171이다. 50%라는 판단 자체보다 그 날짜를 고객에게도 약속하는지가 더 큰 차이를 만든다.][At $lambda=0$⁠, using the median of day 10 for both dates costs about 6.77259. Keeping the internal date at day 10 but optimizing the promise costs about 6.23171. In this example, which date receives the 50% rule matters more than the small adjustment in the team’s target.]
#head("6","계산과 적용 절차","Computation and use")

#sub("분리된 날짜의 계산","Computing separate dates")

#bi[5절에서 $lambda<lambda_c$⁠이면 $K_x=K_s=0$⁠이다. $E[Z ind{Z<=Q(u)}]=-M(u)$⁠를 대입하면 다음 두 식이 나온다.][In Section 5, if $lambda<lambda_c$ then $K_x=K_s=0$⁠. Substituting $E[Z ind{Z<=Q(u)}]=-M(u)$ gives]

$ p+q=1.4, quad 0.9-q=0.05+lambda (M(p)+M(q)). $

#bi[두 번째 식의 우변에서 좌변을 빼고 $q=1.4-p$⁠를 대입한다. $p=0.5$⁠에서 양수, $p=0.7$⁠에서 음수다. 도함수는 $lambda (Q(q)-Q(p))-1$⁠이다. 이 구간에서 $lambda_c Q(0.9)<1$⁠이므로 근은 하나다. $Delta=Q(q)-Q(p)$⁠로 놓으면][Subtract the left side of the second equation from its right and set $q=1.4-p$⁠. The result is positive at $p=0.5$ and negative at $p=0.7$⁠. Its derivative is $lambda (Q(q)-Q(p))-1$⁠. Since $lambda_c Q(0.9)<1$ on this bracket, there is a unique root. With $Delta=Q(q)-Q(p)$⁠,]

$ s=(2 Delta)/(1-lambda Delta), quad t=(8+(2+lambda s)Q(p))/0.8. $

#bi[간격이 늘어도 완료 시점이 달라지지 않으면 $lambda=0$⁠이다. 이때 간격 유지 비용까지 0으로 낮추면 팀 목표는 50%, 고객 약속은 90%가 된다.][When the gap has no effect on progress, $lambda=0$⁠. If maintaining the gap is also free, the internal target is 50% and the promise is 90%.]

#sub("현장 자료로 검증할 가설","A design for empirical testing")

#bi[제조 일정 연구 MKT05의 285는 주어진 작업 시간과 운반 조건에서 계산한 최단 시간이다.#cite(7) 이 값만으로 285 안에 끝날 확률을 알 수는 없다. 실제 지연을 반영하려면 각 작업을 시작할 때 정한 두 날짜와 변경 이력, 완료 시점, 지연 비용을 기록해야 한다.][The MKT05 scheduling result of 285 is a minimum for specified processing and transport times.#cite(7) It gives no probability of finishing by 285 under disruptions. Record both original dates, revisions, completion and delay costs for each job.]

#bi[위험이 낮고 서로 비슷한 업무에서 두 날짜를 함께 미루는 실험과 납기일만 미루는 실험을 구분한다. 전자는 $rho$⁠를, 후자는 $d$⁠를 추정하는 데 쓴다. 평균만으로는 $tau$⁠를 알 수 없다. 반응의 표준편차는 별도 근거로 상한을 정하거나 여러 상한에서 결론을 비교한다.][For comparable low-risk tasks, distinguish randomized common shifts from randomized changes to the promise alone. These estimate $rho$ and $d$⁠, respectively. Means do not identify $tau$⁠. Justify its bound separately or report decisions over a range of bounds.]

#bi[다른 방법은 처음부터 $G$⁠를 추정하는 것이다. 별도 표본에서 단일 목표일을 정하고 이를 고정한 채 작은 간격을 무작위로 배정한다. 평균 비용 차이를 간격으로 나눈 값이 작은 간격에서 어떻게 변하는지 확인한다. 관찰자료만 쓰면 애초에 어려운 업무에 더 긴 시간을 주는 선택 편향이 생긴다.][Alternatively, estimate $G$ directly. Select the common date on a separate sample, hold the target fixed, then randomize small gaps against zero. Examine mean cost differences per day of gap as the gap shrinks. In observational data, harder projects may receive more slack to begin with.]

#sub("예측제어와 약속의 제약","Replanning under a commitment")

#bi[모델 예측 제어처럼 새 정보가 들어오면 남은 작업의 분포를 갱신한다.#cite(8) 이미 납기일 $r$⁠을 약속했다면 $t+s=r$⁠을 고정하고 다시 푼다. 이때 정리 1의 가중평균은 일반적으로 유지되지 않는다. 이 논문은 여러 시점에 걸친 최적 정책을 증명하지 않는다.][As in model predictive control, update the remaining-work distribution as information arrives.#cite(8) Once date $r$ is promised, solve again subject to $t+s=r$⁠. The weighted identity need no longer hold. The results do not establish a dynamically optimal policy.]
#bi[예측의 정확성과 결정의 성과는 따로 평가한다. 다음 기간의 자료로 예상 확률과 실제 준수율을 비교하고, 정책별 평균 비용과 품질도 함께 보고한다. 초기 목표를 바꿔 기록하면 늦은 작업을 제때 마친 것처럼 보이게 할 수 있다.][Evaluate calibration and decisions separately. Compare probabilities with observed hit rates on later jobs and report cost and quality by policy. Overwriting original targets can turn apparent misses into hits.]
#head("7","결론과 재현 자료","Conclusions and replication")

#bi[성공 확률을 높이면 얻는 가치가 얼마나 줄어드는지 먼저 물어야 한다. 일정에서는 목표를 바꾸면 결과까지 바뀔 수 있다. 여유 시간이 주로 늦을 작업을 더 늦춘다면 두 날짜를 나눌 이유가 약해진다. 반대로 그 작업에 추가 자원을 배정해 지연을 줄인다면 두 날짜를 나누는 편이 더 유리해진다.][Start by asking how much value is lost in exchange for better odds. A deadline may change the outcome itself. If extra slack delays jobs that would already finish late, the case for separate dates weakens. If it instead unlocks resources that shorten those delays, the case strengthens.]

#bi[이 결론은 두 날짜에 대한 선형 반응과 구간별 선형 비용을 전제로 한다. 날짜가 바뀌면 작업을 포기하거나 품질을 낮추는 경우에는 그 결과까지 효용에 넣어야 한다. 안전 기준과 계약상 의무는 먼저 제약으로 둔다.][These conclusions assume affine responses and piecewise linear costs. If a deadline induces abandonment or lower quality, value those outcomes explicitly. Impose safety requirements and contractual obligations as feasibility constraints.]

#sub("계산 검증과 연구 기여","Verification and contributions")

#bi[실측 자료를 사용하지 않았다. 첨부한 #raw("verify.py")⁠는 파이썬 표준 라이브러리로 표와 극단 사례를 재현한다. $lambda$⁠를 0부터 0.20까지 0.01씩, $k$⁠를 0부터 0.25까지 0.025씩 바꾼 231가지 조합에서 원래 비용식을 별도로 계산했다. 목표일 6일부터 17일, 간격 0일부터 8일까지 0.25일 단위로 조사한 최솟값과 해석해의 차이는 모두 0.01 미만이었다.][No field data were used. The accompanying #raw("verify.py") uses standard Python to reproduce the table and extremal cases. Across 231 combinations of $lambda$ from 0 to 0.20 in steps of 0.01 and $k$ from 0 to 0.25 in steps of 0.025, a separate calculation of the original cost on a quarter-day grid (targets 6 to 17, gaps 0 to 8) came within 0.01 of the analytical minimum in every case.]

#bi[여형준이 연구 질문과 마감일 사례를 제안했다. OpenAI Codex를 사용해 모형과 증명, 코드, 그림, 한영 원고를 작성했다. 외부 동료 심사나 독립적인 실증 검증을 거치지 않았다. 최초 발견을 주장하지 않는다.][HyeongJun Yeo proposed the research question and deadline example. OpenAI Codex assisted with model formulation, proofs, code, figures and both manuscripts. This working paper has had no external peer review or independent empirical validation. No priority claim is made.]

#sub("참고문헌","References")
#let ref(n,body)=block(above:8pt,below:8pt)[#set par(hanging-indent:18pt,leading:.38em,justify:false)
#text(size:.94em)[#text(fill:teal,weight:700)[[#n]] #h(3pt)#body]]
#ref(1)[D. Patel (2026). Interview with Elon Musk, 5 February. _Dwarkesh Podcast_. #link("https://www.dwarkesh.com/p/elon-musk")[Transcript, discussion of deadlines.]]
#ref(2)[J. W. Atkinson (1957). Motivational determinants of risk-taking behavior. _Psychological Review_ 64, 359–372. #link("https://doi.org/10.1037/h0043445")[doi.org/10.1037/h0043445]]
#ref(3)[T. Gneiting (2011). Quantiles as optimal point forecasts. _International Journal of Forecasting_ 27, 197–207. #link("https://doi.org/10.1016/j.ijforecast.2009.12.015")[doi.org/10.1016/j.ijforecast.2009.12.015]]
#ref(4)[T. Gneiting and A. E. Raftery (2007). Strictly proper scoring rules, prediction, and estimation. _JASA_ 102, 359–378. #link("https://doi.org/10.1198/016214506000001437")[doi.org/10.1198/016214506000001437]]
#ref(5)[J. Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt (2020). Performative prediction. _PMLR_ 119, 7599–7609. #link("https://proceedings.mlr.press/v119/perdomo20a.html")[Proceedings and paper.]]
#ref(6)[V. Portougal and D. Trietsch (2006). Setting due dates in a stochastic single machine environment. _Computers & Operations Research_ 33, 1681–1694. #link("https://doi.org/10.1016/j.cor.2004.11.014")[doi.org/10.1016/j.cor.2004.11.014]]
#ref(7)[H. J. Yeo (2026). An optimal two-vehicle schedule for MKT05. Working paper. #link("https://ingicheok.vercel.app/en/math/mkt05")[Paper and verification files.]]
#ref(8)[J. B. Rawlings, D. Q. Mayne and M. M. Diehl. _Model Predictive Control: Theory, Computation, and Design_, 2nd ed., Nob Hill. #link("https://sites.engineering.ucsb.edu/~jbraw/mpc/")[Book and supplements.]]
