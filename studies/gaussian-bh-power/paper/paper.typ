#let ko = sys.inputs.at("lang", default: "en") == "ko"
#let tr(en, kr) = if ko {kr} else {en}
#let title = tr("A two-thirds logarithmic exponent for the false discovery rate of Gaussian Benjamini-Hochberg testing","가우스 BH 검정 거짓발견률의 로그 3분의 2승 상한")
#let short = tr("False discovery rate of Gaussian BH","가우스 BH 검정의 거짓발견률 상한")
#let author = "HyeongJun Yeo"
#set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 30))
#let ink = rgb("#172735")
#let mark = rgb("#075952")
#let shade = rgb("#506675")
#let body = tr(("New Computer Modern",), ("Pretendard","New Computer Modern"))
#let headingface = tr("New Computer Modern", "Pretendard")
#set page(paper: "a4", margin: (x: 23mm, top: 24mm, bottom: 23mm),
  header-ascent: 7mm, footer-descent: 7mm,
  header: context if counter(page).get().first() > 1 [
    #set text(font: headingface, size: 8.7pt, weight: tr(400,500), fill: shade)
    #tr[H. J. Yeo][여형준] #h(1fr) #short
    #v(-4pt)#line(length: 100%, stroke: 0.4pt + shade)
  ],
  footer: context [
    #set text(font: headingface, size: 8.8pt, fill: shade)
    #tr[30 December 2026][2026년 12월 30일] #h(1fr) #counter(page).display()
  ])
#set text(font: body, size: tr(10.7pt, 10.3pt), lang: tr("en","ko"), fill: ink, hyphenate: not ko)
#set par(justify: true, leading: tr(.55em,.78em), spacing: tr(.8em,.9em), linebreaks: "optimized")
#show math.equation: set text(font: "New Computer Modern Math", size: tr(1em,1.04em))
#show math.equation.where(block: true): set block(above: .8em, below: .8em, breakable: false)
#show math.equation.where(block: false): eq => if repr(eq.body).len() < 250 {box(eq)} else {eq}
#show heading: set text(font: headingface, weight: 700, fill: mark)
#show heading.where(level: 1): set text(size: tr(15pt,14pt))
#show heading.where(level: 2): set text(size: tr(12pt,11.5pt), fill: ink, weight: tr(700,600))
#show heading.where(level: 1): set block(above: 1.4em, below: .93em, sticky: true)
#show heading.where(level: 2): set block(above: 1.15em, below: .64em, sticky: true)
#show link: set text(fill: mark)
#let sec(n,en,kr) = heading(level:1)[#n#h(.62em)#tr(en,kr)]
#let sub(en,kr) = heading(level:2, tr(en,kr))
#let lead(en,kr) = block(above:.9em, below:.4em, sticky:true, text(weight: tr(700,600), tr(en,kr)))
#let panel(content) = block(width: 100%, above: 1em, below: 1em, inset: (x: 11pt, y: 9pt),
  fill: rgb("#eef6f5"), stroke: (left: 1.65pt + mark), breakable: false, content)
#let num(n,content) = {
  set math.equation(numbering: (..args) => text(font: body, size: .92em, fill: shade)[(#n)])
  content
}
#let ind = math.bb("1")
#let Prb = math.op("P")
#let Exp = math.op("E")
#let Var = math.op("Var")
#let dist = math.op("dist")
#let BH = math.op("BH")
#let FDR = math.op("FDR")
#let hdr = tr[A two-thirds logarithmic exponent \ for the false discovery rate of \ Gaussian Benjamini-Hochberg testing][가우스 BH 검정 거짓발견률의 \ 로그 3분의 2승 상한]
#block[
  #set par(justify: false, leading: .42em)
  #text(size: 9.6pt, weight: tr(700,600), fill: mark)[#tr[Multiple testing][다중 검정]]
  #v(.3em)
  #text(font: headingface, size: tr(23pt,21pt), weight: 700)[#hdr]
  #v(.55em)
  #text(weight: tr(700,600))[#author]#h(.8em)#text(fill: shade, size: 9.6pt)[College of Pharmacy, Yonsei University]
]


#let divg = math.op("div")
#let ex = math.bb("E")
#let prob = math.bb("P")

#let trc = math.op("tr")


#let ctag(n) = text(fill:mark)[\[#n\]]

#panel[
#tr[The number $m$ of tests may grow as any fixed power of the reciprocal nominal level $1/q$. Write $L=log(2m)$. For every fixed $A>0$ there are $C_A$ and $L_(0)(A)$ such that the supremum of the false discovery rate over all Gaussian means and correlations, right-tailed or two-tailed, is at most $C_A q L^(2/3)(log L)^(4/3)$ whenever $L_(0)(A)<=L<=A log(1/q)$. We compare counts at successive variance cutoffs and move two kinds of rank events separately.][검정 수 $m$이 명목수준의 역수 $1/q$의 고정된 거듭제곱 이하일 때 거짓발견률의 상한을 구한다. $L=log(2m)$으로 두자. 고정한 $A>0$마다 상수 $C_A$와 $L_(0)(A)$가 있어 $L_(0)(A)<=L<=A log(1/q)$이면 거짓발견률은 $C_A q L^(2/3)(log L)^(4/3)$ 이하이다. 평균과 상관관계에 제한을 두지 않는 가우스 검정에서 오른쪽 단측과 양측을 모두 다룬다. 분산의 기준값을 바꾸며 통과한 검정 수를 비교하고 두 종류의 순위 사건을 나누어 옮긴다.]
]

#sec(1,"Model and bound","모형과 상한")

#tr[Let $W$ be standard Gaussian in any finite dimension. Use $Z_i=mu_i+u_i^⊤ W$, $norm(u_i)=1$, $1<=i<=m$. Write $Q,phi$ for the standard normal upper tail and density. Use the same convention throughout a family.][임의의 유한 차원에서 $W$가 표준 가우스 벡터라고 하자. $Z_i=mu_i+u_i^⊤ W$, $norm(u_i)=1$, $1<=i<=m$으로 둔다. 표준정규분포의 오른쪽 꼬리확률을 $Q$, 밀도를 $phi$로 쓴다. 한 집단에서는 다음 두 방식 중 하나만 쓴다.]

#tr[- $b=1$. Take $p_i=Q(Z_i)$ and true nulls $mu_i<=0$.
- $b=2$. Take $p_i=2Q(abs(Z_i))$ and true nulls $mu_i=0$. Use both signed rows $(mu_i,u_i),(-mu_i,-u_i)$.][
- $b=1$이면 $p_i=Q(Z_i)$이고 $mu_i<=0$일 때 귀무가설이 참이다.
- $b=2$이면 $p_i=2Q(abs(Z_i))$이고 $mu_i=0$일 때 귀무가설이 참이다. 각 검정에 두 행 $(mu_i,u_i),(-mu_i,-u_i)$를 쓴다.]

#tr[For $0<q<1/4$ and real $0<s<=m$, using natural logarithms, put][$0<q<1/4$와 실수 $0<s<=m$에 대해 자연로그를 써서 다음과 같이 둔다.]
$ D=log(1/q), quad L=log(2m), quad H=log L, quad x_s=Q^(-1)((q s)/(b m)), quad X=x_m. $
#tr[A row passes if its score is at least the threshold. Only one sign can pass a positive threshold. Benjamini-Hochberg (BH) #ctag(1) takes the largest integer $R$ with at least $R$ passers at $x_R$, or zero if none. At $R>0$ exactly $R$ rows pass by maximality. The false discovery rate (FDR) is the expected proportion of true nulls among those passers, with zero proportion at $R=0$. Write $S_(b)(m,q)$ for its supremum over the stated models.][점수가 문턱값 이상인 행을 통과한 행이라고 한다. 양의 문턱값에서는 한 부호만 통과할 수 있다. Benjamini-Hochberg(BH) 절차 #ctag(1)는 $x_R$을 통과한 행이 $R$개 이상인 가장 큰 정수 $R$을 택한다. 없으면 0을 택한다. $R>0$이면 최대성에 의해 정확히 $R$개가 통과한다. 이들 중 귀무가설이 참인 비율의 기댓값이 거짓발견률이다. $R=0$이면 비율을 0으로 둔다. 위 모형 전체에서 거짓발견률의 최소상계(supremum)를 $S_(b)(m,q)$로 쓴다. 이 값을 실제로 갖는 모형이 있다고 가정하지는 않는다.]

#panel[
#tr[*Theorem.* For each fixed $A>0$ and either $b$, uniformly for $L<= A D$ with $L$ sufficiently large in terms of $A$,][*정리.* $A>0$을 고정하자. $L<= A D$이고 $L$이 $A$에 비해 충분히 크면 두 검정 방식 모두에 다음 상한이 성립한다.]
#num(1)[$ S_(b)(m,q)<= C_A q L^(2/3) H^(4/3). $]
]
#tr[This includes $m=ceil(q^(-a))$ for every fixed $a>0$. Any fixed $A>a$ works once $q$ is small enough. Means are unrestricted and the covariance matrix may be singular. The estimate is asymptotic. Its constant may depend on $A$.][이는 고정된 $a>0$에 대해 $m=ceil(q^(-a))$인 경우를 포함한다. $A>a$인 상수를 하나 고정하면 충분히 작은 $q$에서 조건을 만족한다. 평균에는 제한이 없고 공분산행렬이 특이해도 된다. 점근 상한의 상수는 $A$에 따라 달라질 수 있다.]
#pagebreak(weak:true)
#sub("Scope of the proof","증명의 범위")
#tr[The harmonic bound under general dependence #ctag(2) is of order $q log m$. With no family-size restriction the Gaussian order is $q D$ by Wei #ctag(3) and Hoxha #ctag(4). For polynomial growth the restriction on the number of tests permits the smaller power in (1). The estimate leaves a gap and does not determine the unrestricted coefficient.][의존구조가 임의일 때 조화수를 이용한 상한 #ctag(2)의 차수는 $q log m$이다. 검정 수에 제한이 없는 가우스 모형에서 Wei #ctag(3)와 Hoxha #ctag(4)의 결과를 합치면 차수는 $q D$이다. 검정 수가 다항식 범위에 머물면 (1)처럼 더 작은 지수를 얻는다. 이 지수가 최적인지와 검정 수 제한이 없을 때의 정확한 계수는 남은 문제다.]

#tr[We build on Hoxha #ctag(5), Lemma 9 and Section 12. We prove all the estimates used below. First, translating a set at one covariance cutoff keeps its images in a wider event at the preceding cutoff. The two probability costs then multiply. Second, we transport events with many strongly negative correlations separately. This removes an accumulated error from the main comparison.][Hoxha #ctag(5)의 보조정리 9와 12절을 바탕으로 하며, 아래에서 쓰는 추정은 모두 증명한다. 한 공분산 기준에서 집합을 평행이동하면 그 상이 직전 기준에서 정한 더 넓은 사건에 들어간다. 이때 두 확률 상한을 곱할 수 있다. 또 음의 상관이 강한 행이 많이 통과한 사건을 별도로 옮긴다. 이렇게 하면 주된 비교에서 이동할 때마다 오차가 쌓이는 문제를 피할 수 있다.]

#sub("Gaussian tail estimates","정규분포의 꼬리확률")
#tr[For $y>0$, integration by parts gives $Q(y)=phi(y)/y-integral_y^infinity phi(r)r^(-2) dif r$. Bounding the integral by $Q(y)/y^2$ and substituting constant multiples of $sqrt(D)$ gives, for large $L$,][$y>0$에서 부분적분하면 $Q(y)=phi(y)/y-integral_y^infinity phi(r)r^(-2) dif r$이다. 적분을 $Q(y)/y^2$로 제한하고 $sqrt(D)$의 상수배를 대입하면 큰 $L$에서 다음을 얻는다.]
#num(2)[$ y<phi(y)/Q(y)< y+1/y, quad sqrt(D)<=X<=x_1<=C_A sqrt(D). $]
#tr[Fix the constant in (2), then choose $0<kappa<1/100$ so small that $10kappa x_1^2<=D/4$. For $x in [X,x_1]$ and $k>0$ put $K(s)=k Q(x+s/x)/Q(x)$. On $abs(s)<=301H$, (2) gives uniformly][(2)의 상수를 정한 뒤 $10kappa x_1^2<=D/4$가 되도록 $0<kappa<1/100$을 작게 택한다. $x in [X,x_1]$과 $k>0$에 대해 $K(s)=k Q(x+s/x)/Q(x)$로 둔다. (2)에 의해 $abs(s)<=301H$에서 균일하게 다음이 성립한다.]
#num(3)[$ (log K)'(s)&=-1+O_(A)((1+abs(s))/x^2), \
 K(s)&=k exp(-s+O_(A)((abs(s)+s^2)/x^2)). $]

#sec(2,"A count near its upper bound","상한에 가까운 통과 행 수")
#tr[Choose $sqrt(L)<=w<=L$ and put, with any fixed $C_*>=1$,][$sqrt(L)<=w<=L$과 임의의 상수 $C_*>=1$을 택하고 다음과 같이 둔다.]
$ B=ceil((w/H)^(1/3)), quad lambda_0=B/w, quad e_0=C_* H lambda_0. $
#tr[Constants through Section 6 may also depend on $C_*$. Let $G$ be standard Gaussian in any finite dimension. Take $k>=1$ and at most $min(e^L,C_A k x exp(x^2/2-D))$ affine scores][6절까지는 상수가 $C_*$에도 의존할 수 있다. $G$는 임의의 유한 차원의 표준 가우스 벡터다. $k>=1$로 두고 아래와 같은 아핀 점수 함수를 $min(e^L,C_A k x exp(x^2/2-D))$개 이하로 잡는다.]
$ z_(i)(G)=x(d_i+b_i^⊤ G-x), quad 1-kappa<=norm(b_i)^2<=1, quad n(s;G)=abs({i:z_(i)(G)>=s}). $
#panel[
#tr[*Count lemma.* The probability of the joint conditions][*통과 행 수에 관한 보조정리.* 다음 두 조건을 함께 만족할 확률을 생각하자.]
#num(4)[$ n(s;G)&<=(1+e_0)K(s) &&(-10<=s<=200H),\
 n(u;G)&>=(1-2L^(-8)) K(u) &&(exists u in [-2,0]) $]
#tr[is bounded by the following expression, uniformly even for unbounded $D/L$. The upper condition is required for every indicated $s$.][위쪽 부등식은 모든 $s$에서 성립해야 한다. 두 조건을 함께 만족할 확률은 $D/L$에 상한이 없어도 다음 값 이하이다.]
#num(5)[$ C(H^(3/2)sqrt(lambda_0)+H^5/x). $]
]

#tr[Call points of (4) admissible. Except on probability $O(L^(-50))$,][이하 (4)를 만족하는 점을 허용점이라 부른다. 확률 $O(L^(-50))$의 예외를 빼면 다음이 성립한다.]
#num(6)[$ max_i abs(b_i^⊤ G)<= C_1 sqrt(L), quad
 abs({i:b_i^⊤ G>(1-10kappa)x})<= k L^(-50). $]
#tr[Use a union bound for large $C_1$, then Markov's inequality since the expected count divided by $k$ is at most $C_A x exp(-D+10kappa x^2)$. Assume (4),(6) hold together with probability at least $L^(-4)$, as otherwise (5) is immediate.][큰 $C_1$을 써서 확률을 합한다. 둘째 수의 기댓값을 $k$로 나누면 $C_A x exp(-D+10kappa x^2)$ 이하이므로 마르코프 부등식을 적용한다. (4)와 (6)이 함께 성립할 확률은 $L^(-4)$ 이상이라 가정한다. 이보다 작으면 (5)는 바로 성립한다.]
#pagebreak(weak:true)

#sec(3,"Lists of directions","방향 목록")

#tr[Use $I_0={i:abs(d_i-x)<=(C_1+1)sqrt(L)}$. Under (6) this contains every row with $abs(z_i)<=6$, and $abs(z_i)/x<=C sqrt(L)$ on $I_0$. Take cutoffs $lambda=2^j lambda_0$ from $j=0$ through the last with $lambda<=H^(-4)$. There are $O(H)$ cutoffs for large $L$.][$I_0={i:abs(d_i-x)<=(C_1+1)sqrt(L)}$로 둔다. (6) 아래에서 $abs(z_i)<=6$인 모든 행이 $I_0$에 들어가고 이 집합에서 $abs(z_i)/x<=C sqrt(L)$이다. 기준값 $lambda=2^j lambda_0$는 $j=0$부터 $lambda<=H^(-4)$가 성립하는 마지막 값까지 택한다. 큰 $L$에서 기준값은 $O(H)$개다.]

#tr[Fix a cutoff. For a small $eta>0$ chosen in Section 4 let $R_0=1/(eta sqrt(lambda))$. Use the compact family of affine pairs][기준값을 고정한다. 4절에서 정할 작은 상수 $eta>0$에 대해 $R_0=1/(eta sqrt(lambda))$로 둔다. 다음 아핀함수 쌍의 콤팩트한 모임을 쓴다.]
$ f=sum_(i in I_0) p_i z_i/x, quad g=sum_(i in I_0) q_i z_i/x, quad 0<=p_i,q_i<=R_0 L^6/k, quad sum_(i)(p_i+q_i)<=R_0. $
#tr[Require $norm(nabla f)=1$ and $norm(nabla f+nabla g)<=delta_0$ for fixed $0<delta_0<1$ sufficiently small for the covering lemma in Section 10 with accuracy $1/4$. At (4),(6) the maxima of $f$ and $g$ are each at most][$norm(nabla f)=1$, $norm(nabla f+nabla g)<=delta_0$을 요구한다. $0<delta_0<1$은 10절에서 덮개 보조정리를 정확도 $1/4$로 적용할 수 있게 작게 잡는다. (4)와 (6)에서 $f$와 $g$의 최댓값은 각각 다음 값 이하이다.]
$ C R_0 H/x+C R_0 L^6 sqrt(L) n(200H;G)/k=O(1). $
#tr[Indeed $n(200H;G)<=C k L^(-200)$ by (3),(4), and $R_0<=C L^(1/3)H^(1/6)$. Both maxima are 2-Lipschitz. Their Gaussian expectations are at most $C sqrt(H)$ by the conditional expectation estimate of Section 10 and the assumed probability $L^(-4)$ or more.][실제로 (3), (4)에 의해 $n(200H;G)<=C k L^(-200)$이고 $R_0<=C L^(1/3)H^(1/6)$이다. 두 최댓값 함수의 립시츠 상수는 2 이하이다. 확률이 $L^(-4)$ 이상이라는 가정과 10절의 조건부 기댓값 추정에 의해 두 함수의 가우스 기댓값은 $C sqrt(H)$ 이하이다.]

#tr[Apply (17) with $P=50H$, $b_0=-6R_0/x$, $zeta=1/4$. Add negatives to the resulting list $cal(L)_lambda$ of unit vectors. Then $log(2+abs(cal(L)_lambda))<=C H$. Except on probability $L^(-50)$, the first slope of every such pair supported on $abs(z_i)<=5$ is within $1/4$ of the list. The empty family needs no list.][(17)에 $P=50H$, $b_0=-6R_0/x$, $zeta=1/4$를 쓴다. 얻은 단위벡터 목록 $cal(L)_lambda$에 부호를 바꾼 벡터도 추가하면 $log(2+abs(cal(L)_lambda))<=C H$이다. 확률 $L^(-50)$의 예외를 빼면 $abs(z_i)<=5$인 행에만 가중치를 둔 모든 쌍의 첫 기울기가 이 목록에서 거리 $1/4$ 안에 있다. 빈 모임에는 빈 목록을 쓴다.]

#sub("Rows pointing along the list","목록의 벡터와 내적이 큰 행")
#tr[Call a row $i in I_0$ aligned if $alpha_i=max_(xi in cal(L)_lambda) b_i^⊤ xi>=eta sqrt(lambda)/2$, with no aligned rows for an empty list. Let $A_lambda$ be the event that at least $k L^(-12)$ aligned rows have $abs(z_i)<=5$. Define $A_lambda^+$ by widening 5 to 6 and requiring][$i in I_0$ 중 $alpha_i=max_(xi in cal(L)_lambda) b_i^⊤ xi>=eta sqrt(lambda)/2$인 행을 정렬된 행이라고 하자. 목록이 비면 이런 행은 없다. 정렬된 행 중 $abs(z_i)<=5$인 행이 $k L^(-12)$개 이상인 사건을 $A_lambda$라 한다. 범위를 5에서 6으로 넓히고 아래 두 조건을 더한 사건을 $A_lambda^+$로 쓴다.]
$ n(-7;G)<=e^10 k, quad n(100H;G)<=k L^(-30). $
#tr[We claim the following bound, trivial for an empty list.][이 사건의 확률은 다음 값 이하이다. 목록이 비면 사건이 공집합이므로 바로 성립한다.]
#num(7)[$ prob(A_lambda^+)<= (C H^(5/2))/(x sqrt(lambda)). $]
#tr[For each aligned row choose a maximizing $xi_i$. Let $psi$ rise linearly from zero at $-7$ to one at $100H$, constant outside. For $a>0$ sum only over aligned rows.][정렬된 각 행에서 최댓값을 주는 $xi_i$를 택한다. $psi$는 $-7$에서 0, $100H$에서 1이 되도록 선형으로 증가하고 밖에서는 상수로 둔다. $a>0$이고 아래 합에는 정렬된 행만 쓴다.]
$ U=(sum_i psi(z_i) xi_i)/(a+sum_i psi(z_i)), quad divg U >= (x a sum_i psi'(z_i) alpha_i)/(a+sum_i psi(z_i))^2 >=0. $
#tr[The derivative estimate holds almost everywhere because $b_i^⊤ U<=alpha_i sum_j psi(z_j)/(a+sum_j psi(z_j))$. On $A_lambda^+$ the number $n_0$ in the open ramp is between $k L^(-12)$ and $e^10 k$, and at most $k L^(-30)$ reach its top. For some $a$ on a dyadic grid of $O(H)$ values, $a<=n_0<2a$. The divergence is then at least $c x sqrt(lambda)/H$. Gaussian integration by parts coordinatewise for this bounded Lipschitz field and integration of a Gaussian union bound give][$b_i^⊤ U<=alpha_i sum_j psi(z_j)/(a+sum_j psi(z_j))$여서 거의 모든 곳에서 위 미분 부등식이 성립한다. $A_lambda^+$에서는 열린 증가 구간 안에 있는 행의 수 $n_0$가 $k L^(-12)$ 이상 $e^10 k$ 이하이고 위 끝점에 도달한 행은 $k L^(-30)$개 이하이다. 두 배씩 커지는 $O(H)$개의 값 중 하나를 골라 $a<=n_0<2a$로 두면 발산이 $c x sqrt(lambda)/H$ 이상이다. 유계 립시츠 벡터장에 좌표별로 가우스 부분적분을 적용하고 꼬리확률의 합을 적분하면 다음을 얻는다.]
$ ex divg U=ex[G^⊤ U]<=ex max_(xi in cal(L)_lambda) abs(G^⊤xi)<=C sqrt(H). $
#tr[Sum over $a$ using nonnegativity. This proves (7).][발산이 음수가 아니므로 $a$에 대해 합하면 (7)이 성립한다.]


#pagebreak(weak:true)
#sec(4,"A displacement fixed by noisy data","잡음을 더한 관측값으로 정하는 이동")

#tr[Consider (4),(6) outside $A_lambda$ and the covering exception. Let $J=100 sqrt(H)$, take independent standard Gaussian $Z_0$, and observe $Y=G+Z_0/(x J)$. Completing the square, conditional on $Y$ we have][(4), (6)이 성립하는 점에서 $A_lambda$와 덮개 보조정리의 예외를 뺀다. $J=100 sqrt(H)$로 두고 독립인 표준 가우스 벡터 $Z_0$를 써서 $Y=G+Z_0/(x J)$를 관측한다. 완전제곱을 만들면 $Y$를 고정했을 때 다음 식이 성립한다.]
$ G=hat(G)+sigma Z/x, quad hat(G)=Y/(1+(x J)^(-2)), quad sigma=(J^2+x^(-2))^(-1/2), $
#tr[with $Z$ standard Gaussian. Let $V$ consist of unaligned rows of $I_0$ with $abs(z_(i)(hat(G)))<=4$. Except for joint probability $O(L^(-20))$, at the points in question][여기서 $Z$는 표준 가우스 벡터다. $I_0$에서 정렬되지 않고 $abs(z_(i)(hat(G)))<=4$인 행의 집합을 $V$라 하자. 결합확률이 $O(L^(-20))$인 예외를 빼면 위 조건을 만족하는 점에서 다음을 얻는다.]
#num(8)[$ abs(V)<=C_2 k, quad abs({i in I_0 ∖ V:abs(z_(i)(G))<=3})&<=2 k L^(-12),\
 abs({i in V:abs(z_(i)(G))>5})&<= k L^(-12). $]
#tr[For the middle bound condition on $G$. By (4) at most $O(k)$ unaligned rows are candidates. The change of each scaled score has absolute mean shift at most $C_1 sqrt(L)/(x J^2)=o(1)$ and standard deviation at most $1/J$. Leaving the window has probability at most $L^(-100)$. Apply Markov and the failure of $A_lambda$. By (6), $I_0$ contains all rows within 3. Conversely given $Y$, each row in $V$ misses the larger window with probability at most $L^(-100)$. Except on probability $O(L^(-70))$, such errors number at most $L^(-30)abs(V)$. The upper bound at $-5$ now gives (8) with $C_2=e^8$.][가운데 식을 보이기 위해 $G$를 고정한다. (4)에 의해 정렬되지 않은 후보는 $O(k)$개 이하다. 각 점수의 변화량은 평균의 절댓값이 $C_1 sqrt(L)/(x J^2)=o(1)$ 이하이고 표준편차는 $1/J$ 이하이다. 구간을 벗어날 확률은 $L^(-100)$ 이하이다. 마르코프 부등식과 $A_lambda$가 성립하지 않는다는 조건을 쓴다. (6)에 의해 점수의 절댓값이 3 이하인 행은 모두 $I_0$에 속한다. 반대로 $Y$를 고정하면 $V$의 각 행이 더 큰 구간을 벗어날 확률은 $L^(-100)$ 이하이다. 확률 $O(L^(-70))$인 예외를 빼면 이런 행은 $L^(-30)abs(V)$개 이하이다. $-5$에서 상한을 적용하면 $C_2=e^8$로 (8)을 얻는다.]

#tr[Set][다음과 같이 둔다.]
$ C_V=k^(-1) sum_(i in V)b_i b_i^⊤, quad
 r_i=cases(2 & quad b_i^⊤ C_V b_i>=lambda, -kappa & quad b_i^⊤ C_V b_i<lambda). $
#tr[For sufficiently large fixed $R_1$ there is a vector $h=h(V)$ satisfying][고정된 $R_1$을 충분히 크게 택하면 다음을 만족하는 벡터 $h=h(V)$가 존재한다.]
#num(9)[$ norm(h)<=R_1/sqrt(lambda), quad sum_(i in V) (r_i-b_i^⊤ h)_+<=k L^(-4). $]
#tr[Choose one for each feasible list and zero otherwise. Only finitely many lists occur. If (9) fails here, the compact convex set of vectors $(r_i-b_i^⊤ h)_(i in V)$ for $h$ in the ball is disjoint from the closed convex set $lr({y:sum_i (y_i)_+<=k L^(-4)})$. Their closest points give strict separation by their difference, by differentiating squared distance along segments. The normal giving a lower bound on the compact set must have nonnegative coordinates since the other set is unbounded down each axis. Scale its largest coordinate to one. Thus some $0<=w_i<=1$ satisfy][가능한 목록마다 하나를 택하고 나머지는 0으로 둔다. 목록은 유한 개다. 여기서 (9)가 실패하면 공 안의 $h$로 만드는 벡터 $(r_i-b_i^⊤ h)_(i in V)$의 콤팩트 볼록집합과 닫힌 볼록집합 $lr({y:sum_i (y_i)_+<=k L^(-4)})$은 만나지 않는다. 가장 가까운 두 점의 차벡터로 두 집합을 엄격히 분리할 수 있다. 두 점에서 각 집합 안으로 향하는 선분을 따라 거리의 제곱을 미분하면 된다. 둘째 집합은 각 좌표의 음의 방향으로 무한히 뻗으므로 첫째 집합에서 하한을 주는 법선의 성분은 모두 음수가 아니다. 가장 큰 성분을 1로 맞추면 어떤 $0<=w_i<=1$에 대해 다음을 얻는다.]
$ sum_i w_i r_i - (R_1/sqrt(lambda)) norm(sum_i w_i b_i)> k L^(-4). $

#sub("A contradiction from the list","방향 목록에서 얻는 모순")
#tr[The total weight exceeds $k L^(-4)/2$. Normalize to probabilities $pi_i$. Then][가중치의 합은 $k L^(-4)/2$보다 크다. 정규화한 확률 $pi_i$에 대해 다음이 성립한다.]
$ max_i pi_i<= 2 L^4/k, quad norm(sum_i pi_i b_i)<= 2sqrt(lambda)/R_1, quad sum_(i:r_i=2) pi_i>=kappa/(2+kappa). $
#tr[Remove rows with $abs(z_(i)(G))>5$, losing mass at most $2L^(-8)$ by (8). Do not renormalize. For a centered Gaussian $U$ of covariance $C_V$, summing over the remaining rows,][(8)에 의해 $abs(z_(i)(G))>5$인 행을 빼면 확률질량이 최대 $2L^(-8)$ 줄어든다. 남은 가중치는 그대로 둔다. 공분산이 $C_V$인 중심 가우스 벡터 $U$에 대해 남은 행으로 합하면 다음과 같다.]
$ ex sum_i pi_i abs(b_i^⊤ U)>=c_kappa sqrt(lambda), quad ex norm(U)<=sqrt(C_2). $
#tr[Indeed the absolute mean of a centered normal is $sqrt(2/pi)$ times its standard deviation by integration, and $trc C_V<=C_2$. Some unit direction has weighted absolute projection sum at least $c_kappa sqrt(lambda)/(2sqrt(C_2))$. Keep the more favorable sign. The subset has weighted vector sum of norm $ell>=eta sqrt(lambda)$ for fixed $0<eta<c_kappa/(4sqrt(C_2))$, independently of cutoff and list.][평균이 0인 정규변수의 절댓값을 적분하면 기댓값은 표준편차의 $sqrt(2/pi)$배이고 $trc C_V<=C_2$이다. 따라서 어떤 단위 방향에서 사영의 절댓값을 가중합하면 $c_kappa sqrt(lambda)/(2sqrt(C_2))$ 이상이다. 두 부호 중 합이 더 큰 쪽을 남긴다. $0<eta<c_kappa/(4sqrt(C_2))$로 고정하면 이 부분집합의 가중 벡터 합은 길이가 $ell>=eta sqrt(lambda)$이다. $eta$는 기준값이나 목록에 의존하지 않는다.]

#tr[Use the weights on this subset and its retained complement, divided by $ell$, to form a pair in Section 3. Their sum is at most $R_0$, each is at most $2 L^4 R_0/k$, and the first slope has norm one. The slope sum has norm at most][이 부분집합과 남은 여집합에 각각 가중치를 두고 모두 $ell$로 나누어 3절의 쌍을 만든다. 전체 가중치 합은 $R_0$ 이하이고 개별 가중치는 $2 L^4 R_0/k$ 이하이다. 첫 기울기의 길이는 1이고 두 기울기 합의 길이는 다음 값 이하이다.]
$ (2sqrt(lambda)/R_1+2 L^(-8))/ell<=delta_0 $
#tr[for sufficiently large $R_1,L$. A list vector within $1/4$ of the first slope has inner product above $1/2$ with it. Some row in the subset thus has projection at least $ell/2$ on that vector since the original weights sum to at most one. This contradicts the exclusion of aligned rows from $V$, proving (9).][마지막 부등식은 $R_1,L$이 충분히 크면 성립한다. 첫 기울기와 거리가 $1/4$ 이내인 목록 벡터는 그 기울기와 내적이 $1/2$보다 크다. 원래 가중치 합은 1 이하이므로 부분집합의 어떤 행은 그 벡터에 대한 사영이 $ell/2$ 이상이다. 이는 $V$에서 정렬된 행을 뺀 것과 모순이다. 따라서 (9)가 성립한다.]


#sec(5,"A simultaneous strip estimate","좁은 구간 안에 있는 행 수의 동시 추정")

#tr[Choose constants $C_3,C_4$ large in that order as below. Set][아래에서 정하는 순서대로 $C_3,C_4$를 크게 잡는다. 다음과 같이 둔다.]
$ t=C_4 H lambda, quad N=floor(1/(H^(3/2)sqrt(lambda))). $
#tr[Then $N$ tends uniformly to infinity, $N t=O(sqrt(lambda/H))=o(1)$, and $e_0<=kappa t/10$ when $C_4>=10 C_(*)/kappa$. For $-2<=u<=0$ and $v in {t,2t,...,2N t}$, let $T(u,v)$ consist of rows in $V$ with][그러면 $N$은 균일하게 무한대로 가고 $N t=O(sqrt(lambda/H))=o(1)$이다. $C_4>=10 C_(*)/kappa$이면 $e_0<=kappa t/10$이다. $-2<=u<=0$, $v in {t,2t,...,2N t}$에 대해 $V$ 안에서 다음을 만족하는 행의 집합을 $T(u,v)$라 한다.]
$ b_i^⊤ C_V b_i<lambda, quad u<=z_(i)(G)<=u+(1+2kappa)v. $
#tr[Except for additional probability $O(L^(-10))$, simultaneously at all these parameters on (4),(6),][확률 $O(L^(-10))$인 예외를 더 빼면 (4), (6)이 성립하는 점에서 위의 모든 매개변수에 대해 다음이 동시에 성립한다.]
#num(10)[$ abs(T(u,v))<(1-kappa)v K(u). $]
#tr[Take a mesh point $u_0<u$ within $2L^(-2)$ on a grid of spacing $L^(-2)$. Set $a=(1+3kappa)v$. Use all rows, independently of $Y$, in the field][간격이 $L^(-2)$인 격자에서 $u$보다 작고 거리가 $2L^(-2)$ 이내인 점 $u_0$을 고른다. $a=(1+3kappa)v$로 둔다. $Y$와 무관하게 모든 행을 써서 다음 벡터장을 만든다.]
$ U(G)=1/(x K(u_0))sum_i min(1,(z_(i)(G)-u_0)_+/a)b_i . $
#tr[It is monotone since each ramp is nondecreasing. Off finitely many hyperplanes,][각 항의 계수가 점수에 따라 감소하지 않으므로 이 벡터장은 단조이다. 유한 개의 초평면 밖에서 다음 식이 성립한다.]
$ D U=1/(a K(u_0)) sum_(i:u_0<z_i<u_0+a)b_i b_i^⊤ ≽0. $
#tr[By (4),(6) we have $norm(U)<=2/x$ and $G^⊤ U<=1-9kappa$. At most $(1+e_0) K(u_0)$ terms are nonzero and the possible $k L^(-50)$ large projections are each $O_(A)(x)$.][(4), (6)으로부터 $norm(U)<=2/x$, $G^⊤ U<=1-9kappa$를 얻는다. 0이 아닌 항은 $(1+e_0)K(u_0)$개 이하이고 큰 사영은 $k L^(-50)$개 이하이며 각각 $O_(A)(x)$이다.]

#tr[If (10) fails assign weights in $[0,1]$ on $T(u,v)$ totaling $(1-kappa)v K(u)$. These terms lie in the open strip since $2L^(-2)<kappa t$. Their weighted contribution $M$ to $D U$ satisfies][ (10)이 실패하면 $T(u,v)$에 합이 $(1-kappa)v K(u)$인 가중치를 각각 $[0,1]$ 안에서 준다. $2L^(-2)<kappa t$라서 이 항들은 열린 구간 안에 있다. 가중치를 곱한 항들이 $D U$에 기여하는 행렬 $M$은 다음을 만족한다.]
$ 0≼M≼D U, quad trc M>= ((1-kappa)^2 K(u))/((1+3kappa)K(u_0))>=1-6kappa, quad trc (M^2)<= C lambda/v . $
#tr[For the last inequality, each used row has sum of squared inner products with all rows of $V$ below $k lambda$. Expand the trace using total weight $O(v k)$ and $K(u_0)≍ k$.][마지막 부등식은 사용한 각 행과 $V$의 모든 행 사이의 내적을 제곱해 더하면 $k lambda$보다 작다는 점에서 나온다. 대각합을 전개하고 전체 가중치 $O(v k)$와 $K(u_0)≍ k$를 쓴다.]

#tr[The piecewise affine map $G mapsto G+s U(G)$, $s=C_3 H$, is injective by monotonicity. Its local log ratio of image to source Gaussian volume satisfies][단조성에 의해 $s=C_3 H$에 대한 조각별 아핀 사상 $G mapsto G+s U(G)$는 일대일이다. 변환 뒤와 변환 전의 국소 가우스 부피 비율에 로그를 취하면 다음을 얻는다.]
$ &log det(I+s D U)-s G^⊤ U-s^2 norm(U)^2/2 \
 &quad >= s(trc M-G^⊤ U)-s^2/2(trc(M^2)+norm(U)^2) >=30H. $
#tr[The determinant increases in positive semidefinite order, by conjugating with $(I+s M)^(-1/2)$. Use $log(1+y)>=y-y^2/2$ for $y>=0$. Choose $3kappa C_3>60$, then $C_4$ so the cost from $C lambda/v<=C/(C_4 H)$ is at most $10H$. The other cost $O(H^2/x^2)$ tends to zero. For each grid choice the actual log ratio reaches $30H$ on probability at most $L^(-30)$, by change of variables on the affine pieces. The boundary hyperplanes are null. A union over $O(L^2 N)$ grid choices proves (10), with no union over possible $V,M$.][양쪽에 $(I+s M)^(-1/2)$을 곱해 비교하면 양의 준정부호 순서에 따라 행렬식이 증가함을 알 수 있다. $y>=0$에서 $log(1+y)>=y-y^2/2$를 쓴다. $3kappa C_3>60$이 되게 하고 $C lambda/v<=C/(C_4 H)$에서 생기는 비용이 $10H$ 이하가 되게 $C_4$를 택한다. 나머지 비용 $O(H^2/x^2)$는 0으로 간다. 아핀 조각별로 변수를 바꾸면 각 격자 선택에서 실제 로그 비율이 $30H$ 이상일 확률은 $L^(-30)$ 이하이다. 경계 초평면의 확률은 0이다. $O(L^2 N)$개 격자 선택에 대해 확률을 합하면 (10)이 성립한다. 가능한 $V,M$마다 확률을 더할 필요가 없다.]

#sec(6,"Translations at consecutive cutoffs","연속한 두 기준값에서의 평행이동")
#tr[For an admissible point satisfying (6) choose the smallest cutoff for which $A_lambda$ fails. If none exists, (3),(4) give $A_lambda^+$ at the last cutoff, and (7) costs $O(H^(9/2)/x)$. Remove the exceptions of Sections 3 to 5, at total cost $O(H L^(-10))$ across cutoffs. At a selected cutoff and fixed $Y$, translate the retained conditional set by][(6)을 만족하는 허용점에서 $A_lambda$가 실패하는 가장 작은 기준값을 고른다. 그런 값이 없으면 (3), (4)에 의해 마지막 기준값에서 $A_lambda^+$가 성립하고 (7)에 따른 비용은 $O(H^(9/2)/x)$이다. 3절부터 5절의 예외를 모든 기준값에서 합한 비용은 $O(H L^(-10))$이다. 이를 빼고 선택된 기준값과 $Y$를 고정하여 남은 조건부 집합을 다음과 같이 옮긴다.]
#num(11)[$ G mapsto G+j t h/x, quad 1<=abs(j)<=N, quad j in ZZ. $]
#tr[All $2N$ images are disjoint. Otherwise two retained points satisfy $G'=G+v h/x$ for a positive multiple $v$ of $t$ at most $2N t$. Choose $u$ witnessing (4) at $G$. A row passing $u$ there but lost at $u+v$ at $G'$ must satisfy $abs(z_(i)(G))<=3$ since $v norm(h)=O(H^(-1/2))$. Discard the omissions in (8) and at most $k L^(-4)/kappa$ rows with deficit above $kappa$ in (9). Remaining rows with $r_i=2$ cannot be lost. All other losses are in (10). Thus][$2N$개의 상은 서로 겹치지 않는다. 겹친다면 남은 두 점에서 $G'=G+v h/x$이고 $v$는 $2N t$ 이하인 $t$의 양의 정수배이다. $G$에서 (4)를 성립시키는 $u$를 잡는다. 여기서 $u$를 통과했지만 $G'$에서 $u+v$를 통과하지 못하는 행은 $v norm(h)=O(H^(-1/2))$이므로 $abs(z_(i)(G))<=3$이다. (8)에서 누락된 행과 (9)의 부족분이 $kappa$보다 큰 행을 뺀다. 후자는 $k L^(-4)/kappa$개 이하이다. 남은 행 중 $r_i=2$인 행은 탈락할 수 없다. 나머지 탈락 행은 (10)의 집합에 속한다. 따라서 다음이 성립한다.]
$ n(u+v;G')>=K(u)(1-(1-kappa)v-o(v)). $
#tr[Indeed $K(u)>=k$ and $L^(-4)=o(t)$ uniformly. This contradicts (4) at $G'$ since (3) and $e_0<=kappa t/10$ give][여기서 $K(u)>=k$이고 균일하게 $L^(-4)=o(t)$이다. (3)과 $e_0<=kappa t/10$으로부터 다음을 얻으므로 $G'$에서 (4)와 모순이다.]
$ (1+e_0) K(u+v)/K(u)<=1-(1-kappa/2)v. $
#tr[If $h=0$ this rules out any retained point. In the conditional Gaussian coordinate $Z$, opposite shifts with $j>0$ have vectors $plus.minus a$, $a=j t h/sigma$, $norm(a)<=C$ by (9). Their density ratios sum to $2exp(-norm(a)^2/2)cosh(a^⊤ Z)>=c>0$. Thus the original conditional mass is at most $C/N$ times that of the union of the images.][$h=0$이면 같은 모순으로 남은 점이 없다. 조건부 가우스 좌표 $Z$에서 $j>0$인 두 반대 방향의 이동 벡터는 $plus.minus a$이다. $a=j t h/sigma$이고 (9)에 의해 $norm(a)<=C$이다. 두 밀도 비율의 합은 $2 exp(-norm(a)^2/2)cosh(a^⊤ Z)>=c>0$이다. 따라서 이동 전 조건부 확률은 상들의 합집합 확률의 $C/N$배 이하이다.]

#tr[At $lambda_0$ integrate with union mass at most one. At any higher selected cutoff *every image belongs to* $A_(lambda/2)^+$. The source belongs to $A_(lambda/2)$, the corresponding list is deterministic and all scores change by $O(H^(-1/2))<1$. For the two extra restrictions use (3),(4) at $-8,100H-1$ at the source. Integrate in $Y$ and apply (7) at $lambda/2$. Each such cutoff costs at most][$lambda_0$에서는 합집합의 확률을 1로 제한하여 적분한다. 더 큰 기준값을 골랐을 때는 *모든 상이* $A_(lambda/2)^+$에 들어간다. 원래 점은 $A_(lambda/2)$에 속하고 그 기준의 목록은 고정되어 있으며 모든 점수의 변화량은 $O(H^(-1/2))<1$이다. 두 추가 조건은 원래 점의 $-8,100H-1$에서 (3), (4)를 쓰면 얻는다. $Y$에 대해 적분하고 $lambda/2$에서 (7)을 적용한다. 이때 각 기준값의 비용은 다음과 같다.]
$ C H^(3/2) sqrt(lambda) H^(5/2)/(x sqrt(lambda/2))<= C' H^4/x. $
#tr[Sum over $O(H)$ cutoffs and restore the exceptions to obtain (5).][$O(H)$개 기준값에 대해 합하고 예외를 더하면 (5)를 얻는다.]

#sec(7,"True-null conditioning and separation","참 귀무가설에 대한 조건부 계산과 방향의 분리")
#tr[Use cells $[k,h)$, $k=e^j$, $h=e k<=m$ for integers $j>=0$. Each contributes at most $e q$ by the marginal bound $Q(x_h)$ per signed true row and denominator $k$. Uncovered ranks are at least $m/e$ and also contribute at most $e q$. Discard cells with $k<L^2000$ or $log(m/k)<sqrt(L)$ at cost $O(q sqrt(L))$.][정수 $j>=0$에 대해 $k=e^j$, $h=e k<=m$인 순위 구간 $[k,h)$를 쓴다. 참 귀무가설의 각 부호별 행에서 주변확률은 $Q(x_h)$ 이하이고 분모가 $k$ 이상이므로 구간 하나의 기여는 $e q$ 이하이다. 남은 순위는 $m/e$ 이상이라서 그 기여도 $e q$ 이하이다. $k<L^2000$이거나 $log(m/k)<sqrt(L)$인 구간은 총비용 $O(q sqrt(L))$로 뺀다.]

#tr[At signed true label $i$ put $v=u_i$ and condition on $v^⊤ W=a_j=x_h+z$. Thus $W=a_j v+G$ with $G$ standard on $v^⊥$. Rejection in this cell requires $z>=-mu_i>=0$. By (2),][참 귀무가설의 부호별 행 $i$에서 $v=u_i$로 두고 $v^⊤ W=a_j=x_h+z$를 고정한다. 그러면 $W=a_j v+G$이고 $G$는 $v^⊥$에서 표준 가우스 벡터다. 이 구간에서 기각하려면 $z>=-mu_i>=0$이어야 한다. (2)를 쓰면 다음과 같다.]
#num(12)[$ k^(-1) phi(x_h+z)<= C_A (q X)/(b m) exp(-X z). $]
#tr[The part $z>20H/X$ costs $o(q)$ after summation. Fix a remaining common $z$. Use all signed true labels in $cal(I)={i:mu_i>=-z, i " true"}$. Drop the requirement of rejecting $i$. It suffices to bound the sum of the conditional probabilities of the rank events $R in [k,h)$ over cells and these labels by $C_A b m L^(2/3) H^(4/3)$. Call a pair a visit if this probability is at least $L^(-4)$. All other pairs cost $O(b m L^(-3))$ in this sum.][$z>20H/X$인 부분은 다 합쳐도 $o(q)$이다. 나머지 범위에서 공통의 $z$를 고정한다. 참 귀무가설의 부호별 행 중 $mu_i>=-z$인 행의 집합을 $cal(I)$로 두고 $i$의 기각 조건은 뺀다. 각 구간과 이 집합의 각 행에서 순위 사건 $R in [k,h)$의 조건부 확률을 더한 값이 $C_A b m L^(2/3) H^(4/3)$ 이하임을 보이면 된다. 이 확률이 $L^(-4)$ 이상인 쌍을 방문이라고 한다. 나머지 쌍의 합은 $O(b m L^(-3))$이다.]

#sub("Positive correlations","양의 상관")
#tr[Write $rho_l=u_l^⊤ v$, $epsilon=sqrt(kappa)$. Charge events with at least $L^(-8) R$ passers having $rho_l>epsilon$ at cost $O_(A)(H)$ per label. Indeed use the same $G$ in all cells of a label. A rank event at $j'<j-C'_A H$ is impossible on this path. These rows would gain at least][$rho_l=u_l^⊤ v$, $epsilon=sqrt(kappa)$로 둔다. $rho_l>epsilon$인 행이 $L^(-8) R$개 이상 통과하는 사건의 비용은 행 $i$마다 $O_(A)(H)$이다. 같은 $i$의 모든 구간에 같은 $G$를 쓴다. 그러면 이 경로에서 $j'<j-C'_A H$인 순위 사건은 일어날 수 없다. 해당 행의 점수는 적어도 다음만큼 오르기 때문이다.]
$ epsilon (x_(h')-x_h)>= (epsilon (j-j'))/(2 x_1)> x_(L^(-8)R)-x_R $
#tr[for sufficiently large $C'_A$, by integrating (2). Here $L^(-8)R>h'$. Rounding up this rank can only lower its threshold, contradicting the earlier event. Thus the charged events lie within $O_(A)(H)$ indices of the earliest rank event on that path. Integrate over $G$.][충분히 큰 $C'_A$에서 (2)를 적분하면 위 부등식이 나온다. $L^(-8)R>h'$이고 이 순위를 올림하면 문턱값이 커지지 않으므로 앞선 사건과 모순이다. 따라서 이 사건은 해당 경로에서 순위 사건이 처음 일어난 지수로부터 $O_(A)(H)$ 이내에 있다. $G$에 대해 적분한다.]

#sub("Consecutive blocks","연속한 구간의 묶음")
#tr[Group the retained indices by $w=2^r sqrt(L)$, $r=0,1,...$, with $w<=log(m/k)<2w$. In the original order, including indices without visits, take consecutive blocks of $B=ceil((w/H)^(1/3))$ indices, allowing a shorter last block. In each block with visits take an earliest visit over all labels at index $j_*$, with direction $w_*$ and coordinate $a_*=a_(j_*)$. Charge indices from $j_*$ through $j_*+M-1$ in the block at cost $b m M$, $M=ceil(1000H)$. Except for $o(b m L^(-10))$ visiting labels per later cell, we claim][$w=2^r sqrt(L)$, $r=0,1,...$에 대해 $w<=log(m/k)<2w$인 지수를 모은다. 방문이 없는 지수도 포함해 원래 순서대로 $B=ceil((w/H)^(1/3))$개씩 묶고 마지막에만 더 짧은 묶음을 허용한다. 방문이 있는 묶음에서는 모든 행에 걸쳐 가장 이른 방문 하나를 고른다. 그 지수를 $j_*$, 방향을 $w_*$, 좌표를 $a_*=a_(j_*)$로 쓴다. $M=ceil(1000H)$로 두고 그 묶음에서 $j_*$부터 $j_*+M-1$까지의 비용을 $b m M$으로 제한한다. 이후 각 구간에서 방문한 행 중 $o(b m L^(-10))$개를 제외하면 다음이 성립한다.]
#num(13)[$ F=X^2 norm(v-w_*)^2>=c_A w. $]
#tr[Take $c_A$ small. For a close label with $F<c_A w$, $rho=v^⊤ w_(*)>1/2$ since $w<=L<=A X^2$. Project $a_j v+G$ onto $w_(*)^⊥$. The result $g$ has law $N(a_j d,I-d d^⊤)$ for $d=Pi_(w_(*)^⊥) v$, with $Pi$ denoting orthogonal projection. At its own draw the log density ratio to standard Gaussian is, for a standard scalar normal $Z$,][$c_A$를 작게 잡는다. $F<c_A w$인 가까운 행에서는 $w<=L<=A X^2$이므로 $rho=v^⊤ w_(*)>1/2$이다. $a_j v+G$를 $w_(*)^⊥$에 직교사영한 점 $g$는 $d=Pi_(w_(*)^⊥) v$일 때 $N(a_j d,I-d d^⊤)$를 따른다. $Pi$는 직교사영이다. 이 분포에서 뽑은 점의 표준 가우스 대비 로그 밀도비는 표준정규변수 $Z$로 다음과 같이 쓴다.]
$ -1/2 log(1-norm(d)^2)+ a_j^2 norm(d)^2/2 + a_j norm(d) sqrt(1-norm(d)^2) Z-norm(d)^2 Z^2/2 . $
#tr[This is zero for $d=0$. Otherwise $a_j norm(d)<=C_A sqrt(c_A w)$, so it is at most $w/2$ for small enough $c_A$ and large $L$ on $abs(Z)<=sqrt(30H)$. At fixed $g$ order the entries][$d=0$이면 이 값은 0이다. 그 밖에는 $a_j norm(d)<=C_A sqrt(c_A w)$이므로 $c_A$가 충분히 작고 $L$이 크면 $abs(Z)<=sqrt(30H)$에서 이 값이 $w/2$ 이하이다. $g$를 고정하고 다음 값들을 정렬한다.]
$ (a_j-u_l^⊤ g)/(u_l^⊤ w_*), quad l in cal(I), quad u_l^⊤ w_(*)>0. $
#tr[The close label's entry equals $w_(*)^⊤ W$. Each no larger entry gives a passer at $x_h$ since $mu_l>=-z$. Thus $R<h$ permits fewer than $h$ entries at or below this one including ties, by rounding up $h$. Fewer than $h$ labels have this property at fixed $g$. Each close visiting label has standard reference probability at least $L^(-4) exp(-w/2)/2$ of the property. Integrating bounds their number by $2 h L^4 exp(w/2)=o(b m L^(-10))$. This proves (13).][가까운 행의 값은 $w_(*)^⊤ W$이다. 이 값 이하인 행은 $mu_l>=-z$이므로 $x_h$를 통과한다. $h$를 올림해 보면 $R<h$일 때 동점까지 포함해 이 값 이하인 행은 $h$개 미만이다. 고정된 $g$에서 이 성질을 갖는 행은 $h$개 미만이다. 방문한 가까운 행마다 표준 가우스 분포에서 이 성질을 가질 확률은 $L^(-4) exp(-w/2)/2$ 이상이다. 적분하면 이 행들의 수는 $2 h L^4 exp(w/2)=o(b m L^(-10))$ 이하이므로 (13)이 성립한다.]

#sec(8,"Two transports in a block","한 묶음에서 쓰는 두 가지 이동")
#tr[Fix a label satisfying (13). Put $r=sqrt(F)/X$, $rho=v^⊤ w_*$, $Pi=Pi_(v^⊥)$ and $d=r L^(-10)$. There is a compact set of endpoints $W_*=a_* w_*+U$ satisfying][(13)을 만족하는 행을 고정한다. $r=sqrt(F)/X$, $rho=v^⊤ w_*$, $Pi=Pi_(v^⊥)$, $d=r L^(-10)$으로 둔다. 다음을 만족하는 끝점 $W_*=a_* w_*+U$의 콤팩트 집합이 존재한다.]
#num(14)[$ gamma_(v^⊥)(Pi cal(U)) &>= L^(-40),\
 abs({l:Z_(l)(W_*)>=x_ell+d}) &<ell quad (h_*=e^(j_*+1)<=ell<=m),\
 v^⊤ W_* in [gamma,gamma+d], quad &abs(gamma-a_* rho)<= C r sqrt(H). $]
#tr[Here $cal(U)$ is the set of all $U$ used and $gamma_(v^⊥)$ is standard Gaussian measure on $v^⊥$. Start from the earliest rank event of probability at least $L^(-4)$ on $w_(*)^⊥$, with draw $G_*$. Require $abs(v^⊤ G_*)<=r sqrt(40H)$ at cost $o(L^(-4))$ since $norm(Pi_(w_(*)^⊥)v)<=r$. Maximality yields the count bound with $d=0$ at every stated real rank by rounding up.][여기서 $cal(U)$는 사용한 모든 $U$의 집합이고 $gamma_(v^⊥)$는 $v^⊥$의 표준 가우스 측도다. $w_(*)^⊥$에서 확률이 $L^(-4)$ 이상인 가장 이른 방문의 순위 사건으로 시작하고 그 표본을 $G_*$라 하자. $norm(Pi_(w_(*)^⊥)v)<=r$라서 $abs(v^⊤ G_*)<=r sqrt(40H)$를 요구하는 비용은 $o(L^(-4))$이다. 각 실수 순위를 올림하면 최대성에 의해 $d=0$으로 통과 행 수의 상한이 성립한다.]

#tr[For $abs(rho)>=1/2$ take $U=G_*$. The density ratio of $Pi G_*$ to standard Gaussian on $v^⊥$ before restriction is at most $1/abs(rho)<=2$ since the covariance is $I-(Pi w_*)(Pi w_*)^⊤$. For $abs(rho)<1/2$ we have $r>=1$. Add an independent standard scalar times $w_*$, restricting the scalar to $[0,d]$, at a probability factor at least $c L^(-10)$. Before restriction $U$ is then standard in full space. This changes scores by at most $d$. In either case bin the allowed projections $v^⊤ W_*$ into $O(L^10 sqrt(H))$ intervals of length $d$, then take a compact subset in a bin of largest mass. This proves (14) even for opposite directions.][$abs(rho)>=1/2$이면 $U=G_*$로 둔다. 제한 전 $Pi G_*$의 공분산은 $I-(Pi w_*)(Pi w_*)^⊤$이므로 $v^⊥$에서 표준 가우스 대비 밀도비가 $1/abs(rho)<=2$ 이하이다. $abs(rho)<1/2$이면 $r>=1$이다. 독립인 표준정규변수에 $w_*$를 곱해 더하고 이 변수를 $[0,d]$로 제한한다. 확률은 적어도 $c L^(-10)$배 남는다. 이 경우 제한 전 $U$는 전체 공간의 표준 가우스 벡터이며 점수의 변화는 최대 $d$이다. 두 경우 모두 가능한 사영 $v^⊤ W_*$를 길이가 $d$인 $O(L^10 sqrt(H))$개 구간으로 나눈다. 확률이 가장 큰 구간 안에서 콤팩트 부분집합을 택하면 정반대 방향일 때도 (14)가 성립한다.]

#sub("One step","한 단계의 이동")
#tr[Split remaining indices of the block into $M$ grids with spacing $M$. On each grid use two separate arguments with $zeta=0$ and $zeta=C_5 H/X$, respectively, taking $epsilon C_5/2>40$. At successive indices $j,j'=j+M$, transport compact residual sets using all images][묶음의 남은 지수를 간격이 $M$인 격자 $M$개로 나눈다. 각 격자에서 $zeta=0$과 $zeta=C_5 H/X$를 별도로 쓴다. $epsilon C_5/2>40$으로 둔다. 연속한 격자 지수 $j,j'=j+M$에서 잔차의 콤팩트 집합을 아래의 모든 상으로 옮긴다.]
#num(15)[$ s=(a_j-a_(j')+zeta)/(a_j-gamma), quad
 g'=(1-s)g+s Pi U+s a_* Pi w_*. $]
#tr[Since $1-rho=F/(2 X^2)$, $a_*-a_j<=B/X$ and $F>=c_A w$, we have $a_j-gamma>=c F/X$. Indeed the errors times $X$ are $O(B+sqrt(F H))=o(F)$. Thus $0<s<=C H/F<1$ by (2).][$1-rho=F/(2 X^2)$, $a_*-a_j<=B/X$, $F>=c_A w$에서 $a_j-gamma>=c F/X$를 얻는다. 오차에 $X$를 곱하면 $O(B+sqrt(F H))=o(F)$이다. 따라서 (2)에 의해 $0<s<=C H/F<1$이다.]

#tr[A compact source of residual Gaussian probability $p$ gives an image of probability at least $p-C(s H+s sqrt(F))$. Before the last translation in (15), Gaussian interpolation in Section 10 gives $p^(1-s)L^(-40s)>=p-40s H$. A translation of length $a$ costs at most $a/sqrt(2pi)$ by integrating the difference of normal densities split at the midpoint along the shift. Here $a_* norm(Pi w_*)<=C sqrt(F)$. There are at most $B/M$ steps so total loss on a grid is at most $C B/sqrt(F)=O(1)$.][잔차의 가우스 확률이 $p$인 콤팩트 집합에서 출발하면 상의 확률은 $p-C(s H+s sqrt(F))$ 이상이다. (15)의 마지막 평행이동 전에는 10절의 가우스 보간 부등식으로 $p^(1-s)L^(-40s)>=p-40s H$를 얻는다. 길이 $a$만큼 평행이동할 때 비용은 이동 방향의 중점에서 두 정규밀도의 차를 나누어 적분하면 $a/sqrt(2pi)$ 이하이다. 여기서 $a_* norm(Pi w_*)<=C sqrt(F)$이다. 최대 $B/M$단계이므로 격자 하나의 총손실은 $C B/sqrt(F)=O(1)$ 이하이다.]

#tr[In full space (15) reads][전체 공간에서 (15)는 다음과 같다.]
$ W'=a_(j') v+g'=(1-s)W+s W_*+Delta v, quad zeta-s d<=Delta<=zeta . $
#tr[After at least one step from a preceding rank event, for nonnegative weights,][앞선 순위 사건에서 한 단계 이상 옮기면 음이 아닌 가중치에 대해 다음 식을 얻는다.]
#num(16)[$ W=(1-alpha)W_"src"+sum_l alpha_l W_(*,l)+T v, quad alpha=sum_l alpha_l<=C B/F. $]
#tr[There are at most $B$ endpoints and $alpha$ is bounded by the sum of step parameters. For $zeta=0$, $abs(T)<=alpha d$ by induction. For $zeta=C_5 H/X$ every correction is at least $C_5 H/(2X)$ since $X s d<=C H L^(-10)/sqrt(F)$, and the last correction is retained.][끝점은 최대 $B$개이고 $alpha$는 각 단계의 $s$를 더한 값 이하이다. $zeta=0$이면 귀납법으로 $abs(T)<=alpha d$를 얻는다. $zeta=C_5 H/X$이면 $X s d<=C H L^(-10)/sqrt(F)$이므로 각 보정값이 $C_5 H/(2X)$ 이상이고 마지막 보정은 그대로 남는다.]

#sec(9,"Comparison with the preceding rank","앞선 순위와의 비교")
#tr[At the current cell set $x=x_k$, $u=x(x_R-x) in [-2,0]$ for the rank event, and take $K$ as in Section 1. At each endpoint in (16) fewer than $k L^(-250)$ rows score at least $x+300H/x+d$. Use (14) at $ell=k L^(-250)>=h_*$ by the gap $M$ and $x_ell-x<=250H/x$ by (2). Exclude those rows across all endpoints at total count at most $B k L^(-250)$.][현재 구간에서 $x=x_k$로 놓고 순위 사건에 대해 $u=x(x_R-x) in [-2,0]$으로 둔다. $K$는 1절과 같다. (16)의 각 끝점에서 점수가 $x+300H/x+d$ 이상인 행은 $k L^(-250)$개 미만이다. 간격이 $M$ 이상이므로 $ell=k L^(-250)>=h_*$에서 (14)를 쓰고 (2)에서 $x_ell-x<=250H/x$를 쓰면 된다. 이 행들을 모든 끝점에서 합쳐 최대 $B k L^(-250)$개 뺀다.]

#sub("Positive correction","양의 보정")
#tr[Use positive correction for events with at least $L^(-8)R$ passers having $rho_l<=-epsilon$. At any intersection with a transported image, each unexcluded such passer has source score at least $x+20H/x$. Indeed (16) bounds its scaled source score relative to $x$ from below by][$rho_l<=-epsilon$인 행이 $L^(-8)R$개 이상 통과하는 사건에 양의 보정을 쓴다. 옮겨 온 집합과 겹친다면 제외하지 않은 해당 통과 행의 출발점 점수는 $x+20H/x$ 이상이다. 실제로 (16)에 의해 출발점 점수에서 $x$를 빼고 $x$를 곱하면 다음 값 이상이다.]
$ (u-alpha(300H+x d)+x epsilon T)/(1-alpha)>=20H. $
#tr[Here $x alpha d=O(B L^(-10)/sqrt(F))$ and $x epsilon T>=40H$. The remaining passers outnumber $K(20H)≍ k L^(-20)$ by (3). This real rank exceeds the source upper endpoint since the index gap is at least $M$, contradicting the source rank event.][여기서 $x alpha d=O(B L^(-10)/sqrt(F))$, $x epsilon T>=40H$이다. (3)에 의해 남은 통과 행 수는 $K(20H)≍ k L^(-20)$보다 많다. 지수 차가 $M$ 이상이므로 이 실수 순위는 출발 구간의 위 끝점보다 크다. 이는 출발점의 순위 사건과 모순이다.]

#sub("Zero correction","보정이 없는 이동")
#tr[For the remaining events use only $I={l:abs(rho_l)<=epsilon}$, with][남은 사건에서는 $I={l:abs(rho_l)<=epsilon}$만 쓰고 다음과 같이 둔다.]
$ d_l=mu_l+a_j rho_l, quad b_l=Pi u_l, quad z_(l)(G)=x(d_l+b_l^⊤ G-x). $
#tr[The count lemma applies since $norm(b_l)^2>=1-kappa$, $b m/k=q/Q(x)$ and (2) holds. At the rank event the exclusions of the two strongly correlated groups give $n(u;G)>=(1-2L^(-8)) K(u)$ as $K(u)=R$.][$norm(b_l)^2>=1-kappa$, $b m/k=q/Q(x)$와 (2)에 의해 통과 행 수에 관한 보조정리를 쓸 수 있다. 순위 사건에서 상관이 강한 두 집단을 제외하면 $K(u)=R$이므로 $n(u;G)>=(1-2L^(-8)) K(u)$이다.]

#tr[With $zeta=0$ every transported point satisfies the upper condition of (4) for $I$. For any $-10<=s'<=200H$, each unexcluded row with $z_l>=s'$ has source score at least $x+(s'-e_0/3)/x$. Indeed the scaled threshold loss is at most][$zeta=0$으로 옮긴 모든 점은 $I$에 대해 (4)의 위쪽 부등식을 만족한다. 임의의 $-10<=s'<=200H$에서 $z_l>=s'$인 제외되지 않은 행은 출발점 점수가 $x+(s'-e_0/3)/x$ 이상이다. 문턱값의 손실에 $x$를 곱한 값은 다음 값 이하이기 때문이다.]
$ (alpha(300H+x d-s')+x abs(T))/(1-alpha)<=C_A B H/w<=e_0/3. $
#tr[Fix $C_*$ large enough here. The transport constants do not depend on $C_*$. By (3) and $log(m/k)>=sqrt(L)$, the real rank $K(s'-e_0/3)$ lies between $k L^(-201)$ and $m$, above the source upper endpoint. The source count is strictly below this rank. By (3),][여기서 $C_*$를 충분히 크게 고정한다. 이동에 쓰인 상수는 $C_*$와 무관하다. (3)과 $log(m/k)>=sqrt(L)$에 의해 실수 순위 $K(s'-e_0/3)$은 $k L^(-201)$ 이상 $m$ 이하이고 출발 구간의 위 끝점보다 크다. 출발점의 통과 행 수는 이 순위 미만이다. 또 (3)에 의해 다음이 성립한다.]
$ K(s'-e_0/3)<=(1+e_0/2)K(s'), quad B k L^(-250)=o(e_0 K(s')). $
#tr[This proves the upper condition.][따라서 위쪽 부등식이 성립한다.]

#sub("Summing all cells","전체 구간의 합")
#tr[For each of the two arguments start with the empty set. At each grid index adjoin a compact subset of the relevant rank event, only at visits. For positive correction take the event with many strongly negative passers. For zero correction take the remaining event failing the upper condition. In either case the addition is disjoint from the transported set by the preceding comparison. Transport the entire union at each step. Each incoming point still has a preceding source as in (16).][두 경우 모두 공집합에서 시작한다. 격자의 각 지수에서 방문이 있을 때만 해당 순위 사건의 콤팩트 부분집합을 보탠다. 양의 보정에서는 음의 상관이 강한 행이 많이 통과한 사건을 쓴다. 보정이 없으면 나머지 사건 중 위쪽 부등식이 실패한 부분을 쓴다. 앞선 비교에 의해 새 집합은 옮겨 온 집합과 만나지 않는다. 매 단계에서 합집합 전체를 옮긴다. 옮겨 온 각 점은 여전히 (16)의 출발점을 가진다.]

#tr[The final mass is at most one. Add the losses in Section 8 and use inner regularity to bound the sum of adjoined event probabilities by $O_(A)(1)$ per grid per label. Measurability follows by sorting finite score lists, checking jumps and endpoints with one-sided limits where needed. Including the initial $M$ indices costs $O_(A)(b m H)$ per block. There are $O(1+w/B)$ blocks per group. The sum over dyadic $w$ is $O_(A)(b m L^(2/3) H^(4/3))$.][마지막 확률은 1 이하이다. 8절의 손실을 더하고 측도의 내부 정칙성을 쓰면 보탠 사건들의 확률 합은 각 행의 격자 하나당 $O_(A)(1)$이다. 점수 목록을 정렬하고 불연속점과 끝점에서 필요한 한쪽 극한을 확인하면 가측성이 나온다. 처음 $M$개 지수까지 합쳐 묶음 하나의 비용은 $O_(A)(b m H)$이다. 각 $w$에서 묶음 수는 $O(1+w/B)$이므로 두 배씩 증가하는 $w$에 대해 더하면 $O_(A)(b m L^(2/3) H^(4/3))$이다.]

#tr[By the count lemma the remaining sum per group divided by $b m$ is at most][통과 행 수에 관한 보조정리에 의해 각 $w$에서 남은 확률의 합을 $b m$으로 나누면 다음 값 이하이다.]
$ C w(H^(3/2)sqrt(B/w)+H^5/X)<=C'(w^(2/3)H^(4/3)+w H^5/X). $
#tr[The dyadic sum is $O_(A)(L^(2/3)H^(4/3))$ since $L H^5/X=O_(A)(sqrt(L) H^5)$. Restore the discarded cells and pairs and integrate (12) to prove (1).][$L H^5/X=O_(A)(sqrt(L) H^5)$이므로 전체 합은 $O_(A)(L^(2/3)H^(4/3))$이다. 제외한 구간과 쌍의 비용을 더하고 (12)를 적분하면 (1)이 성립한다.]

#sec(10,"Gaussian tools","가우스 측도의 성질")
#sub("Interpolation","집합의 보간")
#tr[For nonempty compact sets $E,F$ and $0<s<1$, standard Gaussian measure satisfies][비어 있지 않은 콤팩트 집합 $E,F$와 $0<s<1$에서 표준 가우스 측도는 다음을 만족한다.]
$ gamma((1-s)E+s F)>=gamma(E)^(1-s)gamma(F)^s. $
#tr[Suppose positive continuous functions $f,g,h$ bounded by constant multiples of a Gaussian density satisfy $h((1-s)x+s y)>=f(x)^(1-s)g(y)^s$. Their integrals satisfy the same inequality. In one dimension normalize $f,g$ to densities, scaling $h$ accordingly. The increasing quantile map $T$ from $f$ to $g$ has $g(T) T'=f$. Substitute $(1-s)x+s T(x)$ into the integral of $h$. Its Jacobian $1-s+s T'>=(T')^s$ makes the integral at least one. For higher dimension apply this in the last coordinate at each fixed pair of remaining coordinates. Then use induction on the marginals, which are continuous by domination. Multiply the Gaussian density by $exp(-n dist(x,K))$ with $K=E,F,(1-s)E+s F$ in turn. Nearest points, the triangle inequality and convexity of squared norm give the pointwise comparison. Let $n$ tend to infinity by dominated convergence.][가우스 밀도의 상수배 이하인 양의 연속함수 $f,g,h$가 $h((1-s)x+s y)>=f(x)^(1-s)g(y)^s$를 만족하면 적분값도 같은 부등식을 만족한다. 일차원에서는 $f,g$를 확률밀도로 정규화하고 이에 맞춰 $h$의 크기를 바꾼다. $f$를 $g$로 옮기는 증가 분위수 함수 $T$에 대해 $g(T)T'=f$이다. $h$의 적분에서 $(1-s)x+s T(x)$로 치환한다. 야코비안이 $1-s+s T'>=(T')^s$이므로 적분은 1 이상이다. 고차원에서는 나머지 좌표 두 묶음을 각각 고정하고 마지막 좌표에 이를 적용한다. 지배수렴으로 주변함수가 연속이므로 귀납법을 쓴다. 이제 $K=E,F,(1-s)E+s F$에 대해 차례로 가우스 밀도에 $exp(-n dist(x,K))$를 곱한다. 최근접점, 삼각부등식과 제곱 노름의 볼록성으로 점별 부등식을 얻는다. 지배수렴을 써서 $n$을 무한대로 보내면 된다.]

#sub("A covering lemma for affine pairs","아핀함수 쌍의 덮개 보조정리")
#tr[The following is Hoxha #ctag(5), Lemma 9, (2.10). In a nonempty compact family of pairs of affine functions $f_i,g_i$ on Euclidean space write $F=max_i f_i$, $F'=max_i g_i$. Suppose the sum of their slopes has norm at most $delta$ in each pair. Let $P>=1$, $b_0 in RR$ and $zeta>0$ with $zeta>=C_0 delta$ for sufficiently large absolute $C_0$. There is a deterministic list of first slopes with log size at most][다음은 Hoxha #ctag(5)의 보조정리 9, 식 (2.10)이다. 유클리드 공간 위 아핀함수 쌍 $f_i,g_i$들의 비어 있지 않은 콤팩트 모임에 대해 $F=max_i f_i$, $F'=max_i g_i$로 둔다. 쌍마다 두 기울기의 합이 길이 $delta$ 이하라고 하자. $P>=1$, $b_0 in RR$, $zeta>0$이고 충분히 큰 절대상수 $C_0$에 대해 $zeta>=C_0 delta$라 하자. 첫 기울기들의 고정된 목록을 만들 수 있으며 목록 길이에 로그를 취하면 다음 값 이하이다.]
#num(17)[$ C(1+(((ex_gamma F+ex_gamma F'-b_0)_++delta sqrt(P))^2)/zeta^2). $]
#tr[Except on Gaussian measure at most $e^(-P)$, every pair with $f_i+g_i>=b_0$ at that point has its first slope within $zeta$ of the list. Sections 11 to 15 prove this.][가우스 측도 $e^(-P)$ 이하인 예외를 빼면 그 점에서 $f_i+g_i>=b_0$인 모든 쌍의 첫 기울기는 목록에서 거리 $zeta$ 안에 있다. 11절부터 15절까지 이를 증명한다.]

#tr[For the expectation estimate used in Section 3, let $X$ have law at most $e^P gamma$. Apply (18) to the array representing $X$ in Section 12 with a trivial label. By Cauchy-Schwarz, $n sum_r ex norm(m_r)^2<=2P$ gives standard $W_n$ with $limsup_(n→infinity) ex norm(X-W_n)^2<=2P$. Hence $ex_gamma f<=ex f(X)+a sqrt(2P)$ for every $a$-Lipschitz $f$. Take $X$ Gaussian conditioned on the event in Section 3.][3절의 기댓값 추정을 위해 $X$의 분포가 $e^P gamma$ 이하라고 하자. 12절에서 $X$를 나타내는 증분열에 표지를 하나만 두고 (18)을 적용한다. $n sum_r ex norm(m_r)^2<=2P$와 코시 슈바르츠 부등식에 의해 $limsup_(n→infinity) ex norm(X-W_n)^2<=2P$인 표준 가우스 벡터 $W_n$을 얻는다. 따라서 립시츠 상수가 $a$인 모든 $f$에서 $ex_gamma f<=ex f(X)+a sqrt(2P)$이다. 3절의 사건을 조건으로 한 가우스 벡터를 $X$로 쓰면 된다.]

#if not ko [
= 11   Proof of the covering bound (17)

We prove the covering result used in Section 3. The partition argument and the comparison of affine maxima are due to Hoxha #ctag(5), Lemma 9. We give a discrete proof of the couplings using only finitely many Gaussian increments before passage to the limit. Notation in Sections 11 to 15 is local. Here $B=P$ from (17).

Begin with a finite family. Write $gamma$ for standard Gaussian measure on $RR^d$. Let $X$ have law dominated by $e^B gamma$, and suppose that we select, possibly at random, an index satisfying $f_(i)(X)+g_(i)(X)>=b_0$ almost surely. For its gradients $a_i,b_i$ put
$ U=(a_i-b_i)/2, quad H=a_i+b_i, quad V=(U,H), quad
 L=(ex_gamma F+ex_gamma F'-b_0)_+, quad L_*=L+delta sqrt(B). $
We first cover half the law of the selected $a_i$ within $zeta/2$. Use relative entropy $D(P ‖ Q)=ex_P log((d P)/(d Q))$, discrete entropy $h(J)$ and mutual information $I$, the relative entropy from the product of the marginals. Factoring densities gives the chain rule. Applying it in both orders, with nonnegativity from Jensen's inequality, shows that a conditionally independent channel cannot increase information.

== Coupling a finite sequence of increments

Let $J$ be a finite initial label. Assume the expected relative entropy of the conditional law of $(Y_1,...,Y_n)$ given $J$ from the product of $n$ copies of $N(0,I_d/n)$ is at most $K=O(1)$. Suppose $max_r ex norm(Y_r)^4=O(n^(-2))$. Set
$ cal(F)_r=sigma(J,Y_1,...,Y_(r-1)), quad m_r=ex[Y_r | cal(F)_r]. $
If $D_r$ is the relative entropy of the conditional law of $Y_r$ given this past from the reference Gaussian, then
$ sum_r ex D_r<=K, quad n sum_r ex norm(m_r)^2<=2K. $
The first bound is the chain rule. The second follows from $D(P ‖ Q)>=ex_P g-log ex_Q e^g$ by tilting $Q$ with $e^g$ and using $g(y)=n m_r^⊤ y$.

Given the past, couple each $Y_r$ maximally to a reference increment $Z_r$. Match the common part of the densities and sample the remaining parts independently. Implement the conditional draw of $Z_r$ given the past and $Y_r$ using fresh randomness. Earlier auxiliary draws therefore do not change these conditional laws. In particular the $Z_r$ are independent reference increments given $J$.


= 12   Simultaneous coupling for nested labels

The conditional mismatch probability equals total variation and is at most $sqrt(D_r/2)$. To see this, map to the indicator of the event attaining total variation. Binary relative entropy in the first probability $p$ has second derivative $1/(p(1-p))>=4$ and minimum zero at the reference probability. Thus the average of the $n$ unconditional mismatch probabilities tends to zero.

The differences $Y_r-Z_r-m_r$ have conditional mean zero given the past including earlier auxiliary draws. By orthogonality, Cauchy-Schwarz and the fourth moments,
#num(18)[$ ex norm(sum_(r)(Y_r-Z_r-m_r))^2
 <= sum_r ex norm(Y_r-Z_r)^2
 <= (O(1))/n sum_r prob(Y_r≠Z_r)^(1/2)=o(1). $]
This vanishing error may depend on dimension and the fixed laws.

Now take finitely many labels $J_j$, each a function of the next. Represent $X$ as a sum of $n$ increments by sampling independent reference increments conditional on their sum being $X$, independently of the labels given $X$. Equivalently, center the increments by their average and add $X/n$. Given $J_j$ their joint density relative to product increments is the density of $X$ given $J_j$ relative to $gamma$, evaluated at the sum. Thus
$ K_j<=B+I(X,J_j)<=B+h(J_j). $
The fourth moment condition follows from the unconditional density bound. Apply (18) to the same increments for all labels. At fixed $r$ the means $m_(j,r)$ are nested conditional expectations, so for $j<=k$ their expected inner product equals $ex norm(m_(j,r))^2$. The sum $W_(j,n)$ of the coupled reference increments is standard given $J_j$. Cauchy-Schwarz in $r$ gives for arbitrary fixed $c_j>=0$
$ limsup_(n→infinity) ex norm(sum_j c_(j)(X-W_(j,n)))^2
 <=2sum_(j,k) c_j c_(k)(B+h(J_(min(j,k)))). $
Along a common subsequence let $ex[H^⊤(X-W_(j,n))]→d_j$, possible by bounded second moments. Since $norm(H)<=delta$,
#num(19)[$ sum_j c_j d_j <= delta sqrt(2 sum_(j,k)c_j c_(k)(B+h(J_(min(j,k))))). $]


= 13   Partitions at successive scales

Set $T_j=2^j T$ for $T>0$. Start at a sufficiently negative index with the trivial partition of the finite support of $V$. Its single cell already satisfies the stopping rule below. At each successive stage $j$, split a current cell whenever it contains a subset of conditional mass $0<p<=1/2$ whose mean of $V$ differs from the cell mean by more than
$ sqrt(log(1/p)/T_j). $
Repeat until no split is possible. Let $J_j$ be the resulting cell label. Continue at least through zero and until the label determines $V$. This occurs at a finite stage since each nonsingleton admits a split for sufficiently large $T_j$. Use zero increments before splitting begins. Put
$ M_j=ex[U|J_j]-ex[U|J_(j-1)], quad e_j=ex norm(M_j)^2, quad h_j=h(J_j). $
Define $b_j$ as $e_j$ with $H$ in place of $U$. Inside a split the conditional entropy increases by at most $C p log(1/p)$, while the squared mean increment averaged across the two children is at least $p log(1/p)/T_j$. Orthogonality of successive increments gives
#num(20)[$ h_j-h_(j-1)<=C T_(j)(e_j+b_j), quad sum_j b_j<=delta^2. $]

== An information bound in a parent cell

Inside a parent $J_(j-1)$, let $Y$ be a unit projection of centered $V$. For $y>=1/sqrt(T_(j-1))$ the event $Y>=y$ cannot have probability above $1/2$. Its complement of mass $p<1/2$ would have negative mean of magnitude at least $y/(2p)>sqrt(log(1/p)/T_(j-1))$, violating the stopping rule. Hence both tails are at most $exp(-T_(j-1)y^2)$ in this range by that rule.

For an independent copy $Y'$ integrate the tails to get $ex(Y-Y')^(2l)<=l! (C/T_j)^l$. Jensen's inequality, symmetry and $(2l)!>=(l!)^2$ give $log ex e^(t Y)<=C t^2/T_j$. Consequently, for every jointly defined vector $R$ of the same dimension as $V$ with $ex norm(R)^2<infinity$ under the current parent law,
#num(21)[$ abs(ex[(V-ex V)^⊤ R])<=C sqrt((I(V,R) ex norm(R)^2)/T_j). $]
In fact, condition on $R$ and use the entropy test from Section 11 in the direction of the shift in the mean. Optimize in $t$. The squared shift is bounded by $C/T_j$ times the relative entropy from the parent law. Average by Cauchy-Schwarz.


= 14   Comparison of affine maxima

We prove, with $d_j$ from (19) and an absolute $c>0$,
#num(22)[$ c sqrt(T_j) e_j<= L+d_j. $]

Work inside a parent $J_(j-1)$. Fix $n$ and abbreviate $W=W_(j,n)$, $M=M_j$. Here $M$ is centered and independent of $W$, since $W$ is standard given $J_j$. Decompose $W$ into $N$ reference increments conditional on their sum using fresh independent randomness as in Section 12. In this parent the resulting $Y_r^0$ are independent reference increments independent of $M$. For either sign $epsilon=±1$ and $t>0$ let
$ Y_r=Y_r^0+epsilon t M/N, quad P_r=ex[M | Y_1,...,Y_(r-1)]. $
Put $e=ex norm(M)^2$ in the parent. The relative entropy of the array from the reference product and the information on $M$ in the array sum to $t^2 e/2$, by conditioning on $M$ and using the Gaussian shift formula. The fourth moment assumption holds since $M$ is bounded. The conditional increment means are $epsilon t P_r/N$. Thus (18) with trivial initial label in this parent gives a standard Gaussian
$ W^epsilon=W+epsilon t M-epsilon t N^(-1) sum_r P_r+o_(L^2)(1). $

Resample $M'$ from its conditional law given the observations before $r$, independently of all else given those observations. Then $ex[U^⊤ P_r]=ex[U^⊤ M']$, $ex M'=0$, $ex norm(M')^2=e$ and
$ I(V,M')<=I(Y_(1:r-1),M')=I(Y_(1:r-1),M)<= t^2 e/2. $
This allows $W$ and $V$ to be dependent within a child. Use (21) with $(M',0)$ and $(0,M')$ to bound both $abs(ex[U^⊤ P_r])$ and $abs(ex[H^⊤ P_r])$ by $C t e/sqrt(T_j)$.

Evaluate $F$ at $W^+$ and $F'$ at $W^-$ using the original selected index with slopes $U+H/2,-U+H/2$. Use $f_(i)(X)+g_(i)(X)>=b_0$ and $ex[U^⊤ M]=e$. After averaging over parents and taking $N→infinity$,
$ ex_gamma F+ex_gamma F'-b_0>=ex[H^⊤(W-X)]+2t e_j-C t^2 e_j/sqrt(T_j). $
Take $t$ equal to a sufficiently small absolute multiple of $sqrt(T_j)$ and use the subsequence in $n$ to obtain (22).


= 15   Summation and a deterministic list

For $j<=0$, (19) gives $d_j<=C delta sqrt(B+h_0)$. By (20), (22) and geometric summation,
$ h_0<=C(sqrt(T) (L_*+delta sqrt(h_0))+T delta^2)
 <=h_0/2 + C'(sqrt(T) L_*+T delta^2). $
Put $E_*=sum_(j>0) e_j=ex norm(U-ex[U|J_0])^2$. Divide (22) by $sqrt(T_j)$ and sum over $j>0$. In (19) with coefficients $T_j^(-1/2)$, first fix the smaller index. The double sum is bounded by
$ C sum_(j>0) (B+h_j)/T_j<= C'((B+h_0)/T+E_*+delta^2). $
The second inequality uses (20). It follows that
$ E_*<= C (L/sqrt(T)+delta sqrt((B+h_0)/T+E_*+delta^2))
 <= C'(L_(*)/sqrt(T)+delta^2), $
by absorbing the term in $sqrt(E_*)$ and using the estimate of $h_0$. Choose $sqrt(T)=C_(1)(L_*+zeta)/zeta^2$ with $C_1$ sufficiently large and then take $C_0$ large. We obtain
$ E_*<=zeta^2/64, quad h_0<=C(1+L_*^2/zeta^2). $

Keep the means of $U$ in cells of $J_0$ of mass at least $exp(-4(h_0+1))$. Markov's inequality on log reciprocal cell mass and squared error shows that at least half the law of $U$ is covered within $zeta/4$. Since $norm(H)<=delta$, the list covers at least half the law of the first gradient within $zeta/2$. Its length is bounded by an integer $M$ with $log(2M)<=C(1+L_*^2/zeta^2)$ uniformly over selections.

Suppose no list of at most $2M$ first gradients works. Repeatedly draw a Gaussian point conditional on there being a qualifying index whose first gradient is farther than $zeta$ from all previously selected gradients. Select the first index in a fixed order that satisfies both conditions. Each conditioning event has probability above $e^(-B)$. Take a uniformly random one of $2M+1$ draws. Its point law is at most $e^B gamma$. For this marginal law of the entire experiment the preceding half-cover is deterministic. Yet $M$ balls of radius $zeta/2$ cover at most $M$ of the selected gradients in every realization. This is a contradiction.

For a compact family take increasing finite subsets of dense union with threshold $b_0-zeta$. This changes only the absolute constant. Pad lists by repetitions and take a convergent subsequence. Failure for the limit at strict distance greater than $zeta$ implies failure for every sufficiently late subset by density and threshold slack. Fatou's lemma finishes (17). The failure event is measurable as a countable union of closed distance tests by compactness.
] else [
= 11   덮개 부등식 (17)의 증명

3절에서 쓴 덮개 부등식을 증명한다. 분할 논증과 아핀함수 최댓값의 비교에는 Hoxha #ctag(5)가 보조정리 9에서 쓴 방법을 따른다. 여기서는 유한 개의 가우스 증분을 결합한 뒤 극한을 취하는 이산 증명을 제시한다. 11절부터 15절까지의 기호는 이 증명에서만 쓴다. 여기서 $B$는 (17)의 $P$이다.

유한한 모임부터 다룬다. $RR^d$의 표준 가우스 측도를 $gamma$라 하자. $X$의 분포가 $e^B gamma$ 이하라고 하자. 무작위 선택도 허용해 거의 확실하게 $f_(i)(X)+g_(i)(X)>=b_0$인 지수를 하나 고른다고 하자. 이때 두 기울기 $a_i,b_i$에 대해
$ U=(a_i-b_i)/2, quad H=a_i+b_i, quad V=(U,H), quad
 L=(ex_gamma F+ex_gamma F'-b_0)_+, quad L_*=L+delta sqrt(B). $
로 둔다. 먼저 선택한 $a_i$의 분포 중 절반을 거리 $zeta/2$ 이내에서 덮는다. 상대 엔트로피 $D(P ‖ Q)=ex_P log((d P)/(d Q))$, 이산 엔트로피 $h(J)$와 상호정보량 $I$를 쓴다. 상호정보량은 결합분포와 주변분포 곱 사이의 상대 엔트로피다. 밀도를 분해하면 연쇄법칙이 나온다. 두 순서로 연쇄법칙을 적용하고 옌센 부등식에 따른 비음성을 쓰면 조건부 독립인 경로를 거쳐 얻은 정보량은 증가하지 않는다.

== 유한한 증분열의 결합

처음의 표지 $J$는 유한 개의 값을 갖는다. $J$를 고정했을 때 $(Y_1,...,Y_n)$의 조건부 분포와 $N(0,I_d/n)$의 $n$중 곱분포 사이의 상대 엔트로피가 평균적으로 $K=O(1)$ 이하라고 하자. $max_r ex norm(Y_r)^4=O(n^(-2))$도 가정한다. 다음과 같이 둔다.
$ cal(F)_r=sigma(J,Y_1,...,Y_(r-1)), quad m_r=ex[Y_r | cal(F)_r]. $
이 과거를 조건으로 한 $Y_r$의 분포와 기준 정규분포 사이의 상대 엔트로피를 $D_r$라 하면
$ sum_r ex D_r<=K, quad n sum_r ex norm(m_r)^2<=2K. $
이다. 첫째 식은 연쇄법칙이다. 둘째 식은 $Q$에 $e^g$를 곱해 정규화할 때 얻는 $D(P ‖ Q)>=ex_P g-log ex_Q e^g$에 $g(y)=n m_r^⊤ y$를 대입하면 나온다.

과거를 고정하고 $Y_r$를 기준 증분 $Z_r$와 최대한 일치시킨다. 두 밀도가 겹치는 부분에서는 같은 값을 쓰고 나머지에서는 독립으로 뽑는다. 과거와 $Y_r$에 조건을 건 $Z_r$는 매번 새 난수를 써서 뽑는다. 따라서 앞선 보조 난수는 이 조건부 분포들을 바꾸지 않는다. 특히 $J$를 고정하면 $Z_r$들은 서로 독립인 기준 증분이다.


= 12   중첩된 표지에 대한 동시 결합

조건부 불일치 확률은 전변동거리와 같고 $sqrt(D_r/2)$ 이하이다. 실제로 전변동거리를 달성하는 사건의 지시함수를 취한다. 이항 상대 엔트로피는 첫 확률 $p$에 대한 이계도함수가 $1/(p(1-p))>=4$이고 기준 확률에서 최솟값 0을 갖는다. 따라서 $n$개 불일치 확률의 무조건부 평균은 0으로 간다.

앞선 보조 난수까지 과거에 포함해도 $Y_r-Z_r-m_r$의 조건부 평균은 0이다. 직교성, 코시와 슈바르츠의 부등식과 4차 적률을 쓰면
#num(18)[$ ex norm(sum_(r)(Y_r-Z_r-m_r))^2
 <= sum_r ex norm(Y_r-Z_r)^2
 <= (O(1))/n sum_r prob(Y_r≠Z_r)^(1/2)=o(1). $]
이다. 0으로 가는 이 오차는 차원과 고정한 분포에 따라 달라질 수 있다.

이제 유한 개의 표지 $J_j$를 택하되 각 표지는 다음 표지의 함수라고 하자. 독립인 기준 증분의 합이 $X$라는 조건 아래 증분을 뽑아 $X$를 $n$개 증분의 합으로 나타낸다. $X$를 고정하면 이 추출은 표지와 독립이다. 기준 증분마다 그 평균을 뺀 뒤 $X/n$을 더해도 된다. $J_j$를 고정했을 때 곱분포에 대한 결합밀도는 $gamma$에 대한 $X$의 조건부 밀도에 증분 합을 대입한 값이다. 따라서
$ K_j<=B+I(X,J_j)<=B+h(J_j). $
이다. 무조건부 밀도 상계에서 4차 적률 조건도 나온다. 모든 표지에 대해 같은 증분에 (18)을 적용한다. $r$을 고정하면 $m_(j,r)$는 중첩된 조건부기댓값이므로 $j<=k$일 때 두 평균의 내적의 기댓값은 $ex norm(m_(j,r))^2$이다. 결합한 기준 증분의 합 $W_(j,n)$은 $J_j$를 고정할 때 표준 정규벡터다. 고정한 $c_j>=0$에 대해 $r$에 관한 코시와 슈바르츠의 부등식을 쓰면
$ limsup_(n→infinity) ex norm(sum_j c_(j)(X-W_(j,n)))^2
 <=2sum_(j,k) c_j c_(k)(B+h(J_(min(j,k)))). $
이다. 2차 적률이 유계이므로 공통 부분수열에서 $ex[H^⊤(X-W_(j,n))]→d_j$가 되게 할 수 있다. $norm(H)<=delta$이므로
#num(19)[$ sum_j c_j d_j <= delta sqrt(2 sum_(j,k)c_j c_(k)(B+h(J_(min(j,k))))). $]
를 얻는다.


= 13   척도별 분할

$T>0$에 대해 $T_j=2^j T$로 둔다. 충분히 작은 음의 지수에서 $V$가 취하는 유한한 값을 한 집합으로 묶어 시작한다. 이 집합은 아래 정지 조건을 이미 만족한다. 이후 단계 $j$마다 각 집합에서 조건부 확률이 $0<p<=1/2$인 부분집합을 찾는다. 부분집합에서 구한 $V$의 평균과 전체 집합에서 구한 평균 사이의 거리가
$ sqrt(log(1/p)/T_j). $
보다 크면 부분집합과 나머지로 나눈다. 더 이상 나눌 수 없을 때까지 반복한다. 이때의 집합 표지를 $J_j$라 한다. 적어도 지수 0을 거치고 표지만으로 $V$를 결정할 수 있을 때까지 계속한다. 두 값 이상을 담은 집합은 $T_j$가 충분히 커지면 나눌 수 있어 유한 단계에서 끝난다. 분할을 시작하기 전의 증분은 0으로 둔다. 다음 기호를 쓴다.
$ M_j=ex[U|J_j]-ex[U|J_(j-1)], quad e_j=ex norm(M_j)^2, quad h_j=h(J_j). $
$e_j$에서 $U$를 $H$로 바꾼 값을 $b_j$라 하자. 한 번 나눌 때 조건부 엔트로피 증가는 $C p log(1/p)$ 이하이다. 두 부분에서 평균의 변화량을 제곱해 가중평균하면 $p log(1/p)/T_j$ 이상이다. 연속한 증분들이 직교하므로
#num(20)[$ h_j-h_(j-1)<=C T_(j)(e_j+b_j), quad sum_j b_j<=delta^2. $]
를 얻는다.

== 분할 전 집합의 정보량 부등식

$J_(j-1)$을 고정하고 $V$에서 조건부 평균을 뺀 뒤 단위 방향으로 사영한 값을 $Y$라 하자. $y>=1/sqrt(T_(j-1))$이면 $Y>=y$의 확률은 $1/2$보다 클 수 없다. 만약 더 크면 확률 $p<1/2$인 여사건에서 평균이 음수이고 그 절댓값이 $y/(2p)>sqrt(log(1/p)/T_(j-1))$ 이상이라 정지 조건에 어긋난다. 따라서 정지 조건에 의해 이 범위의 양쪽 꼬리확률은 각각 $exp(-T_(j-1)y^2)$ 이하이다.

독립 복사본 $Y'$를 택하고 꼬리확률을 적분하면 $ex(Y-Y')^(2l)<=l! (C/T_j)^l$이다. 옌센 부등식, 대칭성과 $(2l)!>=(l!)^2$를 쓰면 $log ex e^(t Y)<=C t^2/T_j$이다. 따라서 같은 확률공간에 정의되고 $V$와 차원이 같으며 현재 분할 전 집합에서 $ex norm(R)^2<infinity$인 임의의 확률벡터 $R$에 대해
#num(21)[$ abs(ex[(V-ex V)^⊤ R])<=C sqrt((I(V,R) ex norm(R)^2)/T_j). $]
이다. 실제로 $R$을 고정하고 평균이 움직인 방향으로 11절의 엔트로피 부등식을 적용해 $t$에 대해 최적화한다. 이동 거리의 제곱은 원래 조건부 분포에 대한 상대 엔트로피의 $C/T_j$배 이하이다. 코시와 슈바르츠의 부등식으로 평균을 취하면 된다.


= 14   아핀함수 최댓값의 비교

(19)의 $d_j$와 어떤 절대상수 $c>0$에 대해 다음을 증명한다.
#num(22)[$ c sqrt(T_j) e_j<= L+d_j. $]

$J_(j-1)$을 고정한다. $n$을 정하고 $W=W_(j,n)$, $M=M_j$라 쓴다. $J_j$를 고정할 때 $W$가 표준 정규벡터이므로 분할 전 집합에서 $M$은 평균이 0이고 $W$와 독립이다. 12절처럼 새 난수를 써서 $W$를 합에 조건을 건 기준 증분 $N$개로 나눈다. 여기서 얻은 $Y_r^0$들은 분할 전 집합에서 서로 독립인 기준 증분이며 $M$과도 독립이다. 두 부호 $epsilon=±1$과 $t>0$에 대해
$ Y_r=Y_r^0+epsilon t M/N, quad P_r=ex[M | Y_1,...,Y_(r-1)]. $
로 둔다. 이 집합에서 $e=ex norm(M)^2$라 하자. 기준 곱분포에 대한 증분열의 상대 엔트로피에 증분열과 $M$의 상호정보량을 더하면 $t^2 e/2$이다. $M$에 조건을 걸고 정규분포의 평균 이동 공식을 쓰면 된다. $M$이 유계이므로 4차 적률 조건을 만족한다. 각 증분의 조건부 평균은 $epsilon t P_r/N$이다. 따라서 초기 표지를 하나로 두고 (18)을 적용하면 $N→infinity$일 때 다음 표준 정규벡터를 얻는다.
$ W^epsilon=W+epsilon t M-epsilon t N^(-1) sum_r P_r+o_(L^2)(1). $

$r$번째 관측 전까지의 기록을 고정한다. 그 기록을 조건으로 한 $M$의 분포에서 다른 모든 변수와 조건부 독립으로 $M'$를 다시 뽑는다. 그러면 $ex[U^⊤ P_r]=ex[U^⊤ M']$, $ex M'=0$, $ex norm(M')^2=e$이고
$ I(V,M')<=I(Y_(1:r-1),M')=I(Y_(1:r-1),M)<= t^2 e/2. $
이다. 나뉜 집합 안에서 $W$와 $V$가 종속이어도 된다. (21)에 $(M',0)$과 $(0,M')$를 대입하면 $abs(ex[U^⊤ P_r])$와 $abs(ex[H^⊤ P_r])$가 모두 $C t e/sqrt(T_j)$ 이하이다.

처음 선택한 기울기 쌍 $U+H/2,-U+H/2$를 써서 $W^+$에서 $F$를, $W^-$에서 $F'$를 아래에서 제한한다. $f_(i)(X)+g_(i)(X)>=b_0$과 $ex[U^⊤ M]=e$를 쓴다. 분할 전 집합에 대해 평균을 취한 뒤 $N→infinity$로 보내면
$ ex_gamma F+ex_gamma F'-b_0>=ex[H^⊤(W-X)]+2t e_j-C t^2 e_j/sqrt(T_j). $
이다. $t$를 $sqrt(T_j)$에 충분히 작은 양의 절대상수를 곱한 값으로 정하고 $n$의 부분수열을 쓰면 (22)를 얻는다.


= 15   척도별 합과 고정된 목록

$j<=0$이면 (19)에서 $d_j<=C delta sqrt(B+h_0)$이다. (20)과 (22)를 쓰고 등비급수를 더하면
$ h_0<=C(sqrt(T) (L_*+delta sqrt(h_0))+T delta^2)
 <=h_0/2 + C'(sqrt(T) L_*+T delta^2). $
이다. $E_*=sum_(j>0) e_j=ex norm(U-ex[U|J_0])^2$라 두자. (22)를 $sqrt(T_j)$로 나누고 $j>0$에 대해 합한다. (19)에서 계수를 $T_j^(-1/2)$로 잡고 두 지수 중 작은 쪽을 먼저 고정하면 이중합은 다음 값 이하이다.
$ C sum_(j>0) (B+h_j)/T_j<= C'((B+h_0)/T+E_*+delta^2). $
둘째 부등식에 (20)을 썼다. 따라서
$ E_*<= C (L/sqrt(T)+delta sqrt((B+h_0)/T+E_*+delta^2))
 <= C'(L_(*)/sqrt(T)+delta^2), $
이다. $sqrt(E_*)$ 항을 왼쪽으로 흡수하고 $h_0$의 상계를 대입했다. $sqrt(T)=C_(1)(L_*+zeta)/zeta^2$에서 $C_1$을 충분히 크게 정한 뒤 $C_0$을 크게 정하면
$ E_*<=zeta^2/64, quad h_0<=C(1+L_*^2/zeta^2). $
를 얻는다.

$J_0$의 집합 중 확률이 $exp(-4(h_0+1))$ 이상인 곳의 $U$ 평균만 남긴다. 집합 확률의 역수에 로그를 취한 값과 제곱 오차에 마르코프 부등식을 쓰면 $U$의 분포 중 절반 이상을 거리 $zeta/4$ 안에서 덮는다. $norm(H)<=delta$이므로 첫 기울기의 분포도 절반 이상을 거리 $zeta/2$ 안에서 덮는다. 모든 선택에 대해 목록 길이는 $log(2M)<=C(1+L_*^2/zeta^2)$인 정수 $M$ 이하이다.

첫 기울기 $2M$개 이하로는 원하는 결론을 얻을 수 없다고 가정하자. 앞서 고른 모든 기울기에서 거리가 $zeta$보다 먼 첫 기울기를 가진 적격 지수가 있다는 조건으로 가우스 표본을 반복해서 뽑는다. 두 조건을 모두 만족하는 지수 중 정해 둔 순서에서 가장 앞선 지수를 고른다. 각 조건의 확률은 $e^(-B)$보다 크다. $2M+1$회 중 한 번을 균등하게 택하면 그 점의 분포는 $e^B gamma$ 이하이다. 이 실험 전체의 주변분포에 대해 앞에서 구한 절반 덮개는 고정되어 있다. 그런데 매번 반지름이 $zeta/2$인 공 $M$개가 덮는 기울기는 최대 $M$개라서 모순이다.

콤팩트한 모임에서는 합집합이 조밀한 유한 부분집합의 증가열을 택하고 문턱값을 $b_0-zeta$로 둔다. 절대상수만 달라진다. 중복을 허용해 목록 길이를 맞추고 수렴하는 부분수열을 택한다. 극한 목록에서 거리가 $zeta$보다 커서 덮지 못하면 조밀성과 문턱값의 여유로 인해 충분히 뒤의 모든 부분집합에서도 실패한다. 파투 보조정리를 쓰면 (17)이 성립한다. 콤팩트성에 의해 실패 사건은 닫힌 거리 조건들의 가산 합집합이라 가측이다.
]


#sub("The exponent balance","지수를 정한 두 비용")
#tr[Two estimates govern a group at scale $w$. The cost of starting grids is $O(w H/B)$. The bottom cutoff in Section 6 costs $O(w H^(3/2) sqrt(B/w))$. Ignoring the ceiling, these coincide exactly at $B=(w/H)^(1/3)$, giving $w^(2/3)H^(4/3)$. The remaining cutoffs together cost $O(w H^5/X)$ by the previous-cutoff comparison. These calculations concern this proof and do not imply that the exponent is optimal.][크기가 $w$인 구간 집단에서 두 비용이 지수를 정한다. 격자를 시작하는 비용은 $O(w H/B)$이고 6절에서 가장 작은 기준값을 처리하는 비용은 $O(w H^(3/2) sqrt(B/w))$이다. 올림을 무시하면 두 식의 차수가 $B=(w/H)^(1/3)$에서 같아지고 $w^(2/3) H^(4/3)$을 얻는다. 나머지 기준값의 총비용은 직전 기준값과 비교하여 $O(w H^5/X)$로 제한했다. 이 계산으로 지수의 최적성까지 알 수는 없다.]

#sub("Research record","연구 기록")
#tr[HyeongJun Yeo set the goal. OpenAI GPT-6 in Codex developed the proof. Two independent GPT-6.2 Sol readers saw only the English statement and proof. They checked the strip comparison, successive cutoffs, the two transports and the covering argument. They suggested specifying full consecutive blocks before a shorter last block and treating an empty list explicitly. Both points are clarified here. They did not review priority, translation, typesetting or code. A further Codex reader (GPT-6.3 Astra) audited both language editions. Claude made the changes it asked for, which add the second moment condition before (21) and clarify the title, the abstract and one selection rule. Human expert review has not yet taken place.][여형준이 목표를 정하고 Codex의 OpenAI GPT-6가 증명을 구성했다. GPT-6.2 Sol 검토자 두 명은 각각 영문 명제와 증명만 읽고 좁은 구간의 비교, 연속한 두 기준값, 두 종류의 집합 이동과 덮개 논증을 확인했다. 지수를 연속해서 묶고 마지막만 짧게 둘 것과 빈 목록을 처리하는 방법을 더 분명히 쓰라고 제안해 반영했다. 연구의 선후 관계, 번역, 조판과 코드는 검토 범위 밖이다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판을 함께 검토했다. 그 지적에 따라 Claude가 (21) 앞에 2차 적률 조건을 넣고 제목, 요약과 지수를 고르는 규칙을 분명히 했다. 사람 전문가의 검토는 아직 받지 않았다.]

#include "references.typ"
