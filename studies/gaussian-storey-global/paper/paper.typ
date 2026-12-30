#let ko = sys.inputs.at("lang", default: "en") == "ko"
#let tr(en, kr) = if ko {kr} else {en}
#let title = tr("Sharp global-null asymptotics for the capped Gaussian Storey procedure", "모든 귀무가설이 참인 가우스 검정에서 기각 기준에 상한을 둔 Storey 방식의 거짓발견률 점근식")
#let short = tr("Storey testing under the global null", "모든 귀무가설이 참일 때의 Storey 방식")
#let author = "HyeongJun Yeo"
#set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 29))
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
    #tr[29 December 2026][2026년 12월 29일] #h(1fr) #counter(page).display()
  ])
#set text(font: body, size: tr(10.9pt, 10.3pt), lang: tr("en","ko"), fill: ink, hyphenate: not ko)
#set par(justify: true, leading: tr(.62em,.82em), spacing: tr(.87em,.96em), linebreaks: "optimized")
#show math.equation: set text(font: "New Computer Modern Math", size: tr(1em,1.04em))
#show math.equation.where(block: true): set block(above: .86em, below: .86em, breakable: false)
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
#let hdr = tr[Sharp global-null asymptotics for the \ capped Gaussian Storey procedure][모든 귀무가설이 참인 가우스 검정에서 \ 기각 기준에 상한을 둔 Storey 방식의 거짓발견률 점근식]
#block[
  #set par(justify: false, leading: .42em)
  #text(size: 9.6pt, weight: tr(700,600), fill: mark)[#tr[Multiple testing][다중 검정]]
  #v(.3em)
  #text(font: headingface, size: tr(23pt,18pt), weight: 700)[#hdr]
  #v(.55em)
  #text(weight: tr(700,600))[#author]#h(.8em)#text(fill: shade, size: 9.6pt)[College of Pharmacy, Yonsei University]
]

#panel[
 #tr[When all hypotheses are true, arbitrary Gaussian correlations can keep the rejection probability of the Storey rule near $lambda$, the fixed cap on its rejection threshold, even at vanishing nominal level $q$. We determine the coefficient of $q^2$ in the excess of the supremum above $lambda$. At $lambda=1/2$ the sharp expansions are][모든 귀무가설이 참이고 명목수준 $q$가 0에 가까워져도 가우스 검정의 상관관계에 따라 Storey 방식의 기각 확률이 $lambda$ 근처에 머무를 수 있다. $lambda$는 기각 기준에 둔 고정된 상한이다. 기각 확률의 상한값이 $lambda$를 넘는 폭에서 $q^2$의 계수를 구한다. $lambda=1/2$일 때 이 상한값은 오른쪽 단측 검정과 양측 검정에서 각각 다음과 같다.]
 $ 1/2+q^2+o(q^2), quad 1/2+q^2/2+o(q^2). $
 #if not ko [The first is for right tails, the second for two tails. The number of tests may vary with $q$. For a fixed number the probability tends to zero.] else [검정 수는 $q$에 따라 달라질 수 있다. 검정 수를 고정하면 기각 확률은 0으로 간다.]
]

#sec(1,"Result","모형과 결과")
#tr[Write $phi,Phi$ for the standard normal density and distribution function, $Q=1-Phi$. Fix $0<lambda<1$, put $k=1-lambda$, and take any finite family of jointly Gaussian statistics with unit variances and arbitrary correlations. All hypotheses are true. Use one convention per family.][표준정규분포의 밀도를 $phi$, 누적분포함수를 $Phi$로 쓰고 $Q=1-Phi$로 둔다. $0<lambda<1$을 고정하고 $k=1-lambda$로 둔다. 검정통계량은 분산이 1인 결합정규분포를 따른다. 상관관계는 자유롭게 정하고 검정 수는 유한하다. 귀무가설은 모두 참이다. 한 집단 안에서는 아래 두 방식 중 하나만 쓴다.]

#align(center)[
 #table(columns: (auto,auto,auto), inset: (x: 16pt, y: 3.5pt), align: (left,center,center), stroke: none,
  table.hline(stroke: .6pt + mark),
  tr[Right tails][오른쪽 단측], [$E Z_i<=0$], [$p_i=Q(Z_i)$],
  tr[Two tails][양측], [$E Z_i=0$], [$p_i=2Q(abs(Z_i))$],
  table.hline(stroke: .6pt + mark))
]

#tr[For $q>0$ take the largest $j$ with $p_((j))<=t_j$ in the ordered sample, using the capped plus-one rule][명목수준 $q>0$에서 p값을 오름차순으로 정렬한다. $lambda$보다 큰 p값의 개수에 1을 더해 분모로 쓴다. 다음 기각 기준에 대해 $p_((j))<=t_j$인 가장 큰 $j$를 택한다.]
#num(1)[$ t_j=min(lambda, (q k j)/(1+#sym.hash{i:p_i>lambda})). $]
#tr[Reject all p-values at most that cutoff. If no rank succeeds, make no rejections. Maximality gives exactly $j$ rejections even with ties. The false discovery rate here is the probability of any rejection. Write $S_lambda^0 (q)$ for the supremum over all sizes, means and correlations under the stated conditions.][그 값 이하인 p값을 모두 기각한다. 조건에 맞는 순위가 없으면 하나도 기각하지 않는다. 최대 순위를 골랐으므로 동점이 있어도 정확히 $j$개를 기각한다. 여기서 거짓발견률은 하나라도 기각할 확률이다. 앞의 조건 안에서 검정 수, 평균, 상관관계를 바꿔 얻는 거짓발견률의 상한을 $S_lambda^0 (q)$로 쓴다.]

#lead[Theorem][정리]
#tr[As $q arrow.b 0$ we have][$q arrow.b 0$일 때 다음이 성립한다.]
#num(2)[$ S_lambda^0 (q)=lambda+C_lambda q^2+o(q^2),quad C_lambda=cases(
 k^2/lambda & quad #tr[two tails][양측],
 k/lambda & quad #tr[right tails,][단측,] thin lambda<=1/2,
 k^2/v_lambda & quad #tr[right tails,][단측,] thin lambda>1/2). $]

#tr[The last coefficient uses the following fixed optimization problem. Set $z=Q^(-1)(lambda)$,][마지막 계수는 $q$와 무관한 다음 최적화 문제로 정한다. $z=Q^(-1)(lambda)$로 둔다.]
$ d_r (x)=Phi((z+r x)/sqrt(1-r^2)) quad (0<=r<1), quad d_1 (x)=ind_(x>=-z), $
#num(3)[$ v_lambda=inf_pi sup_(x>=z) Q(x) integral_([0,1]) d_r (x) pi(dif r). $]
#tr[Here $pi$ ranges over probability measures on $[0,1]$. The infimum is attained. The same infimum results from finite distributions inside $(0,1)$. Formula (2) still holds when all correlation matrices must be positive definite.][여기서 $pi$는 $[0,1]$의 확률분포를 모두 움직인다. 최솟값을 주는 분포가 있다. $(0,1)$ 안의 유한 개 점에만 질량을 둔 분포로 제한해도 하한은 같다. 상관행렬을 양의 정부호로 제한해도 (2)가 성립한다.]

#sub("Properties of the optimization problem","최적화 문제의 성질")
#tr[Use (3) for all right-tail levels. At any $x>max(z,-z)$ the minimum of $d_r (x)$ over $r$ is positive, so $v_lambda>0$. Taking $r=0$ gives $v_lambda<=lambda k$. For $z>=0$, $d_r (x)>=k$ at $x>z$, giving equality. For $z<0$ the inequality is strict. Indeed $Q(x)d_0 (x)$ has its unique maximum at $z$. At small fixed $r>0$, $d_r (x)<k$ throughout $[z,z/2]$. On any compact interval to the right starting at $z/2$ use uniform convergence as $r arrow.b 0$, then bound the remaining tail by $Q(x)$.][단측 검정의 모든 기준값에서 (3)을 쓴다. $x>max(z,-z)$를 고정하면 $r$에 대한 $d_r (x)$의 최솟값이 양수이므로 $v_lambda>0$이다. $r=0$을 택하면 $v_lambda<=lambda k$이다. $z>=0$이면 $x>z$에서 $d_r (x)>=k$이므로 등호가 성립한다. $z<0$이면 부등호가 엄격하다. $Q(x)d_0 (x)$는 $z$에서만 최대이고 작은 $r>0$에서 $[z,z/2]$ 전체에 걸쳐 $d_r (x)<k$이다. $z/2$부터 오른쪽으로 유한한 닫힌 구간에서는 $r arrow.b 0$일 때의 균등 수렴을 쓰고 남은 꼬리는 $Q(x)$로 제한한다.]

#tr[For any sequence of laws on $[0,1]$, realize them by random variables $R_j$ converging almost surely along a subsequence. Use the nondecreasing quantile functions of a single uniform variable, which have the specified laws by the definition of a distribution function. Select a subsequence converging at rational arguments by diagonal extraction. Squeeze between rationals at the continuity points of the monotone limit. Its jumps are countable because disjoint jump intervals contain distinct rationals. For fixed $x>z, x!=-z$ the integrand is continuous in $r$, so bounded convergence applies. Including the omitted points does not change the supremum by right continuity. Applying this argument to a minimizing sequence proves attainment.][$[0,1]$ 위의 확률분포열을 확률변수 $R_j$로 나타내어 부분열이 거의 확실하게 수렴하도록 할 수 있다. 하나의 균등확률변수에 각 분포의 단조 분위수 함수를 적용한다. 누적분포함수의 정의에 따라 주어진 분포를 얻는다. 대각선 추출로 유리수인 입력에서 수렴하는 부분열을 고른다. 단조 극한함수의 연속점에서는 양쪽 유리수로 값을 좁힌다. 불연속점마다 서로 다른 유리수를 뛰어넘을 수 있으므로 불연속점은 많아야 가산 개다. $x>z, x!=-z$를 고정하면 적분함수가 $r$에 대해 연속이므로 유계 수렴을 쓸 수 있다. 빠진 점을 넣어도 우연속성에 따라 상한은 같다. 최솟값에 다가가는 분포열에 적용하면 최적 분포가 존재한다.]

#tr[Conversely round an optimizer to finite grids inside $(0,1)$ with maximum error tending to zero. All suprema can be taken on a common compact interval since $Q(x) arrow.r 0$ and $v_lambda>0$. Take a convergent subsequence of maximizing points along the limit superior. The integrand is jointly upper semicontinuous even at $r=1,x=-z$. Hence the limit superior of the integrals is at most the value at the limit. This proves the finite-distribution assertion.][반대로 최적 분포를 $(0,1)$ 안의 유한 격자로 옮기되 최대 오차가 0으로 가게 한다. $Q(x) arrow.r 0$이고 $v_lambda>0$이므로 모든 상한을 같은 유계 닫힌 구간에서 취할 수 있다. 상극한에 해당하는 최대점들의 수렴 부분열을 택한다. 적분함수는 $r=1,x=-z$에서도 두 변수에 대해 상반연속이다. 따라서 적분의 상극한은 극한점에서의 값 이하다. 유한 분포에 관한 주장도 성립한다.]

#sub("Context","선행 연구")
#tr[The procedure uses the step-up framework \[1\] and Storey estimation \[2\]. Blanchard and Roquain \[3\] give the baseline $lambda$ with identical p-values. In our rule identical uniform p-values give exactly $min(lambda,q k m)$, which equals $lambda$ once $m>=lambda/(q k)$. Our proof of a localized Simes bound draws on the Gaussian sections of Wei \[4\] and the enlargement and pair method of Meng \[5\]. We add translations along a projected direction. We prove every estimate used below.][단계별 기각 절차 \[1\]와 Storey의 추정법 \[2\]을 쓴다. Blanchard와 Roquain \[3\]은 모든 p값이 같을 때 기준값 $lambda$에 이르는 예를 보였다. 우리 규칙에서는 균등분포를 따르는 p값이 모두 같으면 기각 확률이 정확히 $min(lambda,q k m)$이고, $m>=lambda/(q k)$이면 $lambda$와 같다. 여기서는 Wei \[4\]의 가우스 단면과 Meng \[5\]의 사건 확대 및 쌍별 추정법에 투영한 방향의 평행이동을 더한다. 추가 관측값에 범위를 정한 Simes 부등식을 비롯해 필요한 부등식은 모두 증명한다.]

#sec(2,"Rare Simes crossings and one extra projection","Simes 기각 사건과 추가 관측값")
#tr[For finitely many unit vectors $e_i$ and positive weights $w_i$ of sum one, take a standard Gaussian vector $G$ in the ambient finite-dimensional space. Write $Y_i=e_i^top G$, $W_S=sum_(i in S) w_i$ for each nonempty index set $S$. At level $b>0$ let $E_b$ be the event that some $S$ satisfies $Q(Y_i)<=b W_S$ for every $i in S$. If $b<1$ this means that some $S$ satisfies][유한 차원에서 단위벡터 $e_i$와 합이 1인 양의 가중치 $w_i$를 유한 개 택한다. 같은 공간에 표준 가우스 벡터 $G$를 두고 $Y_i=e_i^top G$로 쓴다. 공집합이 아닌 지표 집합 $S$마다 $W_S=sum_(i in S) w_i$로 둔다. 수준 $b>0$에서 어떤 $S$의 모든 $i in S$가 $Q(Y_i)<=b W_S$를 만족하는 사건을 $E_b$로 쓴다. $b<1$이면 다음을 만족하는 $S$가 있다는 뜻이다.]
$ Y_i>=t=Q^(-1)(b W_S) quad (i in S). $
#tr[For another unit vector $a$ put $X=a^top G$, $rho_i=e_i^top a$ and $t_(ast)=Q^(-1)(b)$ when $b<1$.][단위벡터 $a$를 하나 더 택해 $X=a^top G$, $rho_i=e_i^top a$로 두고 $b<1$에서 $t_(ast)=Q^(-1)(b)$로 쓴다.]

#lead[Lemma 1][보조정리 1]
#tr[As $b arrow.b 0$, uniformly in the family size, vectors and weights,][$b arrow.b 0$일 때 검정 수, 벡터와 가중치에 대해 균등하게 다음이 성립한다.]
#num(4)[$ Prb(E_b)<=b+o(b). $]
#tr[For a fixed bounded closed interval $I$ put $p^(ast)(I)=sup_c Prb(N(0,1)+c in I)$. If $eta>0$ and $eta t_(ast) arrow.r infinity$, then for each fixed real $h$,][유계 닫힌 구간 $I$를 고정하고 $p^(ast)(I)=sup_c Prb(N(0,1)+c in I)$로 둔다. $eta>0$이고 $eta t_(ast) arrow.r infinity$이면 임의로 고정한 실수 $h$에 대해 다음이 성립한다.]
#num(5)[$ Prb(E_b, X in I)&<=b p^(ast)(I) sum_(abs(rho_i)<=eta) w_i+o(b), \
 Prb(E_b, X<=h)&<=b sum_(rho_i<=eta) w_i+o(b). $]
#tr[Uniformity means validity along every sequence satisfying the hypotheses. By symmetry and differentiation, $p^(ast)(I)$ is the standard normal mass of the centered interval of the same length. A single independent direction and a centered interval attain the first coefficient.][여기서 균등하다는 말은 가정을 만족하는 모든 수열에서 성립한다는 뜻이다. 대칭성과 미분을 쓰면 $p^(ast)(I)$는 길이가 같고 중심이 0인 구간의 표준정규 확률이다. 독립인 검정 하나와 중심이 0인 구간에서 첫 부등식의 계수에 이른다.]

#sub("Classification of candidate sets","후보 집합의 분류")
#tr[Write $c_(i j)=e_i^top e_j$. Fix $M>=1$ and $0<tau<1/12$ independently of $b$. On each $S$ set $beta_i=w_i/W_S$ and $D_(i j)=(1-t^2 c_(i j)/M)_+$. Maximize the total mass of a symmetric nonnegative array $A$ on ordered pairs subject to][$c_(i j)=e_i^top e_j$로 쓴다. $b$와 무관하게 $M>=1$, $0<tau<1/12$을 고정한다. 각 $S$에서 $beta_i=w_i/W_S$, $D_(i j)=(1-t^2 c_(i j)/M)_+$로 둔다. 순서쌍 위에서 음이 아닌 대칭행렬 $A$의 성분 합을 다음 조건 아래 최대화한다.]
$ sum_j A_(i j)<=beta_i, quad A_(i j)<=D_(i j) beta_i beta_j. $
#tr[The feasible set is compact. Call a candidate exceptional if the maximum is at least $tau^2$. Section 3 proves][가능한 행렬의 집합은 콤팩트하다. 최댓값이 $tau^2$ 이상이면 예외 후보라 부른다. 3절에서 다음을 증명한다.]
#num(6)[$ Prb(#tr[some exceptional candidate succeeds][예외 후보 중 하나 이상이 기각 조건을 만족함])=o(b). $]

#tr[For every other candidate discard rows attaining equality in the first constraint. They have total mass under $beta$ below $tau^2$. Among the remaining rows each entry equals its upper bound since otherwise we could increase it and its transpose. Thus the restricted row sums $sum_j D_(i j) beta_j$, summed with weights $beta_i$, give less than $tau^2$. Discard rows with restricted sum above $tau$. The set $T$ left has mass at least $1-2tau$ and][나머지 후보마다 첫 제약에서 등호가 성립하는 행을 버린다. 이 행들의 $beta$ 가중치 합은 $tau^2$보다 작다. 남은 행 사이의 성분은 모두 상한과 같다. 그렇지 않으면 그 성분과 전치한 성분을 늘릴 수 있다. 따라서 남은 열로 제한한 행의 합 $sum_j D_(i j) beta_j$에 $beta_i$를 곱해 더하면 $tau^2$보다 작다. 제한한 합이 $tau$를 넘는 행도 버린다. 남은 집합 $T$의 가중치 합은 $1-2tau$ 이상이고 다음이 성립한다.]
$ sum_(j in T) D_(i j) beta_j<=tau quad (i in T). $

#sub("Enlargement and rays","사건의 확대와 반직선")
#tr[Enlarge $H_S={g:e_i^top g>=t, i in S}$ by adding all nonnegative linear combinations of finitely many generators $d$. Attach each to some $i in T$, including $e_i$ itself for each such row, and require][$H_S={g:e_i^top g>=t, i in S}$에 유한 개의 생성벡터 $d$를 음이 아닌 계수로 선형 결합해 더한다. 각 벡터를 한 행 $i in T$에 배정한다. 행마다 $e_i$ 자체를 포함하고 다음을 요구한다.]
#num(7)[$ e_j^top d>=M/t^2 (1/2-D_(i j)) quad (j in T). $]
#tr[The basic generators $e_i$ satisfy (7). The enlarged sets are measurable by eliminating real variables in finitely many linear inequalities, pairing lower and upper bounds in each step. If row $j in T$ falls below $t$ after a translation, the average of $D_(i j)$ over generators weighted proportionally to their coefficients exceeds $1/2$. Thus the lost mass is at most $2tau$. At least $1-4tau$ of the mass of $S$ remains eligible, meaning $j in T$ and $e_j^top g>=t$ at the new point.][기본 생성벡터 $e_i$는 (7)을 만족한다. 유한 개의 선형부등식에서 하한과 상한을 짝지어 한 변수씩 없애면 확대 집합이 가측임을 알 수 있다. 이동 뒤 $j in T$에서 값이 $t$ 미만으로 내려가면 이동계수에 비례하는 가중치로 평균한 $D_(i j)$가 $1/2$을 넘는다. 따라서 잃는 가중치는 $2tau$ 이하다. $S$의 가중치 중 $1-4tau$ 이상은 여전히 $j in T$, $e_j^top g>=t$를 모두 만족한다. 이 두 조건을 만족하는 행을 적격 행이라 부른다.]

#tr[Use any fixed sublist of nonexceptional candidates. For row $i$ let $R_i$ be the largest $W_S$ among enlarged sets containing $G$ for which $i$ is eligible, or zero if none. On the union of enlarged sets,][예외가 아닌 후보 중 일부를 미리 고른다. 확대한 집합이 $G$를 포함하고 $i$가 적격인 후보의 $W_S$ 중 가장 큰 값을 $R_i$로 둔다. 없으면 0이다. 확대 집합들의 합집합에서 다음이 성립한다.]
#num(8)[$ 1-4tau<=sum_i w_i frac(ind_(R_i>0),R_i). $]
#tr[Zero numerator means zero. Indeed each eligible row of a covering candidate with largest mass has that same $R_i$. On lines parallel to $e_i$, $R_i$ is nondecreasing in $s=e_i^top g$ since eligibility persists along $e_i$. If $R_i>0$ on a nonempty ray with lower endpoint $l>=t_(ast)$, then $R_i>=Q(l)/b$ in its interior by $Q(s)<=b R_i$ and passage to the endpoint. Conditional on all other coordinates the expected quotient in (8) is at most $b$. This and (6), followed by $tau arrow.b 0$, prove (4). In the second line of (5), if $rho_i>eta$ the independent component $X-rho_i Y_i$ must be at most $h-eta t_(ast)$ and has variance at most one. The corresponding integrated contribution per unit weight is $o(b)$. This proves that line.][분자가 0이면 항 전체를 0으로 둔다. $G$를 덮는 후보 중 가중치가 가장 큰 후보에서 적격 행은 모두 그 가중치를 $R_i$로 갖는다. $e_i$ 방향으로 이동하면 적격 조건을 유지하므로 이 방향의 직선에서 $R_i$는 $s=e_i^top g$에 대해 감소하지 않는다. $R_i>0$인 반직선이 비어 있지 않고 아래 끝점이 $l>=t_(ast)$이면 $Q(s)<=b R_i$에서 끝점으로 접근해 내부에서 $R_i>=Q(l)/b$를 얻는다. 다른 좌표를 고정하면 (8)의 분수의 기댓값은 $b$ 이하다. (6)을 쓰고 $tau arrow.b 0$으로 보내면 (4)가 나온다. (5)의 둘째 줄에서 $rho_i>eta$이면 독립 성분 $X-rho_i Y_i$는 $h-eta t_(ast)$ 이하여야 한다. 분산이 1 이하이므로 가중치 한 단위당 적분값은 $o(b)$이다. 이로써 둘째 줄이 성립한다.]

#sub("Bounded intervals","유계 구간")
#tr[For the first line of (5), put $H=max_(x in I) abs(x)$ and fix $B>H+2$. If a successful original candidate has mass at least $tau W_S$ in rows with $abs(rho_i)t>B$, retain just these rows at level $b/tau$. Their new threshold $t'$ satisfies $t'<=t$ and $t-t'<=log(1/tau)/t'$ for small $b$ by integration of the normal hazard $frac(phi(x),Q(x))>=x$ for $x>0$. Every retained row then has $abs(rho_i)t'>B-1$. Apply (6) at this level and (8) with basic generators to candidates with this property. When $X in I$, contributing rows need $abs(X-rho_i Y_i)>=B-1-H$. This case costs at most][(5)의 첫째 줄에서 $H=max_(x in I) abs(x)$로 놓고 $B>H+2$를 고정한다. 기각 조건을 만족한 원래 후보에서 $abs(rho_i)t>B$인 행의 가중치가 $tau W_S$ 이상이면 이 행만 남기고 수준을 $b/tau$로 올린다. 새 문턱 $t'$는 $t'<=t$이며 $b$가 작을 때 $t-t'<=log(1/tau)/t'$이다. $x>0$일 때 $frac(phi(x),Q(x))>=x$를 적분하면 된다. 남은 모든 행에서 $abs(rho_i)t'>B-1$이다. 이 조건을 갖춘 후보들에 새 수준에서 (6)을 적용하고 기본 생성벡터로 (8)을 쓴다. $X in I$이면 기여하는 행에서 $abs(X-rho_i Y_i)>=B-1-H$여야 한다. 이 경우의 확률은 다음 값 이하다.]
$ frac(2b Q(B-1-H),tau(1-4tau))+o(b). $

#tr[Otherwise retain rows with $abs(rho_i)t<=B$ at level $b'=b/(1-tau)$. The same condition holds at the new threshold, again denoted $t$. Use this sublist and (6) at $b'$. On its nonexceptional candidates add the generators][나머지 경우에는 $abs(rho_i)t<=B$인 행을 수준 $b'=b/(1-tau)$에서 남긴다. 새 문턱도 $t$로 쓰면 같은 조건이 성립한다. 이 조건을 갖춘 후보에 수준 $b'$로 (6)을 쓴다. 예외가 아닌 후보에 다음 생성벡터를 추가한다.]
$ e_i plus.minus (L/t) f_i, quad f_i=frac(a-rho_i e_i,sqrt(1-rho_i^2)). $
#tr[Fix $L>=1$ and $M>=8L B$ before classifying candidates. For small $b$, $abs(e_j^top f_i)<=4B/t$ gives (7). The projection on $e_i$ is one, so either added generator preserves eligibility for row $i$. Condition on coordinates orthogonal to the plane of $e_i,f_i$. Then $s=Y_i$, $v=f_i^top G$ are independent standard normals. Let $l(v)$ be the lower endpoint at this $v$ and level $b'$. If any such ray is nonempty all are, and][분류 전에 $L>=1$, $M>=8L B$를 고정한다. $b$가 작으면 $abs(e_j^top f_i)<=4B/t$이므로 (7)이 성립한다. $e_i$에 대한 내적은 1이므로 두 생성벡터 모두 $i$의 적격 조건을 보존한다. $e_i,f_i$ 평면에 수직인 좌표를 고정하면 $s=Y_i$, $v=f_i^top G$는 독립인 표준정규변수다. 이때 수준 $b'$에서 반직선의 아래 끝점을 $l(v)$로 쓴다. 반직선 하나라도 비어 있지 않으면 모두 비어 있지 않고 다음이 성립한다.]
$ l(v')<=l(v)(1+abs(v-v')/L). $
#tr[Indeed move from an eligible point $s$ to coordinate $v'$ using its candidate generator. The increase in $s$ is $t abs(v-v')/L<=s abs(v-v')/L$. Now take the infimum.][적격인 점 $s$에서 그 후보의 생성벡터로 $v'$까지 옮기면 $s$가 $t abs(v-v')/L<=s abs(v-v')/L$만큼 늘어난다. 이제 하한을 취한다.]

#tr[The part $s>l(v)+1$ contributes at most $b' exp(-Q^(-1)(b'))$ at each $v$ by the normal tail ratio. The part $abs(v)>J$ costs at most $2b' Q(J)$. Elsewhere a contributing point with $X in I$ satisfies $abs(rho_i) l(v)<=H+J$ since $s>=l(v)>0$. For $L>=J$ the endpoint inequalities in both directions give][정규분포의 꼬리확률 비를 쓰면 $s>l(v)+1$인 부분은 각 $v$에서 $b' exp(-Q^(-1)(b'))$ 이하로 기여한다. $abs(v)>J$에서는 $2b' Q(J)$ 이하다. 나머지 부분에서 $X in I$인 적격 점은 $s>=l(v)>0$이므로 $abs(rho_i) l(v)<=H+J$를 만족한다. $L>=J$이면 양방향의 끝점 부등식에서 다음을 얻는다.]
$ abs(rho_i) abs(l(v)-l(0))<=2(H+J)J/L. $
#tr[Since $abs(rho_i)<=frac(B,Q^(-1)(b'))=o(1)$ and $X=rho_i s+sqrt(1-rho_i^2)v$, we have][$abs(rho_i)<=frac(B,Q^(-1)(b'))=o(1)$이고 $X=rho_i s+sqrt(1-rho_i^2)v$이므로 다음과 같다.]
$ v+rho_i l(0) in I+[-epsilon,epsilon], quad epsilon=2(H+J)J/L+o(1). $
#tr[Integrating the per-ray bound $b'$ over $v$ introduces the factor $p^(ast)(I)+2epsilon/sqrt(2pi)$ apart from the stated tails. For small $b$ only $abs(rho_i)<=eta$ can contribute. In (8) take $b arrow.b 0$ at fixed constants, then send $L,J,B$ successively to infinity and finally $tau arrow.b 0$. This proves (5) subject to (6).][각 반직선에서 얻은 상한 $b'$를 $v$에 대해 적분하면 앞의 꼬리 부분을 제외하고 $p^(ast)(I)+2epsilon/sqrt(2pi)$가 곱해진다. $b$가 작으면 $abs(rho_i)<=eta$인 행만 기여한다. (8)에서 상수를 고정하고 $b arrow.b 0$으로 보낸 뒤 $L,J,B$를 차례로 무한대로 보내고 마지막으로 $tau arrow.b 0$으로 보낸다. (6)을 전제로 (5)를 증명했다.]

#sec(3,"The exceptional candidates","예외 후보의 확률")
#sub("Gaussian sections","가우스 단면")
#tr[The convex sets used here are open intersections of finitely many symmetric slabs or the whole space. For any subspace let $f(y)$ be the probability of membership with projection fixed at $y$ and independent standard normal coordinates orthogonal to it. The function is even and log concave. To see this, for a closed symmetric convex set $K$ approximate its indicator by $exp(-j dist(dot,K))$ as $j arrow.r infinity$. Distance is convex by the triangle inequality and convex combinations of approximating points. Multiply by the Gaussian density in the orthogonal coordinates.][여기서 쓰는 볼록집합은 원점에 대해 대칭인 열린 평행띠 유한 개의 교집합 또는 전체 공간이다. 부분공간에 대한 정사영을 $y$에 고정하고 그에 수직인 좌표에 독립 표준정규변수를 넣을 때 이 집합에 속할 확률을 $f(y)$로 둔다. 이 함수는 짝함수이고 로그 오목하다. 이를 보이기 위해 닫힌 대칭 볼록집합 $K$에서 지시함수를 $j arrow.r infinity$일 때 $exp(-j dist(dot,K))$로 근사한다. 삼각부등식과 근사점들의 볼록 결합을 쓰면 거리는 볼록하다. 여기에 수직인 좌표의 가우스 밀도를 곱한다.]

#tr[For these positive continuous functions integrating out one real coordinate preserves log concavity. Let two slices $f_0,f_1$ have integrals $a_0,a_1$ and let $f_theta$ be the slice at fraction $0<theta<1$ on the joining segment. The increasing quantile map $T$ between normalized distributions satisfies $T'=frac(a_1 f_0,a_0 f_1 (T))$. The increasing change of variable $x arrow.r.bar (1-theta)x+theta T(x)$ and $1-theta+theta T'>=(T')^theta$ yield][이 양의 연속함수들에서 실수 좌표 하나를 적분해 없애도 로그 오목성이 유지된다. 두 단면 $f_0,f_1$의 적분값을 $a_0,a_1$이라 하고 둘을 잇는 선분의 비율 $0<theta<1$에서 단면을 $f_theta$라 한다. 정규화한 분포 사이의 증가 분위수 대응 $T$는 $T'=frac(a_1 f_0,a_0 f_1 (T))$를 만족한다. 증가하는 변수변환 $x arrow.r.bar (1-theta)x+theta T(x)$와 $1-theta+theta T'>=(T')^theta$를 쓰면 다음과 같다.]
$ integral f_theta>=integral f_0 (x)^(1-theta) f_1 (T(x))^theta (T'(x))^theta dif x=a_0^(1-theta) a_1^theta. $
#tr[Gaussian domination gives continuity at intermediate stages. Use bounded convergence under Gaussian measure to pass to the limit. Closed slabs with slightly reduced widths increase to open slabs. In dimension zero use the indicator itself. Reflection gives symmetry.][각 적분 단계에서 가우스 밀도로 지배하므로 연속성이 유지된다. 가우스 측도에서 유계 수렴을 써서 극한을 취한다. 열린 띠에는 폭을 조금 줄인 닫힌 띠를 늘려 접근한다. 0차원에서는 지시함수 자체를 쓴다. 대칭성은 반사로 얻는다.]

#tr[Take nested sets of this type $C_0 supset.eq C_1 supset.eq dots supset.eq C_N$, starting with the whole space. Set $D_j=C_(j-1) without C_j$. For a unit projection $Y$ take nonnegative weights $g_j (Y)$ of expectation one such that $abs(Y)$ is stochastically nondecreasing under the weighted laws. Then][전체 공간부터 시작해 이런 집합을 $C_0 supset.eq C_1 supset.eq dots supset.eq C_N$으로 잡는다. $D_j=C_(j-1) without C_j$로 둔다. 단위벡터 방향의 정사영 $Y$에 기댓값이 1인 음이 아닌 가중치 $g_j (Y)$를 주고 가중분포에서 $abs(Y)$가 확률적 순서로 감소하지 않는다고 하자. 그러면 다음이 성립한다.]
#num(9)[$ sum_j Exp[g_j (Y)ind_(D_j)]<=1. $]
#tr[The sections are nonincreasing in $abs(Y)$, so the weighted probability of $C_j$ cannot increase on replacing $g_j$ by $g_(j+1)$. Sum the differences. The ordering holds in particular for positive rays with increasing lower endpoints if the later normalized density divided by the earlier one is nondecreasing on their common support. Their difference changes sign at most once, from minus to plus.][단면은 $abs(Y)$가 커질 때 증가하지 않는다. 따라서 $g_j$를 $g_(j+1)$로 바꾸면 $C_j$의 가중 확률이 늘지 않는다. 차를 더하면 된다. 특히 양의 반직선에서 아래 끝점이 증가하고 공통 지지집합에서 나중 밀도를 앞 밀도로 나눈 값이 감소하지 않으면 이 순서가 성립한다. 정규화한 밀도의 차가 음에서 양으로 많아야 한 번 바뀌기 때문이다.]

#tr[For a plane projection write $f_j$ for the section of $C_j$. Suppose $Prb(C_(j-1))>=3/4$ through the last step. For fixed vectors $u,v$ in that plane and positive nondecreasing $t_j$ with $2 norm(u)/t_1<=1/4$ put $y_j=t_j v+u/t_j$. Then][평면에 정사영할 때 $C_j$의 단면을 $f_j$라 하자. 마지막 단계까지 매번 $Prb(C_(j-1))>=3/4$라고 하자. 이 평면에 벡터 $u,v$를 고정한다. $2 norm(u)/t_1<=1/4$을 만족하는 양의 비감소 수열 $t_j$에 대해 $y_j=t_j v+u/t_j$로 두면 다음이 성립한다.]
#num(10)[$ sum_(j=1)^N (f_(j-1) (y_j)-f_j (y_j))<=1+8(log 4) norm(u)/t_1. $]
#tr[If $j<N$, then $f_j (h)>=1/4$ whenever $norm(h)<=1/4$. Otherwise separation of $h$ from the convex set $lr({f_j>1/4})$ puts the latter in a half-plane of Gaussian mass at most $Phi(1/4)<0.60$. Positive Gaussian mass gives nonempty interior for a convex set. Even counting the complement the integral would be at most $0.60+0.40/4<3/4$. Log concavity now gives $log f_j (h)>=log f_j (0)-4(log 4)norm(h)$ in this ball. For $s=t_j,t=t_(j+1)$,][$j<N$일 때 $norm(h)<=1/4$이면 $f_j (h)>=1/4$이다. 아니면 볼록집합 $lr({f_j>1/4})$을 $h$와 분리해 가우스 확률이 $Phi(1/4)<0.60$ 이하인 반평면 안에 넣을 수 있다. 양의 가우스 확률을 갖는 볼록집합에는 내점이 있다. 여집합까지 포함해도 적분값은 $0.60+0.40/4<3/4$이 되어 모순이다. 이 공 안에서 로그 오목성에 따라 $log f_j (h)>=log f_j (0)-4(log 4) norm(h)$이다. $s=t_j,t=t_(j+1)$로 두면 다음과 같다.]
$ y_j=(s/t)y_(j+1)+(1-s/t)(1/s+1/t)u. $
#tr[Since $f_j (0)$ is maximal, log concavity yields $f_j (y_(j+1))-f_j (y_j)<=8(log 4)norm(u)(1/s-1/t)$, also true if the first value is zero. Summation proves (10). For a subsequence in (9) or (10), merge skipped layers into the next retained one. This can only increase nonnegative charges.][$f_j (0)$이 최댓값이므로 로그 오목성을 쓰면 $f_j (y_(j+1))-f_j (y_j)<=8(log 4)norm(u)(1/s-1/t)$이다. 첫 값이 0이어도 성립한다. 더하면 (10)이 나온다. (9)와 (10)을 부분열에 쓸 때는 건너뛴 층을 다음에 남긴 층에 합친다. 음이 아닌 기여량은 줄지 않는다.]

#sub("Exits from slabs","평행띠를 벗어나는 사건")
#tr[For each exceptional candidate normalize an optimizing array to a probability array $alpha$ with marginal $mu_i$ and set $Z=sum_i mu_i e_i$. Thus][각 예외 후보에서 최댓값을 주는 행렬을 정규화해 확률행렬 $alpha$를 얻는다. 주변확률을 $mu_i$, $Z=sum_i mu_i e_i$로 두면 다음이 성립한다.]
#num(11)[$ mu_i<=beta_i/tau^2, quad alpha_(i l)<=tau^(-2)(1+t^2 abs(c_(i l))) beta_i beta_l, quad t^2 c_(i l)<=M quad (alpha_(i l)>0). $]
#tr[Success implies $Z^top G>=t$. Order candidates by increasing $t$ and intersect successive slabs $abs(Z^top G)<t$. Stop immediately after a step takes the probability below $3/4$, or at the end. At the first exit choose one common sign so $Z^top G>=t$ after changing all directions by that sign. For each pair of signed projections $Y,Y'$ put][기각 조건이 성립하면 $Z^top G>=t$이다. $t$가 작은 후보부터 평행띠 $abs(Z^top G)<t$를 차례로 교차한다. 확률이 $3/4$ 미만으로 떨어지는 즉시 멈추거나 끝까지 간다. 처음으로 띠를 벗어나면 모든 방향에 같은 부호를 곱해 $Z^top G>=t$가 되게 한다. 부호를 정한 정사영 쌍 $Y,Y'$마다 다음과 같이 둔다.]
$ s=t(Y-t), quad s'=t(Y'-t), quad U=(1+(s+s')/2)_+, quad L=log(1/b). $
#tr[Under $alpha$ the mean of $U$ is at least one. On $max(s,s')>L$ bound $U$ by $(1+s)ind_(s>L)+(1+s')ind_(s'>L)$. Each summand at a fixed direction has expectation at most $2 Q(t)(L+2)e^(-L)$. Substitute $Y=t+s/t$ and use integration by parts to get the inequalities][$alpha$ 아래에서 $U$의 평균은 1 이상이다. $max(s,s')>L$에서는 $U$의 상한으로 $(1+s)ind_(s>L)+(1+s')ind_(s'>L)$를 쓴다. 각 방향을 고정하면 두 항의 기댓값은 각각 $2 Q(t)(L+2)e^(-L)$ 이하다. $Y=t+s/t$로 치환하고 부분적분에서 나오는 다음 부등식을 쓴다.]
#num(12)[$ x/(1+x^2) phi(x)<=Q(x)<=phi(x)/x quad (x>0). $]
#tr[The ray starts at $t+L/t$, which increases because $t>=t_(ast)$ and $t_(ast)^2>L$ by (12) for small $b$. The ratio of the later linear weight to the earlier increases with $Y$ on their common support by differentiation. Thus (9) applies after normalization. Summing over exits, (11), $beta_i=frac(b w_i,Q(t))$ and both signs show that this part contributes $O_tau (b(L+2)e^(-L))=o(b)$.][반직선은 $t+L/t$에서 시작한다. $t>=t_(ast)$이고 (12)에서 작은 $b$에 대해 $t_(ast)^2>L$이므로 시작점이 증가한다. 미분하면 공통 지지집합에서 뒤의 일차 가중치를 앞의 가중치로 나눈 비가 $Y$에 따라 증가한다. 정규화해 (9)를 쓴다. (11), $beta_i=frac(b w_i,Q(t))$와 두 부호를 모두 써서 이탈 사건들에 대해 더하면 이 부분의 기여는 $O_tau (b(L+2)e^(-L))=o(b)$이다.]

#tr[For the remaining part fix an ordered pair of correlation $c$. Keep only layers contributing this pair, so $t^2 c<=M$. We prove][나머지 부분에서 상관계수가 $c$인 순서쌍을 고정한다. 이 쌍이 기여하는 층만 남기면 $t^2 c<=M$이다. 다음을 보인다.]
#num(13)[$ sum_j Exp[ ind_(D_j) frac((1+t_j^2 abs(c))U_j ind_(max(s_j,s'_j)<=L),Q(t_j)^2)]<=C_M (1+L)^3. $]

#tr[First take layers where $t<=64(L+2)$ or $c< -1/2$. For $c=-1$ the charge vanishes. Otherwise $(Y+Y')/2=sigma N$, where $N$ is standard normal and $sigma^2=(1+c)/2$. Write $U=t sigma(N-h_t)_+$ with $h_t=(t-1/t)/sigma$ increasing. Integration of $u phi(h_t+u)$ over $u>0$ gives $Exp U<=t sigma phi(h_t)/h_t^2$. Hence][먼저 $t<=64(L+2)$ 또는 $c< -1/2$인 층을 보자. $c=-1$이면 기여가 0이다. 그 외에는 $(Y+Y')/2=sigma N$이고 $N$은 표준정규변수, $sigma^2=(1+c)/2$이다. $U=t sigma (N-h_t)_+$에서 $h_t=(t-1/t)/sigma$는 증가한다. $u>0$에서 $u phi(h_t+u)$를 적분하면 $Exp U<=t sigma phi(h_t)/h_t^2$이다. 따라서 다음과 같다.]
$ frac((1+t^2 abs(c)) Exp U,Q(t)^2)<=C t (1+t^2 abs(c))exp((t^2 c+2)/(1+c))<=C_M (1+L). $
#tr[For $c< -1/2$ the exponent is at most $-t^2/4$ for large $t$. For $c>=-1/2$ use $t^2 c<=M$ and exponential decay for negative $t^2 c$. Drop the truncation and apply (9) to $U/(Exp U)$ by the increasing density ratio.][$c< -1/2$이면 큰 $t$에서 지수가 $-t^2/4$ 이하다. $c>=-1/2$이면 $t^2 c<=M$을 쓰고 $t^2 c$가 음수일 때 지수적으로 줄어드는 점을 쓴다. 절단 조건을 빼고 밀도비가 증가하므로 $U/(Exp U)$에 (9)를 적용한다.]

#tr[In the remaining layers $abs(c)<=1/2$ for small $b$. Let $P$ take orthonormal plane coordinates to $(Y,Y')$. The eigenvalues $1 plus.minus c$ of $P P^top$ give $norm(P^(-1))<=2$. For fixed $s,s'$ with nonzero truncated charge, $-L-2<=s,s'<=L$ and $s+s'>-2$. The plane coordinate is][남은 층에서는 $b$가 작을 때 $abs(c)<=1/2$이다. 평면의 정규직교 좌표를 $(Y,Y')$로 보내는 행렬을 $P$라 한다. $P P^top$의 고윳값이 $1 plus.minus c$이므로 $norm(P^(-1))<=2$이다. 절단 후 기여가 양수인 $s,s'$를 고정하면 $-L-2<=s,s'<=L$이고 $s+s'>-2$이다. 평면 좌표는 다음과 같다.]
$ t P^(-1)(1,1)^top + t^(-1) P^(-1)(s,s')^top . $
#tr[The second numerator has norm at most $3(L+2)$, so (10) bounds the sum of conditional exit probabilities by a constant. After this substitution the joint density at each layer times $frac(1+t^2 abs(c),Q(t)^2)$ is at most][두 번째 항의 분자는 노름이 $3(L+2)$ 이하이다. 따라서 (10)에서 조건부 이탈 확률의 합은 상수 이하다. 치환 뒤 각 층의 결합밀도에 $frac(1+t^2 abs(c),Q(t)^2)$을 곱한 값은 다음 값 이하다.]
$ C(1+t^2 abs(c))exp((t^2 c-s-s')/(1+c))<=C_M. $
#tr[The Jacobian is $t^(-2)$, the remaining quadratic form in the exponent is nonpositive, and (12), $s+s'>-2$ and $t^2 c<=M$ give the bound. The rectangle has area at most $4(L+2)^2$ and $U<=1+L$ there. This proves (13).][야코비안은 $t^(-2)$이고 지수에 남은 이차형식은 양수가 아니다. 여기에 (12), $s+s'>-2$와 $t^2 c<=M$을 쓴다. 적분 직사각형의 넓이가 $4(L+2)^2$ 이하이고 그 안에서 $U<=1+L$이므로 (13)이 성립한다.]

#tr[Multiply (13) by $b^2 w_i w_l/tau^2$ using (11), sum over ordered pairs and both signs and add the discarded part. Total exit probability is $o(b)$. The probability therefore never falls below $3/4$ when $b$ is small. Since every successful exceptional candidate forces an exit, this proves (6). In particular (4) gives an absolute bound $C b$ for all $b>0$ by enlarging $C$.][이제 (11)에 따라 (13)에 $b^2 w_i w_l/tau^2$을 곱하고 모든 순서쌍과 두 부호에 대해 합친 뒤 앞서 뺀 부분을 더한다. 전체 이탈 확률은 $o(b)$이다. 따라서 작은 $b$에서는 확률이 $3/4$ 미만으로 내려가지 않는다. 예외 후보가 기각 조건을 만족하면 반드시 띠를 벗어나므로 (6)을 증명했다. 특히 (4)에서 절대상수 $C$를 키우면 모든 $b>0$에서 상한 $C b$를 얻는다.]

#sec(4,"Concentration around one row","한 행 주변으로의 집중")
#tr[In right tails changing all means to zero decreases the p-values and does not increase the denominator in (1). This can only increase the rejection probability. Center all $m$ rows. Use scores $X_i=u_i^top G$ and $p(x)=Q(x)$ or $2Q(abs(x))$. Here $z=Q^(-1)(lambda)$ in right tails and $z=Q^(-1)(lambda/2)>0$ in two tails. Write][오른쪽 단측에서 모든 평균을 0으로 바꾸면 p값은 커지지 않고 (1)의 분모도 늘지 않는다. 따라서 기각 확률은 줄지 않는다. 이제 $m$개 행 모두의 평균을 0으로 둔다. 점수는 $X_i=u_i^top G$이고 $p(x)=Q(x)$ 또는 $2Q(abs(x))$이다. 단측에서는 $z=Q^(-1)(lambda)$, 양측에서는 $z=Q^(-1)(lambda/2)>0$로 쓴다. 다음과 같이 놓는다.]
$ F(t)=1/m sum_i ind_(p(X_i)<=t), quad B=F(lambda), quad A=1-B, quad d=Exp[A B], quad Exp B=lambda. $
#tr[For a fixed group of fraction $delta$, denote its contribution to $F$ by $F_0$, still dividing by $m$. By (4),][전체에서 비율이 $delta$인 집단을 고정한다. 이 집단에서 센 수를 여전히 $m$으로 나눠 $F_0$로 쓴다. (4)에 따라 다음이 성립한다.]
#num(14)[$ Prb (sup_(0<t<=1) frac(F_0 (t),t)>=h)<=C delta/h quad (h>0). $]
#tr[For right tails apply the lemma to the group at level $delta/h$ with equal weights. For two tails take both signed copies per row with half weight. At $t/2$ at most one copy passes almost surely and the factors of two cancel. Empty groups contribute zero. Let $E$ denote rejection in (1), $R$ its rank and $t$ the chosen threshold on $E$. Then][단측에서는 그 집단에 같은 가중치를 주고 수준 $delta/h$에서 보조정리를 적용한다. 양측에서는 각 행의 두 부호에 가중치를 반씩 준다. $t/2$에서 거의 확실하게 한 부호만 통과할 수 있으므로 2가 약분된다. 빈 집단의 기여는 0이다. (1)에서 기각이 있는 사건을 $E$, 그 순위를 $R$, 선택한 기각 기준을 $t$라 하자. 그러면 다음이 성립한다.]
#num(15)[$ F(t)=R/m, quad t<=frac(q k F(t),A+1/m). $]

#sub("Mean distance","평균 거리")
#tr[Consider arbitrary sequences with $Prb(E)>=lambda$. Constants may depend on $lambda$. Put $r_(i j)=min_sigma norm(u_i-sigma u_j)$, allowing $sigma=1$ only in right tails and either sign in two tails. The pass indicators at $lambda$ disagree with probability at least $c_lambda r_(i j)$ for some $c_lambda>0$. Orient the second row in two tails to give nonnegative correlation. At correlation $rho$ close to one, let $s=sqrt(1-rho^2)$. The event $z<X_i<z+s$ has probability at least a constant times $r_(i j)$. Given such $X_i$, the chance of $z-s<X_j<z$ is bounded below by a positive constant since $X_j=rho X_i+s N$ for an independent standard normal $N$. In two tails this second interval lies inside $(-z,z)$ for $rho$ sufficiently close to one. Away from one use compactness, positive Gaussian density and continuity. At the right-tail endpoint $rho=-1$ disagreement still has positive probability.][$Prb(E)>=lambda$인 임의의 수열을 생각한다. 상수는 $lambda$에 의존할 수 있다. $r_(i j)=min_sigma norm(u_i-sigma u_j)$로 놓되 단측은 $sigma=1$만 허용하고 양측은 두 부호를 모두 허용한다. $lambda$에서 두 행의 통과 여부가 다를 확률은 어떤 $c_lambda>0$에 대해 $c_lambda r_(i j)$ 이상이다. 양측이면 두 번째 행의 방향을 골라 상관계수를 음이 아니게 한다. 상관계수 $rho$가 1에 가까울 때 $s=sqrt(1-rho^2)$로 놓자. $z<X_i<z+s$일 확률은 $r_(i j)$에 양의 상수를 곱한 값 이상이다. 이때 $X_i$를 고정하면 독립 표준정규변수 $N$으로 $X_j=rho X_i+s N$이라 쓸 수 있어 $z-s<X_j<z$일 확률이 양의 상수 이상이다. 양측에서는 $rho$가 1에 충분히 가까우면 둘째 구간이 $(-z,z)$ 안에 든다. 1에서 떨어진 범위에서는 콤팩트성, 가우스 밀도의 양수성과 연속성을 쓴다. 단측의 끝점 $rho=-1$에서도 불일치 확률은 양수다.]

#tr[Average disagreement is $2d$. Choose a reference row $a$ with mean distance $O(d)$. Orient the two-sided vectors toward it. Write $r_i=norm(u_i-a)$, $X=a^top G$ and][불일치 확률의 평균은 $2d$이다. 평균 거리가 $O(d)$인 기준 행 $a$를 고른다. 양측이면 이 행과 내적이 음이 아닌 쪽으로 방향을 고른다. $r_i=norm(u_i-a)$, $X=a^top G$로 쓰고 다음처럼 분해한다.]
$ X_i=rho_i X+W_i, quad rho_i=1-r_i^2/2, quad W perp X, quad Exp W_i^2<=r_i^2. $
#tr[Here $W$ is independent of $X$. If $d=0$ then $B$ is zero or one and $Prb(E)<=lambda$ directly. Assume $d>0$. Take a large constant $K$ and put $T={X<=K}$ in right tails or $T={abs(X)<=K}$ in two tails. We may ensure][여기서 $W$는 $X$와 독립이다. $d=0$이면 $B$가 0이나 1이므로 바로 $Prb(E)<=lambda$이다. 이제 $d>0$이라 하자. 충분히 큰 상수 $K$를 택하고 단측이면 $T={X<=K}$, 양측이면 $T={abs(X)<=K}$로 두면 다음을 만족시킬 수 있다.]
#num(16)[$ Exp[A ind_(T^c)]<=d/10. $]
#tr[For $r_i>=1/2$ the joint probability of failure and $T^c$ is at most $2r_i Prb(T^c)$. For $r_i<1/2$ failure there needs $abs(W_i)>=K/2$ for large $K$, costing at most $4r_i^2/K^2$. Average using the mean distance bound. There is also a function $omega_K (t) arrow.r 0$ as $t arrow.b 0$ such that for $0<t<Q(K+1)$ and $r_i<1/2$,][$r_i>=1/2$이면 $T^c$에서 통과하지 못할 결합확률은 $2r_i Prb(T^c)$ 이하다. $r_i<1/2$이면 큰 $K$에 대해 그곳에서 통과하지 못하려면 $abs(W_i)>=K/2$여야 한다. 이 확률은 $4r_i^2/K^2$ 이하다. 평균 거리의 상한으로 평균을 내면 된다. 또 $t arrow.b 0$일 때 $omega_K (t) arrow.r 0$인 함수가 있어 $0<t<Q(K+1)$ 및 $r_i<1/2$이면 다음이 성립한다.]
#num(17)[$ Exp [frac(ind_T ind_(p(X_i)<=t),p(X_i))]<=r_i omega_K (t). $]
#tr[On $T$ the relevant score is at most $K+abs(W_i)$. For $r=r_i>0$, integrate $frac(1,Q(K+s))$ over $s>=Q^(-1)(t)-K$ against the density of $r abs(N(0,1))$ for an upper bound. Splitting the exponent in half gives $r^(-1) exp(-s^2/(2r^2))<=C r exp(-s^2)$ for $s>=1$, $0<r<=1/2$. With (12) this provides an integrable bound after division by $r$. For $r=0$ the expectation vanishes.][$T$에서 해당 점수는 $K+abs(W_i)$ 이하다. $r=r_i>0$이면 $s>=Q^(-1)(t)-K$에서 $frac(1,Q(K+s))$를 $r abs(N(0,1))$의 밀도로 적분해 상한을 얻는다. 지수를 반으로 나누면 $s>=1$, $0<r<=1/2$에서 $r^(-1) exp(-s^2/(2r^2))<=C r exp(-s^2)$이다. (12)를 쓰면 $r$로 나눈 뒤에도 적분 가능한 상한을 얻는다. $r=0$이면 기댓값은 0이다.]

#tr[Compare $ind_E$ with $B-A B/2$, of mean $lambda-d/2$. On $T^c$ the expected positive difference costs at most $3d/20$ by (16). For $A<=L q$ it costs at most $3L q/2$. On $T$ with $A>L q$, rejection requires $t<=1/L$ and $F(t)/t>=L$. Rows with $r_i>=1/2$ have fraction $O(d)$, so their chance to contribute half this amount is $O(d/L)$ by (14). For closer rows bound the supremum by averaging the reciprocal terms in (17) at $1/L$. Markov's inequality gives $O(d/L)$ for large $L$. Fixing $L$ sufficiently large, $Prb(E)>=lambda$ thus implies $d=O(q)$.][$ind_E$와 평균이 $lambda-d/2$인 $B-A B/2$를 비교한다. 둘의 차에서 양의 부분의 기댓값은 (16)에 따라 $T^c$에서 $3d/20$ 이하이고 $A<=L q$에서 $3L q/2$ 이하다. $T$에서 $A>L q$이면 기각하려면 $t<=1/L$이고 $F(t)/t>=L$이어야 한다. $r_i>=1/2$인 행의 비율은 $O(d)$이므로 (14)에 따라 절반 이상을 기여할 확률은 $O(d/L)$이다. 더 가까운 행은 (17)에서 $1/L$을 넣은 역수 항들의 평균으로 상한을 잡는다. 마르코프 부등식에서 큰 $L$에 대해 $O(d/L)$을 얻는다. 충분히 큰 $L$을 고정하면 $Prb(E)>=lambda$이므로 $d=O(q)$이다.]

#sub("A closer group","더 가까운 집단")
#tr[The next estimates also hold for any new reference row of mean distance $O(q)$. For fixed $0<alpha<1$,][다음 추정은 평균 거리가 $O(q)$인 다른 기준 행에도 적용된다. $0<alpha<1$을 고정하면 다음과 같다.]
#num(18)[$ Prb(E,A>=alpha)=O_alpha (q^2). $]
#tr[On $T$ repeat the last two bounds with $L=alpha/q$. Outside $T$, all but fraction $alpha/2$ have $r_i<=C_alpha q$. The residual tail and Markov's inequality on the fraction failing show that $A>=alpha$ there costs $O_alpha (exp(-c_alpha/q^2))$. For small fixed $gamma>0$ and fixed $alpha>0$, the same exponential bound holds for both events][$T$ 안에서는 $L=alpha/q$로 앞의 두 상한을 쓴다. $T$ 밖에서는 비율 $alpha/2$만 제외하고 모든 행이 $r_i<=C_alpha q$를 만족한다. 잔차의 꼬리확률과 통과하지 못한 행의 비율에 대한 마르코프 부등식을 쓰면 그곳에서 $A>=alpha$일 확률은 $O_alpha (exp(-c_alpha/q^2))$이다. 작은 $gamma>0$과 $alpha>0$을 고정하면 아래 두 사건도 같은 꼴의 지수 상한을 갖는다.]
#num(19)[$ lr({p(X)<=lambda-gamma,A>=alpha}), quad lr({p(X)>=lambda+gamma,A<=1-alpha}). $]
#tr[Indeed a wrong classification for any $r_i<=C_alpha q$ requires $abs(W_i)$ bounded away from zero by the fixed quantile gap. On unbounded regions use $rho_i>0$ and the boundary nearest $z$ or $-z$.][해당 분위수 사이에 고정된 간격이 있으므로 $r_i<=C_alpha q$인 행의 통과 여부가 기준 행과 다르려면 $abs(W_i)$가 양의 상수 이상이어야 한다. 무한히 뻗은 영역에서는 $rho_i>0$과 $z$ 또는 $-z$에 가장 가까운 경계를 쓴다.]

#tr[We claim a reference row exists with mean distance $O(q)$ and at least $4/5$ of the rows within $O(q^2)$. Take a set $J$ of at least $199m/200$ rows with $r_i<=C q$ and put $alpha_0=1/200$. By (18), $Prb(A<=alpha_0)>=lambda-O(q^2)$. For residuals in $J$ let $L_0,U_0$ be the order statistics counting $ceil(abs(J)/50)$ from bottom and top. They are opposite in law, with second moments $O(q^2)$ since each square is at most 50 times the mean squared residual. In right tails $A<=alpha_0$ implies][평균 거리가 $O(q)$이고 전체의 $4/5$ 이상을 거리 $O(q^2)$ 안에 두는 기준 행이 있음을 보이자. $r_i<=C q$인 행 $199m/200$개 이상으로 집합 $J$를 만들고 $alpha_0=1/200$으로 둔다. (18)에 따라 $Prb(A<=alpha_0)>=lambda-O(q^2)$이다. $J$의 잔차를 정렬해 아래와 위에서 각각 $ceil(abs(J)/50)$번째 값을 $L_0,U_0$로 둔다. 둘은 부호를 바꾸면 분포가 같다. 각 제곱이 잔차 제곱 평균의 50배 이하이므로 2차 적률은 $O(q^2)$이다. 단측이면 $A<=alpha_0$일 때 다음이 성립한다.]
#num(20)[$ X+L_0+C q^2 abs(X)>=z. $]
#tr[Fewer than $abs(J)/50$ rows in $J$ can have $X+W_i+C q^2 abs(X)<z$. In two tails (20) holds for at least one of $(X,W)$ and $(-X,-W)$ except on an exponentially small event. A pass opposite in sign to $X$ needs $abs(W_i)>=z$. The chance of more than $1/200$ of $J$ passing that way is exponentially small, leaving fewer than $abs(J)/50$ exceptions in all.][$J$에서 $X+W_i+C q^2 abs(X)<z$인 행이 $abs(J)/50$개보다 적기 때문이다. 양측에서는 확률이 지수적으로 작은 사건을 제외하면 $(X,W)$와 $(-X,-W)$ 중 하나 이상에서 (20)이 성립한다. $X$와 반대 부호로 통과하려면 $abs(W_i)>=z$여야 한다. 그런 행이 $J$의 $1/200$을 넘을 확률은 지수적으로 작아 전체 예외가 $abs(J)/50$개 미만으로 남는다.]

#tr[For $0<=a<1/2$ the inverse of $x arrow.r.bar x+a abs(x)$ differs from the identity at $y$ by at most $2a abs(y)$. Conditioning on $W$ and using bounded $Q''$, the probability of (20) is at most][$0<=a<1/2$이면 $x arrow.r.bar x+a abs(x)$의 역함수와 항등함수가 $y$에서 차이 나는 크기는 $2a abs(y)$ 이하다. $W$를 조건으로 두고 $Q''$가 유계임을 쓰면 (20)의 확률은 다음 값 이하다.]
$ Exp Q(z-L_0)+O(q^2)=Q(z)+phi(z) Exp L_0+O(q^2). $
#tr[Use the bound once or twice as appropriate. The lower bound for $Prb(A<=alpha_0)$ yields $Exp(U_0-L_0)=-2 Exp L_0=O(q^2)$. For two independent uniform indices in $J$, the probability that $abs(W_i-W_j)>C' q^2$, also averaging over $W$, is at most $4/50+O(1/C')$. Both indices are in the central interval except with probability at most $4/50$, and Markov bounds the width. Choose $C'$ so the probability is below $1/10$. If $norm(u_i-u_j)>=C'' q^2$ for sufficiently large $C''$, the standard deviation of $W_i-W_j$ is at least $10 C' q^2$ since $abs(rho_i-rho_j)=O(q^2)$. Such pairs exceed the threshold with probability greater than $4/5$. Thus fewer than $1/8$ of the pairs in $J$ have such distance. Some row of $J$ has the claimed group and still has mean distance $O(q)$ by the triangle inequality.][단측이면 한 번, 양측이면 두 번 이 상한을 쓴다. $Prb(A<=alpha_0)$의 하한을 쓰면 $Exp(U_0-L_0)=-2 Exp L_0=O(q^2)$이다. $J$에서 균등하게 독립으로 두 행을 고르고 $W$에 대해서도 평균하면 $abs(W_i-W_j)>C' q^2$일 확률은 $4/50+O(1/C')$ 이하다. 둘 중 하나라도 중앙 구간 밖에 있을 확률은 $4/50$ 이하이고 너비에는 마르코프 부등식을 쓴다. 이 확률이 $1/10$ 미만이 되게 $C'$를 고른다. 충분히 큰 $C''$에 대해 $norm(u_i-u_j)>=C'' q^2$이면 $abs(rho_i-rho_j)=O(q^2)$이므로 $W_i-W_j$의 표준편차는 $10 C' q^2$ 이상이다. 이런 쌍은 문턱을 넘을 확률이 $4/5$보다 크다. 따라서 $J$에서 이만큼 떨어진 쌍은 $1/8$ 미만이다. $J$의 한 행이 원하는 집단을 갖고 삼각부등식에 따라 평균 거리도 여전히 $O(q)$이다.]

#tr[Use this new reference row and reorient if necessary. On this closer group use the median in (20), averaging the middle two when necessary. Replace $C q^2 abs(X)$ by $C q^4 abs(X)$ and keep $alpha_0$. This gives][이 행을 새 기준 행으로 삼고 필요하면 방향을 다시 정한다. 더 가까운 집단에서 (20)에 중앙값을 쓴다. 짝수 개일 때는 가운데 두 값을 평균한다. $C q^2 abs(X)$를 $C q^4 abs(X)$로 바꾸고 $alpha_0$는 유지하면 다음과 같다.]
#num(21)[$ Prb(A<=alpha_0)<=lambda+O(q^4). $]
#tr[The median has mean zero by symmetry and second moment $O(q^4)$. In two tails too many opposite passes still have exponentially small probability. This yields the precision needed for the coefficient.][대칭성에 따라 중앙값의 평균은 0이고 2차 적률은 $O(q^4)$이다. 양측에서 반대 부호로 통과하는 행이 너무 많을 확률은 여전히 지수적으로 작다. 이 정밀도로 계수를 구할 수 있다.]

#sec(5,"The contribution from distant rows","멀리 떨어진 행의 기여")
#tr[With this reference row put $cal(F)={i:r_i>=1/2}$ of fraction $delta=O(q)$, and $eta=(log(1/q))^(-1/4)$. Set][새 기준 행에서 $cal(F)={i:r_i>=1/2}$로 두면 그 비율은 $delta=O(q)$이다. $eta=(log(1/q))^(-1/4)$로 두고 다음과 같이 쓴다.]
$ cal(D)={i in cal(F):rho_i<=eta}, quad s_q=abs(cal(D))/m. $
#tr[In two tails all $rho_i$ are nonnegative. We claim][양측에서는 모든 $rho_i$가 음이 아니다. 다음을 보이자.]
#num(22)[$ Prb(E)<=lambda+cases(q k s_q+o(q^2) & quad #tr[right tails][단측], q k^2 s_q+o(q^2)&quad #tr[two tails][양측]). $]
#tr[By (21) it suffices to bound rejection with $A>=alpha_0$. Outside $T$ use the exponentially small bound of (18). Fix $0<epsilon<1/4$. We have $t<=q/alpha_0$ and $F(t)/t>=alpha_0/q$. The chance on $T$ of at least $epsilon R$ passes outside $cal(F)$ is $o(q^2)$ by (17), the $O(q)$ mean distance and Markov at $epsilon alpha_0/q$. Thus if $A>=alpha>=alpha_0$, at least $(1-epsilon)R$ passes come from $cal(F)$ except for this error. If $delta=0$ we are done. Otherwise (15) gives a Simes crossing on $cal(F)$, using signed copies in two tails, at level][(21)에 따라 $A>=alpha_0$인 기각만 다루면 된다. $T$ 밖은 (18)에서처럼 확률이 지수적으로 작다. $0<epsilon<1/4$을 고정한다. 이때 $t<=q/alpha_0$이고 $F(t)/t>=alpha_0/q$이다. $T$ 안에서 $cal(F)$ 밖의 통과 행이 $epsilon R$개 이상일 확률은 $o(q^2)$이다. (17), 평균 거리 $O(q)$와 $epsilon alpha_0/q$에서의 마르코프 부등식을 쓴다. 이 오차를 빼면 $A>=alpha>=alpha_0$에서 $cal(F)$에 속한 통과 행이 $(1-epsilon)R$개 이상이다. $delta=0$이면 끝난다. 그 외에는 (15)에 따라 $cal(F)$에서 다음 수준의 Simes 기각 조건이 성립한다. 양측이면 두 부호를 쓴다.]
#num(23)[$ b=frac(q k delta,(1-epsilon)alpha). $]
#tr[Since $b=O(q^2)$, (12) gives $eta Q^(-1)(b) arrow.r infinity$. Fix $0<gamma<min(k,lambda)/2$. On $p(X)<=lambda-gamma$ use (19). The part $abs(p(X)-lambda)<=gamma$ lies in at most two bounded intervals of length $O_lambda (gamma)$. The first line of (5) with $alpha=alpha_0$ in (23) bounds the cost by $O_lambda (gamma q^2)+o(q^2)$ at fixed $gamma,epsilon$. Finally, on $p(X)>=lambda+gamma$ use (19) to take $alpha=1-epsilon$. In right tails use the second line of (5) on $X<=z$. In two tails use the first line on $[-z,z]$, with $p^(ast)=k$. In either case the relevant weight is $s_q/delta$. After the normalized limit superior let $gamma arrow.b 0$ and $epsilon arrow.b 0$. This gives (22) since $s_q=O(q)$.][$b=O(q^2)$이므로 (12)에서 $eta Q^(-1)(b) arrow.r infinity$이다. $0<gamma<min(k,lambda)/2$를 고정한다. $p(X)<=lambda-gamma$인 곳에서는 (19)를 쓴다. $abs(p(X)-lambda)<=gamma$인 부분은 길이가 $O_lambda (gamma)$인 유계 구간 두 개 이내에 들어간다. (23)에 $alpha=alpha_0$을 넣고 (5)의 첫째 줄을 쓰면 고정된 $gamma,epsilon$에서 확률이 $O_lambda (gamma q^2)+o(q^2)$ 이하다. 끝으로 $p(X)>=lambda+gamma$에서는 (19)에 따라 $alpha=1-epsilon$을 쓴다. 단측이면 $X<=z$에 (5)의 둘째 줄을 적용한다. 양측이면 $[-z,z]$에 첫째 줄을 쓰며 $p^(ast)=k$이다. 두 경우 모두 해당 가중치는 $s_q/delta$이다. $q^2$으로 나누어 상극한을 취한 뒤 $gamma arrow.b 0$, $epsilon arrow.b 0$으로 보낸다. $s_q=O(q)$이므로 (22)가 나온다.]

#sub("A constraint on the distant fraction","멀리 떨어진 행의 비율에 대한 제약")
#tr[Fix a compact interval $I$ inside $p(x)<lambda$. First $Prb(E^c,X in I)=o(1)$. Indeed $Prb(E,p(X)>=lambda+gamma)=o(1)$ by (18) and (19), whereas $Prb(lambda<p(X)<lambda+gamma)=gamma$. Use $Prb(E)>=lambda$ and let $gamma arrow.b 0$. For fixed $0<beta<min_(x in I) p(x)$,][$p(x)<lambda$인 영역 안에 유계 닫힌 구간 $I$를 고정한다. 먼저 $Prb(E^c,X in I)=o(1)$이다. (18)과 (19)에 따라 $Prb(E,p(X)>=lambda+gamma)=o(1)$이고 $Prb(lambda<p(X)<lambda+gamma)=gamma$이다. $Prb(E)>=lambda$를 쓴 뒤 $gamma arrow.b 0$으로 보내면 된다. $0<beta<min_(x in I) p(x)$를 고정하면 다음이 성립한다.]
#num(24)[$ Prb (X in I, A>frac(q k,p(X)-beta))=o(1). $]
#tr[At a rejecting point on the left, $t<p(X)-beta$ and $F(t)/t>1/(p(X)-beta)>=1$. Rows with $r_i>sqrt(q)$ have fraction $O(sqrt(q))$ and by (14) chance $O(sqrt(q))$ to contribute at least $1/2$ to the ratio. Among the rest, the expected supremum for $t<=t_0$ on $X in I$ is $O(sqrt(q))$ by (17) with a small fixed $t_0$ and $K$ large enough for $I$. For $t>t_0$ any pass with $t<p(X)-beta$ needs $abs(W_i)$ bounded away from zero since $p$ is Lipschitz and $abs((1-rho_i)X)<=q/2 max_I abs(x)$. The expected fraction divided by $t_0$ tends to zero. This proves (24).][왼쪽 사건에서 기각하면 $t<p(X)-beta$이고 $F(t)/t>1/(p(X)-beta)>=1$이다. $r_i>sqrt(q)$인 행은 비율이 $O(sqrt(q))$이므로 (14)에 따라 이 비에 $1/2$ 이상 기여할 확률은 $O(sqrt(q))$이다. 나머지 행에서 $X in I$이고 $t<=t_0$일 때 상한의 기댓값은 (17)에 따라 $O(sqrt(q))$이다. 여기서 $I$를 덮게 $K$를 크게 잡고 $t_0$를 작게 고정한다. $t>t_0$이고 $t<p(X)-beta$일 때 통과하려면 $abs(W_i)$가 양의 상수 이상이어야 한다. $p$가 립시츠 함수이고 $abs((1-rho_i)X)<=q/2 max_I abs(x)$이기 때문이다. 이 행의 비율의 기댓값을 $t_0$로 나눠도 0으로 간다. 이로써 (24)가 성립한다.]

#tr[Define the conditional law by $X_i=rho_i x+W_i$ and put][조건부 분포를 $X_i=rho_i x+W_i$로 정하고 다음과 같이 둔다.]
$ D_q (x)=frac(1,m q) sum_(i in cal(D)) Prb(p(X_i)>lambda ∣ X=x). $
#tr[The fraction failing from $cal(D)$ divided by $q$ is at most $s_q/q=O(1)$. Thus (24), integration over $I$ and then $beta arrow.b 0$ give][$cal(D)$에서 통과하지 못한 행의 전체 대비 비율을 $q$로 나누면 $s_q/q=O(1)$ 이하다. (24)를 쓰고 $I$에서 적분한 다음 $beta arrow.b 0$으로 보내면 다음을 얻는다.]
#num(25)[$ limsup_(q arrow.b 0) integral_I D_q (x) phi(x) dif x<=integral_I frac(k,p(x)) phi(x) dif x. $]

#tr[Take a subsequence with $s_q/q arrow.r c$, assuming $c>0$ since zero is harmless. In two tails $rho_i<=eta$ on $cal(D)$, so $D_q (x) arrow.r c k$ pointwise. By continuity and shrinking intervals, (25) yields $c k<=frac(k,p(x))$ throughout the open passing region. Approach $z$ from above to get $c<=1/lambda$.][$s_q/q arrow.r c$인 부분열을 택한다. $c=0$이면 충분하므로 $c>0$이라 하자. 양측의 경우 $cal(D)$에서 $rho_i<=eta$이므로 각 점에서 $D_q (x) arrow.r c k$이다. 연속성과 구간 축소를 이용하면 (25)에서 열린 통과 영역 전체에서 $c k<=frac(k,p(x))$를 얻는다. 위에서 $z$로 다가가면 $c<=1/lambda$이다.]

#tr[In right tails take the empirical law of $r=max(0,-rho_i)$ on $cal(D)$. Realize a further subsequence with almost sure convergence as in Section 1 and write $pi$ for the limit law. On compact intervals changing positive $rho_i<=eta$ to zero changes the failure probability by $o(1)$ uniformly. Hence for each $x!=-z$,][단측에서는 $cal(D)$의 $r=max(0,-rho_i)$에 대한 경험분포를 쓴다. 1절처럼 부분열을 다시 택해 거의 확실하게 수렴하도록 나타내고 극한분포를 $pi$로 쓴다. 유계 닫힌 구간에서 양수인 $rho_i<=eta$를 0으로 바꿀 때 실패 확률은 균등하게 $o(1)$만큼 달라진다. 따라서 각 $x!=-z$에 대해 다음이 성립한다.]
$ D_q (x) arrow.r c integral d_r (x) pi(dif r). $
#tr[On intervals avoiding $-z$, continuity and (25) give][$-z$를 피하는 구간에서 연속성과 (25)를 쓰면 다음과 같다.]
$ c Q(x)integral d_r (x) pi(dif r)<=k quad (x>z, x!=-z). $
#tr[Right continuity extends this to all $x>=z$ with the convention in (3). Thus $c<=k/v_lambda$. With (22) and Section 1 this proves the upper bound in (2). Considering sequences at or above $lambda$ suffices by approximation of the supremum.][우연속성을 쓰면 (3)의 약속대로 모든 $x>=z$로 확장된다. 따라서 $c<=k/v_lambda$이다. (22)와 1절을 합치면 (2)의 상한을 얻는다. 상한값을 근사하면 되므로 기각 확률이 $lambda$ 이상인 수열만 생각해도 충분하다.]

#sec(6,"Examples attaining the coefficient","계수에 이르는 예")
#tr[Use only zero means. For right tails take any finitely supported law $pi$ inside $(0,1)$ and write $v(pi)$ for the supremum in (3). Choose $0<c<frac(k,v(pi))$ and let $r_(ast)$ be its largest support point. In two tails choose $0<c<1/lambda$, use only $r=0$ and put $r_(ast)=0$. Fix $theta>0$ small enough that $(1+theta)r_(ast)^2<1$. Take][모든 평균을 0으로 둔다. 단측은 $(0,1)$ 안의 유한 개 점에 질량을 둔 임의의 분포 $pi$를 고르고 (3)의 상한을 $v(pi)$로 쓴다. $0<c<frac(k,v(pi))$를 고르고 가장 큰 지지점을 $r_(ast)$로 쓴다. 양측은 $0<c<1/lambda$를 고르고 $r=0$만 쓰며 $r_(ast)=0$으로 둔다. $(1+theta)r_(ast)^2<1$이 되도록 작은 $theta>0$을 고정한다. 다음과 같이 정한다.]
$ m=ceil(q^(-1-theta)), quad n=floor(c q m). $
#tr[Use $m-n$ copies of one standard normal $X$. The other $n$ scores are][하나의 표준정규변수 $X$를 $m-n$번 그대로 쓴다. 나머지 $n$개 점수는 다음과 같다.]
$ -r_i X+sqrt(1-r_i^2)N_i, $
#tr[where the $N_i$ are independent standard normals independent of $X$. Round group counts from the support proportions with $O(1)$ error per group, preserving their total $n$.][여기서 $N_i$들은 서로 독립이고 $X$와도 독립인 표준정규변수다. 각 지지점의 비율로 정한 행 수를 집단마다 오차 $O(1)$ 안에서 정수로 조정하며 합은 $n$으로 맞춘다.]

#sub("The repeated rows","반복한 행")
#tr[On $p(X)<=lambda$ the following holds uniformly for small $q$ and some fixed $xi>0$.][$p(X)<=lambda$인 영역에서 어떤 고정된 $xi>0$과 충분히 작은 $q$에 대해 다음이 균등하게 성립한다.]
$ p(x) Exp[1+#sym.hash{i:p_i>lambda} ∣ X=x]<=(1-xi)q k m. $
#tr[Indeed the left side is at most $n v(pi)+O(1)$ in right tails and at most $n lambda k+1$ in two tails. Use the strict bound on $c$ and $q m arrow.r infinity$. The failure count is conditionally a sum of $n$ independent binary variables. The chance of exceeding its conditional mean by $xi q k m/2$ is at most $exp(-c' n)$ for some $c'>0$. The log moment generating function of a centered binary variable vanishes together with its derivative at zero and has second derivative at most $1/4$, the tilted binary variance. Bound it by $s^2/8$, multiply moment generating functions and apply Markov with a sufficiently small fixed $s>0$. Since $n/m arrow.r 0$, outside this event for small $q$ we have][왼쪽은 단측이면 $n v(pi)+O(1)$ 이하, 양측이면 $n lambda k+1$ 이하다. $c$에 대한 엄격한 부등식과 $q m arrow.r infinity$를 쓴다. 조건을 고정하면 통과하지 못한 행의 수는 독립인 이진변수 $n$개의 합이다. 그 수가 조건부 평균을 $xi q k m/2$만큼 넘을 확률은 어떤 $c'>0$에 대해 $exp(-c' n)$ 이하다. 중심화한 이진변수의 로그 적률생성함수는 원점에서 값과 도함수가 0이다. 이계도함수는 지수 가중치를 준 이진변수의 분산이라 $1/4$ 이하다. 따라서 로그 적률생성함수를 $s^2/8$로 제한하고 적률생성함수들을 곱해 작은 고정값 $s>0$에서 마르코프 부등식을 쓴다. $n/m arrow.r 0$이므로 이 사건 밖에서는 작은 $q$에 대해 다음이 성립한다.]
$ p(x)(1+#sym.hash{i:p_i>lambda})<=q k(m-n). $
#tr[Hence rank $m-n$ succeeds, contributing at least $lambda-o(q^2)$.][따라서 $m-n$번째 순위에서 기각 조건이 성립해 기각 확률에 $lambda-o(q^2)$ 이상 기여한다.]

#sub("The other rows","나머지 행")
#tr[On $p(X)>lambda$ a single minority p-value at most $b=q k/(m+1)$ ensures rejection. In two tails each such event jointly with this region has probability $k b$ by independence. In right tails the joint probability is $(1-o(1))b$ uniformly on the fixed finite support. Given its score $y>=Q^(-1)(b)$, the reference variable has mean $-r_i y$ and variance $1-r_i^2$. Put $u=Q^(-1)(b)$ in right tails and $u=Q^(-1)(b/2)$ in two tails. A pair of minority events has probability at most][$p(X)>lambda$이면 나머지 행 중 하나라도 p값이 $b=q k/(m+1)$ 이하면 기각한다. 양측은 독립성이 있으므로 각 사건과 이 영역의 결합확률이 $k b$이다. 단측에서는 고정된 유한 지지집합 전체에서 균등하게 결합확률이 $(1-o(1))b$이다. 그 행의 점수 $y>=Q^(-1)(b)$를 조건으로 두면 기준 변수의 평균이 $-r_i y$이고 분산이 $1-r_i^2$이기 때문이다. 단측은 $u=Q^(-1)(b)$, 양측은 $u=Q^(-1)(b/2)$로 둔다. 나머지 행의 두 사건이 동시에 일어날 확률은 다음 값 이하다.]
$ 4 exp(-frac(u^2,1+r_(ast)^2)). $
#tr[Use the signed sums of variance at most $2(1+r_(ast)^2)$ and the Gaussian exponential moment. By (12), $u^2=(2(2+theta)+o(1))log(1/q)$ and $n=O(q^(-theta))$. Since $(1+theta)r_(ast)^2<1$ the sum over pairs is $o(q^2)$. Subtracting pair intersections thus adds at least $c k q^2-o(q^2)$ in right tails and $c k^2 q^2-o(q^2)$ in two tails. Let $c$ approach its allowed upper endpoint and use the finite approximations of Section 1. This proves the lower bounds.][부호를 고른 합의 분산이 $2(1+r_(ast)^2)$ 이하라는 사실과 가우스 지수 적률을 쓴다. (12)에서 $u^2=(2(2+theta)+o(1))log(1/q)$이고 $n=O(q^(-theta))$이다. $(1+theta)r_(ast)^2<1$이므로 모든 쌍에 대해 더하면 $o(q^2)$이다. 쌍별 교집합을 빼도 단측에서 $c k q^2-o(q^2)$ 이상, 양측에서 $c k^2 q^2-o(q^2)$ 이상이 더해진다. $c$를 허용 범위 위 끝에 가깝게 하고 1절의 유한 근사를 쓰면 하한을 얻는다.]

#tr[For any fixed finite example replace each score by $sqrt(1-epsilon^2)$ times itself plus $epsilon$ times a fresh independent standard normal. This gives a positive definite correlation matrix. Almost surely no original p-value equals $lambda$ or any possible critical value in (1), a finite list. Decisions agree eventually as $epsilon arrow.b 0$. Bounded convergence gives arbitrary accuracy for each $q$. This completes the theorem.][유한한 예를 고정하고 각 점수에 $sqrt(1-epsilon^2)$을 곱한 뒤 새로운 독립 표준정규변수에 $epsilon$을 곱해 더한다. 상관행렬은 양의 정부호가 된다. 거의 확실하게 원래 p값은 $lambda$와 (1)에서 가능한 유한 개의 기각 기준 중 어느 것과도 같지 않다. 따라서 $epsilon arrow.b 0$일 때 결국 모든 결정이 같아진다. 유계 수렴에 따라 각 $q$마다 원하는 만큼 정확히 근사한다. 이로써 정리를 증명했다.]

#sec(7,"Right tails as the cap tends to one","단측 검정에서 기준값이 1에 가까운 경우")
#tr[The distribution in (3) has a simple limiting shape. We take successive limits, keeping $lambda$ fixed in (2).][식 (3)의 분포는 극한에서 단순한 형태를 갖는다. (2)에서 $lambda$를 고정한 채 먼저 $q$를 0으로 보낸 다음 아래 극한을 취한다.]

#lead[Proposition][명제]
#tr[Let $lambda arrow.t 1$, $k=1-lambda$, $a=Q^(-1)(k)=-z$. In right tails][$lambda arrow.t 1$, $k=1-lambda$, $a=Q^(-1)(k)=-z$로 둔다. 단측 검정에서 다음이 성립한다.]
$ v_lambda ∼ frac(2k,a^2) ∼ frac(k,log(1/k)), quad C_lambda ∼ k log(1/k). $
#tr[For any laws $pi=pi_lambda$ with $v(pi)/v_lambda arrow.r 1$, the square of a draw from $pi$ converges in distribution to the uniform law on $[0,1]$. Thus no fixed bound on the number of support points suffices.][$v(pi)/v_lambda arrow.r 1$인 임의의 분포 $pi=pi_lambda$에서 뽑은 값의 제곱은 분포상 $[0,1]$의 균등분포로 수렴한다. 따라서 지지점 수에 고정된 상한을 두면 이 극한에 이를 수 없다.]

#sub("Lower bound","하한")
#tr[Take independent $R,X,N$ with $R ∼ pi$ and $X,N$ standard normal. Put $Y=R X+sqrt(1-R^2)N$. The density of $X$ given $Y>=a$ is][서로 독립인 $R,X,N$을 택한다. $R$의 분포는 $pi$이고 $X,N$은 표준정규변수다. $Y=R X+sqrt(1-R^2)N$으로 둔다. $Y>=a$일 때 $X$의 조건부 밀도는 다음과 같다.]
$ frac(phi(x),k) integral d_r (x) pi(dif r). $
#tr[At $r=1$ the event includes equality. Conditioning leaves the law of $R$ unchanged. Given $R$ one may equivalently sample $Y$ standard normal and set $X=R Y+sqrt(1-R^2)N'$ with an independent standard normal $N'$. Hence given $Y>=a$, $X/a-R arrow.r 0$ in probability uniformly in the law of $R$, by (12) applied to $frac(Q((1+epsilon)a),Q(a))$. For fixed $-1<=s<t$ the density bound from (3) yields][$r=1$에서도 등호를 포함한다. 이 조건을 줘도 $R$의 분포는 그대로다. $R$이 주어졌을 때 $Y$를 표준정규변수로 뽑고 독립 표준정규변수 $N'$을 써서 $X=R Y+sqrt(1-R^2)N'$으로 두어도 같다. 따라서 $frac(Q((1+epsilon)a),Q(a))$에 (12)를 쓰면 $Y>=a$일 때 $X/a-R$은 $R$의 분포에 대해 균등하게 0으로 확률수렴한다. $-1<=s<t$를 고정하고 (3)에서 밀도를 제한하면 다음과 같다.]
#num(26)[$ Prb(s<=X/a<=t ∣ Y>=a)<=frac(v(pi),k) log frac(Q(s a),Q(t a)). $]
#tr[Choose $s=-epsilon,t=1+epsilon$ with $0<epsilon<1$. The left side tends to one. The logarithm divided by $a^2/2$ tends to $(1+epsilon)^2$ by (12). Take the infimum and then let $epsilon arrow.b 0$ for the lower bound.][$0<epsilon<1$에서 $s=-epsilon,t=1+epsilon$으로 잡는다. 왼쪽은 1로 간다. (12)에 따라 로그를 $a^2/2$로 나누면 $(1+epsilon)^2$으로 간다. 하한을 취한 뒤 $epsilon arrow.b 0$으로 보내면 원하는 하한이 나온다.]

#sub("Upper bound and limiting law","상한과 극한분포")
#tr[Fix $0<delta<1/2$ and choose $R^2$ uniform on $[delta,1-delta]$. Write $u=sqrt(delta)$, $v=sqrt(1-delta)$ and $sigma=sqrt(1-r^2)$. We show][$0<delta<1/2$를 고정하고 $R^2$이 $[delta,1-delta]$의 균등분포가 되게 한다. $u=sqrt(delta)$, $v=sqrt(1-delta)$와 $sigma=sqrt(1-r^2)$로 둔다. 다음을 보이자.]
#num(27)[$ sup_(x>=-a) integral_u^v 2r Q(x) Q((a-r x)/sigma) dif r<=(2+o(1))k/a^2. $]
#tr[For $x<=0$ the second tail is at most $Q(a/v)$ and for $x>=a/v$ so is the first tail. This is exponentially smaller than $k/a^2$. For $0<x<a/v$ put $t=x/a$ and $y=(x-a r)/sigma$. Both tail arguments are positive and][$x<=0$이면 둘째 꼬리확률이 $Q(a/v)$ 이하이고 $x>=a/v$이면 첫째 꼬리확률이 같은 상한을 갖는다. 이 값은 $k/a^2$보다 지수적으로 작다. $0<x<a/v$에서 $t=x/a$, $y=(x-a r)/sigma$로 두면 두 꼬리확률의 인수가 모두 양수이고 다음이 성립한다.]
$ x^2+(a-r x)^2/sigma^2=a^2+y^2. $
#tr[On $abs(t-r)>epsilon$ the bound $Q(w)<=exp(-w^2/2)$ for $w>=0$ gives an exponentially negligible contribution at fixed $epsilon>0$. On $abs(t-r)<=epsilon$ choose $epsilon$ small enough in terms of $delta$ that $t$ and $1-r t$ stay bounded away from zero. By (12),][$epsilon>0$을 고정하면 $abs(t-r)>epsilon$인 부분에서 $w>=0$일 때의 부등식 $Q(w)<=exp(-w^2/2)$에 따라 기여가 지수적으로 작다. $abs(t-r)<=epsilon$인 부분에서는 $delta$에 따라 $epsilon$을 작게 골라 $t$와 $1-r t$가 양의 상수 이상이 되게 한다. (12)에 따라 다음과 같다.]
$ Q(x)Q((a-r x)/sigma)<=frac(phi(a)phi(y)sigma,x(a-r x)). $
#tr[Since $frac(dif y,dif r)=-(a-r x)/sigma^3$, changing variables bounds the remaining integral by][$frac(dif y,dif r)=-(a-r x)/sigma^3$이므로 변수를 바꾸면 남은 적분은 다음 값 이하다.]
$ frac(2phi(a),a^3) sup_(r in [u,v], 0<=t<=1/v, abs(t-r)<=epsilon) frac(r(1-r^2)^2,t(1-r t)^2). $
#tr[The supremum runs over both variables. If no such $r$ exists for a given $t$ the integral is zero. By compactness the supremum tends to one as $epsilon arrow.b 0$. Now $phi(a) ∼ a k$ proves (27). Divide by $1-2delta$ and let $delta arrow.b 0$ to obtain the claimed equivalents.][상한은 두 변수 모두에 대해 취한다. 주어진 $t$에서 가능한 $r$이 없으면 적분값은 0이다. 콤팩트성에 의해 $epsilon arrow.b 0$일 때 이 상한은 1로 간다. $phi(a) ∼ a k$를 쓰면 (27)이 나온다. $1-2delta$로 나누고 $delta arrow.b 0$으로 보내면 주장한 점근식들을 얻는다.]

#tr[Finally apply (26) to any asymptotically minimizing laws. For $0<t<1$, outside conditional probability $o(1)$ the event $R<=t$ forces $X/a in [-epsilon,t+epsilon]$ and $R>t$ forces $X/a in [t-epsilon,1+epsilon]$. Taking limit superiors and then $epsilon arrow.b 0$ gives upper bounds $t^2$ and $1-t^2$ for the respective probabilities. They sum to one, proving the uniform limit for $R^2$. A bounded number of atoms cannot suffice since any fixed finite collection of disjoint intervals of positive length inside $(0,1)$ must all eventually have positive probability.][끝으로 점근적으로 최솟값에 이르는 임의의 분포열에 (26)을 쓴다. $0<t<1$일 때 조건부 확률이 $o(1)$인 부분을 빼면 $R<=t$일 때 $X/a in [-epsilon,t+epsilon]$이고 $R>t$일 때 $X/a in [t-epsilon,1+epsilon]$이다. 상극한을 취한 뒤 $epsilon arrow.b 0$으로 보내면 두 사건의 확률에 대한 상한이 각각 $t^2$과 $1-t^2$이다. 합이 1이므로 $R^2$의 극한은 균등분포다. $(0,1)$ 안에서 길이가 양수이고 서로 겹치지 않는 구간을 유한 개 고르면 결국 모든 구간이 양의 확률을 가져야 한다. 따라서 지지점 수가 유계일 수 없다.]

#if not ko [#pagebreak(weak:true)]
#sec(8,"Numerical illustration","계수의 수치 예")
#tr[For four right-tail caps above one half the table gives brackets for the fixed optimization (3) and its coefficient. These illustrate the formula. No step of the theorem relies on this computation. These intervals concern the limiting coefficient, with no error bound here for a fixed positive $q$.][단측 검정에서 기준값이 절반보다 큰 네 경우에 (3)의 최적화 값과 계수를 구간으로 표시했다. 공식을 이해하기 위한 예시이며 정리의 증명은 이 계산에 의존하지 않는다. 표는 극한에서 나타나는 계수에 관한 것이다. 양의 $q$를 고정했을 때의 오차 범위는 여기서 다루지 않는다.]

#align(center)[
 #table(columns: (auto,auto,auto), align:center, inset:(x:12pt,y:5pt), stroke:none,
 table.hline(stroke:.7pt+mark),
 [$lambda$], [$v_lambda$], [$C_lambda$],
 table.hline(stroke:.4pt+shade),
 [$0.60$], [$[0.170915,0.171040]$], [$[0.93545,0.93614]$],
 [$0.75$], [$[0.086763,0.086934]$], [$[0.71893,0.72036]$],
 [$0.90$], [$[0.025682,0.025743]$], [$[0.38845,0.38938]$],
 [$0.95$], [$[0.010735,0.010802]$], [$[0.23143,0.23289]$],
 table.hline(stroke:.7pt+mark))
]
#tr[For an upper bound on $v_lambda$ fix a finite law on $r$. On an interval of $x$ use $Q$ at the left endpoint and the average of $d_r$ at the right endpoint. Past 5 use $Q(5)$. For a lower bound fix a finite law on $x>=-a$. Its average payoff never exceeds the supremum over $x$. Minimize this average over $r$ using a partition of $[0,1]$. For each $x$ use the lower endpoint value of the range of $d_r (x)$ on each part. Indeed the derivative of $(-a+r x)/sqrt(1-r^2)$ in $r$ has the sign of $x-a r$, so the smaller endpoint value suffices. Use the left limit at 1, which can only lower the bound. The accompanying code evaluates both estimates by outward rounding.][먼저 $r$의 유한 분포를 고정해 $v_lambda$의 상한을 구한다. 각 $x$ 구간에서 $Q$는 왼쪽 끝점의 값을, $d_r$의 평균은 오른쪽 끝점의 값을 쓴다. 5를 넘으면 $Q(5)$로 제한한다. 하한에는 $x>=-a$에서 유한 분포를 하나 고른다. 그 분포에서 평균한 값은 $x$에 대한 상한을 넘지 않는다. $[0,1]$을 나눠 이 평균의 $r$에 대한 최솟값을 아래에서 추정한다. 각 $x$에서 각 조각의 양 끝에 해당하는 $d_r (x)$ 중 작은 값을 쓴다. $(-a+r x)/sqrt(1-r^2)$를 $r$에 대해 미분하면 그 부호가 $x-a r$의 부호와 같기 때문이다. 1에서는 왼쪽 극한을 쓰면 하한은 커지지 않는다. 첨부한 코드는 양 끝을 바깥쪽으로 반올림한다.]

#include "references.typ"
