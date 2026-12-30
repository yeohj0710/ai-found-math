# Sharp global-null asymptotics for the capped Gaussian Storey procedure

**모든 귀무가설이 참인 가우스 검정에서 기각 기준에 상한을 둔 Storey 방식의 거짓발견률 점근식**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For the capped plus-one rule the largest probability of a false rejection with all null hypotheses true is λ + Cλ q² + o(q²) at fixed λ. At λ = 1/2 the coefficients are 1 for right tails and 1/2 for two tails. A one-dimensional optimization gives the right-tail coefficient above 1/2. Its asymptotically optimal squared correlations have a uniform limiting distribution as λ approaches one.

기준값 λ를 고정하고 모든 귀무가설이 참일 때 하나라도 잘못 기각할 최대 확률은 λ + Cλ q² + o(q²)입니다. λ가 1/2이면 계수는 오른쪽 단측에서 1, 양측에서 1/2입니다. λ가 1/2보다 큰 단측 검정의 계수는 한 변수에 대한 최적화 문제로 정했습니다. λ를 1에 가깝게 보내면 최적값에 다가가는 모형에서 이 문제의 상관계수 제곱은 균등분포로 수렴합니다.

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proof. Yeo does not claim credit for it. |
| Computer checks | The Python program reproduces the four numerical brackets in Section 8 with integer arithmetic. No theorem depends on the calculation. |
| Second AI review | Two independent OpenAI GPT-6 readers in Codex received only the English statement and proof through Section 7. They checked the localized Simes estimate, the concentration and minority bounds, the matching examples and the successive limit. Clarifications address levels at least one, the domain in (17) and the two-variable supremum following (27). The readers did not check priority, typesetting, translation or the later illustration. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources and judged the results correct. It suggested changes of wording. Claude made the main ones on 30 December 2026. They concern the Korean title, the meaning of the cap in the abstract, and the exact value for identical p-values. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Blanchard and Roquain gave the identical-uniform example reaching the baseline λ. The Simes argument builds on Wei and Meng. The present work determines the limiting coefficient for every fixed cap and proves a bound localized to a bounded extra Gaussian projection. The search found no matching coefficient result. It may miss unindexed work. |

**Scope and limits** All null hypotheses are true. Gaussian test statistics have unit variances, arbitrary correlations and arbitrary finite family size at each q. The estimator adds one to the count above λ and caps the critical values at λ. The cap tends to one only after taking the small-q limit. No finite-q remainder bound is asserted.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 만들었고 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 파이썬으로 8절의 네 수치 구간을 정수 연산으로 재현했습니다. 증명은 이 계산에 의존하지 않습니다. |
| 다른 AI의 검토 | Codex의 OpenAI GPT-6 검토자 두 명이 7절까지 영문 명제와 증명만 따로 읽었습니다. 추가 관측값을 제한한 Simes 부등식, 검정들의 집중과 소수 집단의 기여, 하한의 예와 순차 극한을 확인했습니다. 수준이 1 이상인 경우, (17)의 범위와 (27) 뒤의 두 변수에 대한 상한을 명확히 했습니다. 선후 관계, 조판, 번역과 추후 추가한 수치 예시는 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토하고 결과가 맞다고 판단했습니다. 문구를 다듬으라는 의견도 냈습니다. 2026년 12월 30일에 Claude가 주요 의견을 반영했습니다. 고친 내용은 한국어 제목, 요약에서 상한이 뜻하는 것, 모든 p값이 같을 때의 정확한 값입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 동일한 균등 p값을 써서 λ에 이르는 예는 Blanchard와 Roquain이 보였습니다. Simes 부등식의 증명은 Wei와 Meng의 방법을 발전시켰습니다. 여기서는 모든 고정된 기준값에서 극한계수를 구하고 가우스 관측값 하나를 유계 구간에 제한한 부등식을 증명했습니다. 검색한 범위에서는 같은 계수를 구한 선행 결과를 찾지 못했습니다. 검색에 잡히지 않은 연구가 있을 수 있습니다. |

**적용 범위와 한계** 모든 귀무가설이 참이고 가우스 검정통계량의 분산이 1인 경우입니다. 상관관계에 제한을 두지 않으며 검정 수는 q마다 다르게 정할 수 있습니다. λ보다 큰 p값의 수에 1을 더해 추정하고 기각 기준은 λ 이하로 제한합니다. q를 먼저 0으로 보낸 뒤 λ를 1로 보냅니다. 고정된 q에서 나머지항의 상한은 구하지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Gaussian-Storey-Global-EN-HJ-Yeo.pdf), [Korean](paper/Gaussian-Storey-Global-KO-HJ-Yeo.pdf) |
| Source / 원본 | [both languages](paper/paper.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/gaussian-storey-global), [Korean](https://hyeongjunyeo.vercel.app/math/gaussian-storey-global) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
