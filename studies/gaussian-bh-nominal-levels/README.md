# Finite Gaussian BH bounds at nominal levels 0.05 and 0.10

**가우스 BH 절차의 거짓발견률 범위**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For one million tests at a nominal level of 0.05, the worst Gaussian FDR is between 0.05683028 and 0.351980 in one tail and between 0.05325832 and 0.322136 in two tails. We give lower and upper bounds at four family sizes and both nominal levels, 0.05 and 0.10. The upper bounds require joint Gaussianity only for the true nulls.

검정 100만 개에 목표치 5%를 적용하면 최악의 거짓발견률은 단측에서 5.68% 이상 35.20% 이하, 양측에서 5.32% 이상 32.22% 이하입니다. 검정 수 네 가지와 목표치 5%, 10%를 조합해 범위를 구했습니다. 상한은 귀무가설이 참인 검정들만 결합정규분포를 따르면 성립합니다.

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proof. Yeo does not claim credit for it. |
| Computer checks | The numerical bounds depend on the certificate. The verifier recomputes both sides of all 16 rows using integers, one-dimensional integration with rank probability bounds for the examples, and explicit upper sums for a Gaussian integral. A run from a copy passed. The analytic reductions require no computation. |
| Second AI review | Two fresh OpenAI GPT-6 readers in Codex each saw only the English statement and proof, including certificate source and table. They checked the Gaussian derivative identities, rank bounds, numerical comparisons, outward rounding and array sizes. They did not run the verifier or check the translation, typesetting or prior work. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources and judged the results correct. It suggested changes of wording. Claude made the main ones on 30 December 2026. They concern the credit to earlier work for models with several identical signals, the test sizes named in the Korean subtitle, and two reference versions. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Dobriban and Meng established earlier finite failures with Gaussian dependence. This numerical supplement gives enclosures for the requested nominal levels and sizes. Its upper bound uses the gradient of a truncated running maximum. Its lower bound integrates conditional rank probabilities in a related common-factor model. We make no sharpness or priority claim. |

**Scope and limits** Right-sided or two-sided BH tests with Gaussian statistics of unit variance. Lower bounds use repeated opposite signals and a common Gaussian factor. Upper bounds also cover smaller families and arbitrary remaining p-values. The intervals are wide and concern suprema, not typical error rates.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 만들었고, 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 구체적인 수치에는 정수 계산이 필요합니다. 하한은 공통 요인의 구간별 기각 순위 확률로, 상한은 가우스 적분을 구간마다 위에서 제한해 계산했습니다. 복사본에서 16개 행의 양쪽 범위를 모두 다시 확인했습니다. 적분 부등식까지는 계산에 의존하지 않습니다. |
| 다른 AI의 검토 | Codex의 별도 OpenAI GPT-6 검토자 두 명이 검산 코드와 표를 포함한 영문 명제와 증명만 읽었습니다. 미분 공식, 순위 확률의 범위, 수치 비교, 반올림과 정수 범위를 확인했습니다. 검토자들은 코드를 실행하거나 번역, 조판, 선행 연구를 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토하고 결과가 맞다고 판단했습니다. 문구를 다듬으라는 의견도 냈습니다. 2026년 12월 30일에 Claude가 주요 의견을 반영했습니다. 고친 내용은 똑같은 신호가 여럿인 모형을 먼저 쓴 연구의 표시, 한국어 부제에 적은 검정 수, 참고문헌 두 개의 판입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Dobriban과 Meng이 가우스 상관관계에서 거짓발견률이 목표치를 넘어서는 유한한 예를 제시했습니다. 이 보충 자료는 요청한 목표치와 검정 수에서 양쪽 범위를 계산합니다. 상한에는 구간별 최댓값의 기울기를, 하한에는 공통 요인을 고정했을 때의 순위 확률을 썼습니다. 최적성이나 선후 관계는 주장하지 않습니다. |

**적용 범위와 한계** 분산이 1인 가우스 검정통계량에 오른쪽 단측 검정이나 양측 검정을 적용합니다. 하한은 공통 요인에 서로 반대로 반응하는 두 집단에서 구했습니다. 상한은 검정 수가 더 적어도 성립하며 대립가설의 p값 분포에는 제약이 없습니다. 최악값을 둘러싼 범위가 넓어 일반적인 실험의 오류율을 추정하는 데 쓸 수 없습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Gaussian-BH-Nominal-Levels-EN-HJ-Yeo.pdf), [Korean](paper/Gaussian-BH-Nominal-Levels-KO-HJ-Yeo.pdf) |
| Source / 원본 | [both languages](paper/paper.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/gaussian-bh-nominal-levels), [Korean](https://hyeongjunyeo.vercel.app/math/gaussian-bh-nominal-levels) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py lower
python -B check.py upper
```

These runs can take several minutes. / 몇 분 걸릴 수 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
