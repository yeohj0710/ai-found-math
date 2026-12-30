# Excess false discovery rates in Gaussian Storey testing

**기각 기준에 상한을 둔 가우스 Storey 검정의 거짓발견률 초과분**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For a fixed threshold λ, the worst Gaussian false discovery rate of the capped plus-one Storey rule is λ + Θ(q² log(1/q)) as the nominal level q goes to zero. When every null is true it is λ + Θ(q²). The proof covers right-sided and two-sided tests and gives an ordinary BH example that keeps its order across a range of levels.

Storey 방식에서 p값을 세는 기준 λ를 고정하고 목표치 q를 0에 가깝게 낮춰도 최악의 거짓발견률은 λ에 가까워집니다. λ를 넘는 폭은 모든 귀무가설이 참이면 q², 거짓 귀무가설도 허용하면 q² log(1/q)에 비례합니다. 단측과 양측 검정에서 모두 성립합니다. 일반 BH에서는 같은 표본에서 목표치를 조금 바꿔도 하한을 유지하는 예를 구성했습니다.

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proof. Yeo does not claim credit for it. |
| Computer checks | Python with exact rational arithmetic integrates eight two-group examples, checks 90 level comparisons and enumerates 12 pairs of first and second cycle moments. No proof depends on these calculations. |
| Second AI review | Two separate OpenAI GPT-6 readers in Codex examined the English statements and proof only. Both identified the same closed-set approximation error. Section 2 uses their correction. They checked the maximal estimate, localization and median estimates, the Gaussian examples and the random level comparison. They did not establish priority, review the translation or audit the later numerical illustration. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the range of scores in the argument after (21), whose literal reading was false, the domains of (4) and (8), and the credit to earlier work. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Blanchard and Roquain gave the identical-p-value example reaching λ. Wei and Hoxha reported the ordinary Gaussian BH orders. The present contribution is the pair of matching orders for the excess in Storey testing, with a stable ordinary BH construction. The search found no earlier derivation of these excess orders. No priority claim is made. |

**Scope and limits** The estimator adds one to the count above λ and caps the critical values at λ. The statistics are jointly Gaussian with unit variances and arbitrary correlations. Family size may grow without restriction as q decreases. The orders do not specify the sharp coefficients or the worst case for a prescribed number of tests.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 만들었고, 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 파이썬으로 두 집단 예시 8개의 확률과 명목수준에 관한 부등식 90개를 유리수로 계산했습니다. 순환 통계량의 1차, 2차 적률 12쌍도 열거해서 확인했습니다. 증명은 계산에 의존하지 않습니다. |
| 다른 AI의 검토 | Codex의 OpenAI GPT-6 검토자 두 명이 영문 명제와 증명만 따로 읽었습니다. 두 검토자가 함께 지적한 닫힌집합 근사 오류를 2절에서 고쳤습니다. 최댓값 부등식, 특정 영역과 중앙값을 이용한 상한, 가우스 예와 표본에 따라 달라지는 명목수준의 비교를 다시 확인했습니다. 선후 관계, 한국어 번역과 이후에 추가한 수치 예시는 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 (21) 뒤 논증에서 글자 그대로 읽으면 틀리던 점수 범위, (4)와 (8)의 적용 범위, 선행 연구에서 가져온 방법의 표시입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 같은 p값만으로 λ에 이르는 예는 Blanchard와 Roquain이 보였습니다. 일반 가우스 BH의 차수는 Wei와 Hoxha가 보고했습니다. 여기서는 일반 BH에서 목표치를 바꿔도 유지되는 하한을 구성하고 Storey 방식에서 λ를 넘어서는 폭을 두 경우로 나눠 상한과 하한의 차수를 맞췄습니다. 검색한 범위에서 이 두 차수를 구한 선행 연구는 찾지 못했습니다. 선후 관계를 단정하지 않습니다. |

**적용 범위와 한계** λ보다 큰 p값의 수에 1을 더해 추정하고 기각 기준을 λ 이하로 제한합니다. 검정통계량은 분산이 1인 결합정규분포를 따릅니다. 상관관계에는 제약을 두지 않습니다. q가 작아질수록 검정 수를 제한 없이 늘릴 수 있습니다. 정확한 계수와 검정 수를 고정했을 때의 상한값은 구하지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Gaussian-Storey-Excess-EN-HJ-Yeo.pdf), [Korean](paper/Gaussian-Storey-Excess-KO-HJ-Yeo.pdf) |
| Source / 원본 | [both languages](paper/paper.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/gaussian-storey-excess), [Korean](https://hyeongjunyeo.vercel.app/math/gaussian-storey-excess) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
