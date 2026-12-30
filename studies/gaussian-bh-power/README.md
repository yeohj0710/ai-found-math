# A two-thirds logarithmic exponent for the false discovery rate of Gaussian Benjamini-Hochberg testing

**가우스 BH 검정 거짓발견률의 로그 3분의 2승 상한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Write L = log(2m) for m tests. If L is at most a fixed multiple A of log(1/q), the worst false discovery rate of ordinary Gaussian BH is at most C_A q L^(2/3) (log L)^(4/3) for large L. The argument compares images of the same event at successive covariance cutoffs and treats strongly negative correlations separately.

검정 수가 m개일 때 L = log(2m)으로 둡니다. L이 log(1/q)의 고정된 상수 A배 이하이고 충분히 크면 일반 가우스 BH 검정의 거짓발견률은 C_A q L^(2/3) (log L)^(4/3) 이하입니다. 공분산 기준값을 바꿔 가며 같은 사건을 옮긴 결과를 비교하고 음의 상관이 강한 행은 따로 다룹니다.

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proof. Yeo does not claim credit for it. |
| Computer checks | A separate Python check reproduced ten exponent vectors using exact fractions, including the balance of the two main costs. It does not test the probability estimates. The proof is independent of computation. |
| Second AI review | Two independent GPT-6.2 Sol reviewers in Codex read only the English mathematical statement and proof. They rechecked the strip and displacement argument, the previous-cutoff comparison, both transports and the entropy proof of the covering lemma. They found no substantive gap. Full blocks with a possibly shorter last block and the empty-list case were clarified. They did not check priority, translation, code or typesetting. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern a missing second moment condition before (21), one ambiguous selection rule in Korean, and the title and abstract. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Wei and Hoxha give the unrestricted order. Hoxha also bounds the contribution at small score thresholds and develops the paired-slope covering method used here. This paper gives an explicit two-thirds power estimate in log family size for polynomial growth. The search found no matching power bound and may miss unindexed results. |

**Scope and limits** Right-tailed or two-tailed Gaussian tests with arbitrary means, unit variances and arbitrary correlations, possibly singular. The family size is restricted. The constant can depend on A. Neither a finite-level prescription, the optimal power nor an unrestricted leading coefficient is obtained.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 만들었고 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 별도 파이썬 코드로 두 주요 비용의 균형을 포함해 지수 조합 열 개를 분수 연산으로 검산했습니다. 이 계산은 확률 부등식을 검증하지 않습니다. 증명은 계산에 의존하지 않습니다. |
| 다른 AI의 검토 | Codex의 GPT-6.2 Sol 검토자 두 명이 각각 영문 명제와 증명만 읽었습니다. 좁은 구간의 확률과 이동, 직전 기준값과의 비교, 두 가지 집합 이동과 엔트로피를 이용한 덮개 증명을 다시 확인했습니다. 결론에 영향을 주는 오류를 찾지 못했습니다. 마지막 묶음만 짧게 둘 수 있다는 점과 목록이 빌 때의 처리를 명시했습니다. 선후 관계, 번역, 코드와 조판은 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 (21) 앞에 빠진 2차 적률 조건, 지수를 고르는 규칙의 모호한 한국어 문장, 제목과 요약입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Wei와 Hoxha는 검정 수에 제한이 없는 경우의 차수를 구했습니다. Hoxha는 작은 점수 문턱값에서 나오는 기여를 제한하고 이 증명에서 쓴 두 기울기의 덮개 방법도 제시했습니다. 여기서는 다항식 범위에서 검정 수의 로그에 대해 3분의 2승 상한을 얻었습니다. 검색한 자료에서는 같은 지수의 상한을 찾지 못했습니다. 검색에 잡히지 않은 결과가 있을 수 있습니다. |

**적용 범위와 한계** 가우스 단측 검정과 양측 검정에서 분산은 1로 두고 평균과 상관관계에는 제한을 두지 않습니다. 공분산행렬이 특이해도 됩니다. 검정 수에 제한이 있고 상수는 A에 따라 달라질 수 있습니다. 특정 명목수준에서 쓸 보정값, 최적 지수, 검정 수에 제한이 없을 때의 정확한 선도계수는 구하지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Gaussian-BH-Power-EN-HJ-Yeo.pdf), [Korean](paper/Gaussian-BH-Power-KO-HJ-Yeo.pdf) |
| Source / 원본 | [both languages](paper/paper.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/gaussian-bh-power), [Korean](https://hyeongjunyeo.vercel.app/math/gaussian-bh-power) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
