# One scoring rule for several rivals

**한 채점법으로 여러 경쟁자가 선두를 따라잡는 조건**

How much of the Brier score must change before several rivals can match a leader under one strictly proper rule? With enough mirrored bands, all smaller nonempty sets can share a fixed rational threshold r while the full set requires any rational share from r up to but excluding one, requires the excluded endpoint, or admits no solution. On statistical questions in the discovery round of a five-model ForecastBench comparison, two rivals needed 62.18% jointly versus 52.02% for the second individual threshold. Neither later round reproduced the joint result with the same rule.

경쟁 모델이 저마다 다른 채점법에서 선두와 동점이 될 수 있어도 한 가지 채점법으로 동시에 따라잡기는 더 어려울 수 있습니다. 대칭 구간이 충분할 때 경쟁 모델 일부만 모은 모든 비어 있지 않은 집합에서 최소 변경 비중이 같은 유리수 r이라도, 전체에 필요한 비중은 r 이상 1 미만인 어떤 유리수로도 만들 수 있습니다. 경계인 1에서만 가능하거나 아예 불가능한 예도 있습니다. ForecastBench의 첫 회차 통계 문항에서 두 번째로 낮은 개별 문턱은 52.02%였고 두 모델이 동시에 따라잡으려면 62.18%가 필요했지만, 같은 규칙을 쓴 뒤의 두 회차에서는 이 결과가 재현되지 않았습니다.

![An example with a common threshold of two thirds](figure.svg)

## Status

| | |
|---|---|
| Result type | Sharp bounds and binary forecast constructions with a matched-panel application |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI found the proof. Yeo does not claim credit for the proof. |
| Computer checks | The proofs do not depend on computation. Exact checks cover 2,809 small matrix pairs, 280 constructed subsets, 200 dimension checks and four 100-question panels sharing all Brier scores. The empirical claims depend on data and code. Separate arithmetic verified 540 optimization certificates, 324 frozen-rule rows including sensitivity variants, and 1,660 fixed-rule comparisons after deletions or reweighting. |
| Second AI review | Yes. Claude Opus 5.6 reviewed the study on 26 December 2026. It re-derived Theorem 1 and Proposition 2 and found no gap. Its own floating-point linear program recomputed the thresholds in Table 1 from the matched forecasts and agreed, and 400 random constructions gave the thresholds stated in Theorem 1. It did not re-collect the source data, re-check the event grouping or assess priority. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | Elementary-score mixtures, ranking sensitivity, distance to a pairwise tie, linear programs and Helly’s theorem have prior sources. This study constructs the complete rational range of the joint threshold with all smaller thresholds fixed, even on a fixed reporting grid with matched Brier losses across any finite list of examples. The search found no earlier match to this full statement and cannot establish priority. |

**Scope and limits** Binary outcomes, fixed reports, a finite grid and a common rule. A positive Brier component makes every admissible rule strictly proper. A replacement share of one is a diagnostic boundary only. The comparison is retrospective, with five recorded model settings and three matched rounds. Individual submission times were unavailable. The study does not estimate the official ranking, population superiority or trading returns.

## 상태

| | |
|---|---|
| 결과의 종류 | 공통 문턱의 정확한 범위와 이진 예측 구성, 공통 문항 비교 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 증명을 찾았고 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 작은 행렬 2,809쌍, 구성한 부분집합 280건, 차원에 따른 경계 200건, 브라이어 점수가 같은 100문항 사례 네 가지를 분수로 검산했습니다. 실증 수치는 자료와 계산에 의존합니다. 별도 구현으로 최적화 증명서 540건과 민감도 분석을 포함한 고정 규칙 결과 324건, 문항을 빼거나 비중을 바꾼 고정 규칙 비교 1,660건을 확인했습니다. |
| 다른 AI의 검토 | 있음. 2026년 12월 26일 Claude Opus 5.6이 검토했습니다. 정리 1과 명제 2를 다시 유도했고 빈틈을 찾지 못했습니다. 따로 짠 부동소수점 선형계획으로 공통 문항의 예측에서 표 1의 문턱을 다시 계산해 같은 값을 얻었습니다. 무작위로 만든 예 400개에서도 정리 1이 말한 문턱이 나왔습니다. 원자료 수집과 사건 묶음은 다시 확인하지 않았고 최초 여부는 판단하지 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 기본 손실의 혼합, 채점법에 따른 순위 변화, 한 쌍의 동점까지 거리, 선형계획과 헬리 정리는 선행 연구에 있습니다. 이번에는 모든 작은 집합의 문턱을 고정하고 전체 문턱의 가능한 유리수 범위를 직접 구성했습니다. 유한 개 사례에 걸쳐 예측 눈금과 각 모델의 브라이어 점수까지 같게 만들 수 있습니다. 조사한 범위에서 이 결론 전체와 일치하는 선례를 찾지 못했으나 선취권은 판단할 수 없습니다. |

**적용 범위와 한계** 0과 1로 확정된 결과와 제출한 확률을 고정하고 모든 문항에 한 규칙을 씁니다. 브라이어 비중이 양수이면 정직하게 보고할 때만 기대손실이 최소입니다. 변경 비중 1은 경계 판정에만 씁니다. 다섯 모델 설정과 세 회차의 공통 문항을 사후에 비교했습니다. 개별 제출 시각은 확인할 수 없습니다. 공식 순위, 모집단의 우위나 시장 수익을 추정하지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/One-Scoring-Rule-for-Several-Rivals-EN-HJ-Yeo.pdf), [Korean](paper/One-Scoring-Rule-for-Several-Rivals-KO-HJ-Yeo.pdf) |
| Source / 원본 | [dimension-EN.typ](paper/dimension-EN.typ), [dimension-KO.typ](paper/dimension-KO.typ), [geometry.svg](paper/geometry.svg), [layout.typ](paper/layout.typ), [One-Scoring-Rule-for-Several-Rivals-EN-HJ-Yeo.typ](paper/One-Scoring-Rule-for-Several-Rivals-EN-HJ-Yeo.typ), [One-Scoring-Rule-for-Several-Rivals-KO-HJ-Yeo.typ](paper/One-Scoring-Rule-for-Several-Rivals-KO-HJ-Yeo.typ), [references.typ](paper/references.typ), [tables.typ](paper/tables.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/joint-score-thresholds), [Korean](https://hyeongjunyeo.vercel.app/math/joint-score-thresholds) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B verify.py
python -B check_panels.py
python -B examples.py
python -B dimension.py
python -B hundred.py
python -B revision.py
python -B solver.py
python -B evaluate.py
python -B sensitivity.py
# in code/review
python -B check_thresholds.py
```

Use a fresh working copy and run each group from the indicated directory. Some steps regenerate tables. Keep assertions enabled. Use Python 3.11 or newer. The independent review uses NumPy and SciPy. See the [check instructions](code/README.md) for dependencies, expected output and limits.

일부 명령이 표를 다시 만듭니다. 새 사본의 표시된 폴더에서 Python 3.11 이상으로 실행하세요. 검증문은 켜 두세요. 별도 검토 코드에는 NumPy와 SciPy가 필요합니다. [검산 안내](code/README.md)에서 실행 환경과 결과를 해석하는 방법을 확인할 수 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

## License / 이용 조건

**[ForecastBench](https://www.forecastbench.org/datasets/index.html) data and adaptations** use [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Copyright © 2024–2025 Forecasting Research Institute. This includes the 20 data files in [SOURCES.md](SOURCES.md) and the empirical data in the paper tables. We selected rounds and runs, matched and grouped records, removed titles and links from the matched file, and computed scores. These data are excluded from the repository’s default licenses.

**ForecastBench 자료와 가공 자료**에는 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)이 적용됩니다. [자료 20개의 목록과 변경 사항](SOURCES.md) 및 논문 표의 실증 자료를 확인하세요. 이 자료는 저장소의 기본 이용 조건에서 제외합니다.

CC BY 4.0 covers the paper text and original figures. MIT covers programs and the synthetic examples `grid.json`, `toy.json` and `hundred.csv`. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
