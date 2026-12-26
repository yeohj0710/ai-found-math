# The exact first-order cost of uniform lotteries in three-candidate metric voting

**세 후보 선거에서 균일 추첨이 왜곡률에 더하는 정확한 일차항**

A rule sees rankings of three candidates, writes a list of K names with repetitions allowed and draws one entry uniformly. If D is the optimal distortion with arbitrary probabilities, the restriction increases worst-case distortion by (D − 1)/K + O(K⁻²). The leading coefficient is about 1.0261280929. After multiplication by K², the shortfall from the first-order prediction has every value from zero to about 0.5049848508 as a subsequential limit.

유권자의 순위표만 보고 세 후보의 이름을 중복해서 적을 수 있는 K칸짜리 명단을 정한 뒤 한 칸을 균일하게 뽑습니다. 당선 확률을 자유롭게 정할 때의 최적 왜곡률을 D라고 하면, 이 제한으로 최악의 비용 비율이 (D − 1)/K + O(K⁻²)만큼 높아집니다. 일차항의 계수는 약 1.0261280929입니다. 일차 근삿값에서 실제 최적값을 뺀 뒤 K²을 곱하면 극한점은 0부터 약 0.5049848508까지의 모든 값입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Asymptotic expansion and equality cases for worst-case distortion |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal, ran the AI and publishes the result. The AI found the proof. Yeo does not claim credit for the proof. |
| Computer checks | The proof does not depend on the checks. Exact arithmetic verifies the table of 20 ranking triples, signs used in the equality analysis, the rounding inequalities and the quadratic correction. On one profile with 40 voters and 1,110 tickets, all 617,716 count vectors were compared and the optimum was 75/37. |
| Second AI review | Yes. Claude Opus 5.6 reviewed the proof of the main limit on 26 December 2026. It re-derived the reduction to three rankings, the integer argument for the lower bound and the K+1 allocation for the upper bound, and found no gap. It checked the four-case table, the complete square and the constant with its own symbolic program. For 40 random cases it compared the six inequalities with a linear program over all distances. A numerical search for K = 1, 2, 3, 5, 10, 20, 40 and 80 stayed inside the stated range. It also confirmed that the two stationary points in Section 5.3 of the 2021 paper are not local minima. It did not re-derive the exact second-order formula or assess priority. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | Charikar and Ramakrishnan determined the unrestricted three-candidate value and an extremal family. Related work gives approximation bounds independent of the candidate count and lower bounds for short lists. The AI search found no earlier result giving this leading coefficient or the second-order interval for three candidates. The search does not establish priority. |

**Scope and limits** There are exactly three candidates and one winner. The rule fixes the list before the draw. We consider all consistent pseudometrics and all finite electorates, which may vary with K. The exact grid formula holds for all sufficiently large K. We give neither the smallest threshold nor values for every small K.

## 상태

| | |
|---|---|
| 결과의 종류 | 최악의 비용 비율에 대한 점근식과 등호 조건 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했으며 결과를 공개합니다. 증명은 AI가 찾았습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 검산에 의존하지 않습니다. 순위 세 종류의 조합 20개, 최악점의 등호 조건에 쓰인 부호, 반올림 부등식과 이차 오차 공식을 정확한 산술로 검산했습니다. 유권자 40명과 추첨표 1,110장의 예에서 617,716가지 배정을 모두 비교해 최적 왜곡률 75/37을 확인했습니다. |
| 다른 AI의 검토 | 있음. 2026년 12월 26일 Claude Opus 5.6이 주정리의 극한 증명을 검토했습니다. 순위를 세 종류로 줄이는 단계, 하계의 정수 논증, 상계의 K+1장 배정을 다시 유도했고 빈틈을 찾지 못했습니다. 네 경우의 표, 완전제곱식과 상수는 따로 짠 기호 계산으로 확인했습니다. 무작위 사례 40개에서는 여섯 부등식을 모든 거리를 다루는 선형계획의 답과 대조했습니다. K가 1, 2, 3, 5, 10, 20, 40, 80일 때의 수치 탐색 결과도 제시한 범위 안에 있었습니다. 2021년 논문 5.3절의 두 정지점이 국소 최솟점이 아니라는 점도 확인했습니다. 이차항의 정확한 공식은 다시 유도하지 않았고 최초 여부는 판단하지 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | Charikar와 Ramakrishnan은 당선 확률을 자유롭게 정할 때 세 후보의 최적값과 최악 사례를 구했습니다. 균일 추첨에 관한 기존 연구는 후보 수에 제한이 없는 경우의 근사 보장과 짧은 명단의 하계 등을 다룹니다. AI가 조사한 범위에서는 세 후보에 대해 같은 일차 계수와 이차 오차 구간을 제시한 결과를 찾지 못했습니다. 이 조사만으로 선취권을 판단할 수 없습니다. |

**적용 범위와 한계** 후보 3명 중 한 명을 뽑습니다. 추첨 전에 명단을 확정하고 순위에 맞는 모든 의사거리와 유한한 유권자 집단을 고려합니다. 유권자 구성은 K에 따라 달라질 수 있습니다. 격자 공식은 충분히 큰 모든 K에서 성립합니다. 공식이 적용되는 최소 K와 작은 K 전체의 값은 구하지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Three-Candidate-Lottery-EN-HJ-Yeo.pdf), [Korean](paper/Three-Candidate-Lottery-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Three-Candidate-Lottery-EN-HJ-Yeo.tex](paper/Three-Candidate-Lottery-EN-HJ-Yeo.tex), [Three-Candidate-Lottery-KO-HJ-Yeo.tex](paper/Three-Candidate-Lottery-KO-HJ-Yeo.tex) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/three-candidate-lottery), [Korean](https://hyeongjunyeo.vercel.app/math/three-candidate-lottery) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B verify.py
# in code/review
python -B check_algebra.py
python -B check_numeric.py
```

Run each group in the directory indicated. Keep assertions enabled. The review programs use SymPy, NumPy and SciPy. See the [check instructions](code/README.md) for dependencies, expected output and limits.

각 명령은 표시한 폴더에서 실행하세요. 검산할 때는 Python의 검증문을 켜 두세요. 별도 검토 코드에는 SymPy, NumPy, SciPy가 필요합니다. [검산 안내](code/README.md)에서 실행 환경과 결과를 해석하는 방법을 확인할 수 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
