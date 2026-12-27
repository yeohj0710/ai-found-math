# Sharp flow-cut gaps for skew multicut and directed linear cut

**단말 순서로 정한 분리 문제에서 최대 흐름과 최소 절단의 격차**

HyeongJun Yeo, College of Pharmacy, Yonsei University

The ratio between minimum cut cost and maximum total flow has worst-case order Θ(log log k) for directed linear cut and directed skew multicut. For undirected skew multicut the order is Θ(2^(log* k)), using the base-two iterated logarithm. For unicast with delay limit D, we obtain an O(log log(D+3)) upper bound on the ratio of coding capacity to routing rate. A path exchange gives a cycle of length O(√(n log log(n+2))) in any n-vertex digraph requiring more than two acyclic color classes.

최소 절단 비용을 최대 흐름의 합으로 나눈 비율은 유향 선형 절단과 유향 스큐 다중 절단에서 최악의 경우 Θ(log log k)입니다. 무향 스큐 다중 절단에서는 밑이 2인 반복로그를 써서 Θ(2^(log* k))입니다. 지연 한도가 D인 일대일 통신에서 부호화 용량과 경로 전송률의 비율에 O(log log(D+3))의 상한을 얻었습니다. 정점 n개인 유향 그래프를 두 비순환 집합으로 나눌 수 없으면 길이가 O(√(n log log(n+2)))인 유향 순환이 있습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching distance-LP bounds, deterministic rounding and applications |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | The proof is independent of the checks. Integer and rational tests cover directed rounding, nested windows including 6,540 interval inequalities, 3,492 joint laws in the undirected recursion, a small prefix graph, layered cuts and finite time expansions. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived the results from the English text. It found one local gap in Lemma 3, which was repaired, and then confirmed the corrected lemma. GPT-6 readers in Codex re-derived the corrected proof as well. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | In part. The three orders in the table of Theorem 1 are proved in Lean 4 with Mathlib, upper and lower bounds, for the distance linear program. Unit costs, layered graphs, the algorithm, the hardness result, the networks and the bound on cycle length are not. The Lean kernel and the separate checker nanoda accept the proof. The Lean files were written by Claude Opus 5.6, and a second session of the same model checked that the statements match the paper. |
| Human expert review | None yet. |
| Prior work | Lupini proved in December 2026 that all three gaps are unbounded, with a lower bound of order log* k. Chekuri, Kamath, Kannan and Viswanath, Chekuri and Madan, and Bérczi, Chandrasekaran, Király and Madan gave logarithmic upper bounds. The exact orders of growth are what this study adds. The literature search found no matching pair of bounds. It does not establish priority. |

**Scope and limits** The three gaps are asymptotic up to constant factors for the distance linear program. At 1,000 ordered terminals the directed linear cut bound from the random map is about 76.73, versus 10 by halving. The lower bound uses very large instances. The directed examples include layered unit-cost graphs. The approximation lower bound uses P unequal to NP and the Unique Games hardness result. The communication lower bound concerns the best repeated time-expanded cut bound. Actual coding gain, the square-root girth question and the optimal directed low-diameter decomposition loss remain open here.

## 상태

| | |
|---|---|
| 결과의 종류 | 거리 선형계획 격차의 최적 상한과 하한, 결정론적 반올림과 응용 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 정수와 유리수 연산으로 유향 반올림, 중첩 구간의 부등식 6,540개, 무향 재귀 과정의 결합분포 3,492개, 작은 접두사 그래프, 층별 절단, 유한 시간의 통신망을 검사했습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 결과를 다시 유도했습니다. 보조정리 3에서 빠진 부분 하나를 찾았고, 고친 뒤 다시 확인했습니다. Codex의 GPT-6 검토자도 고친 증명을 다시 유도했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 일부를 증명했습니다. 정리 1의 표에 있는 세 격차의 상한과 하한을 거리 선형계획을 기준으로 Lean 4와 Mathlib로 증명했습니다. 비용이 모두 1인 경우, 층 구조 그래프, 알고리즘, 근사 난이도, 통신망, 순환 길이에 대한 결과는 Lean으로 증명하지 않았습니다. Lean과, 따로 만든 검사기 nanoda가 모두 통과시켰습니다. Lean 파일은 Claude Opus 5.6이 썼고, 같은 모델의 다른 세션이 Lean 문장과 논문이 같은 뜻인지 확인했습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 세 격차가 끝없이 커진다는 사실은 Lupini가 2026년 12월에 log* k 차수의 하한으로 먼저 증명했습니다. 로그 상한은 Chekuri, Kamath, Kannan, Viswanath와 Chekuri, Madan, 그리고 Bérczi, Chandrasekaran, Király, Madan이 보였습니다. 이 연구는 세 격차가 커지는 정확한 차수를 정했습니다. 조사한 문헌에서 같은 상한과 하한을 찾지 못했지만, 조사만으로 우선권을 판단할 수는 없습니다. |

**적용 범위와 한계** 세 격차는 거리 선형계획에서 상수배 범위로 구한 점근적 결과입니다. 단말 1,000개의 유향 선형 절단에서 무작위 반올림의 상한 계수는 약 76.73이고 이분법은 10입니다. 하한을 보인 예는 매우 큽니다. 유향 하한은 단위 비용의 층 구조 그래프에서도 성립합니다. 근사비 하한에는 P와 NP가 다르다는 가정과 유일 게임 난이도 결과를 씁니다. 통신망에서 보인 하한은 시간별로 펼친 그래프의 절단으로 얻는 최선의 상한에 적용됩니다. 실제 부호화 이득의 최대 차수, 최단 유향 순환 길이의 제곱근 상한, 유향 저지름 분해의 최적 손실은 여기서 풀지 못했습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Ordered-Cuts-EN-HJ-Yeo.pdf), [Korean](paper/Ordered-Cuts-KO-HJ-Yeo.pdf) |
| Source / 원본 | [diagram.typ](paper/diagram.typ), [figure.typ](paper/figure.typ), [Ordered-Cuts-EN-HJ-Yeo.typ](paper/Ordered-Cuts-EN-HJ-Yeo.typ), [Ordered-Cuts-KO-HJ-Yeo.typ](paper/Ordered-Cuts-KO-HJ-Yeo.typ), [study.typ](paper/study.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Lean proof / Lean 증명 | [lean](lean/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/ordered-cuts), [Korean](https://hyeongjunyeo.vercel.app/math/ordered-cuts) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check.py
```

Keep assertions enabled. The programs use only the Python 3.10+ standard library. See the [check instructions](code/README.md) for expected output and limits.

Python의 검증문을 켠 상태로 실행하세요. Python 3.10 이상이면 별도 패키지 없이 돌아갑니다. 결과를 보는 방법은 [검산 안내](code/README.md)에 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
