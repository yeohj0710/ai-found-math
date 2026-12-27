# Directed girth when a minimum feedback vertex set contains a cycle

**최소 피드백 정점 집합 안에 순환이 있을 때 최단 유향 순환의 길이**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For sufficiently large n, the largest girth among n-vertex digraphs in which a minimum feedback vertex set contains a cycle has order Θ(√(n log log(n+2))). The lower bound holds even when the unique shortest cycle has the unique minimum set as its vertex set. Every digraph requiring more than two acyclic color classes has girth O(√(n log log(n+2))). When the minimum size equals the girth g, requiring the set to induce an acyclic graph can cost Θ(n/g) extra vertices in the range stated in the paper.

충분히 큰 n에 대해 정점이 n개이고 최소 피드백 정점 집합 중 하나가 순환을 포함하는 유향 그래프에서 최단 순환 길이의 최댓값은 Θ(√(n log log(n+2)))입니다. 유일한 최단 순환의 정점들이 유일한 최소 집합을 이루어도 같은 하한을 얻습니다. 두 비순환 집합으로 나눌 수 없는 그래프의 최단 순환 길이는 O(√(n log log(n+2)))입니다. 최소 크기가 최단 순환 길이 g와 같을 때 논문에 명시한 범위에서 비순환 조건에 필요한 추가 정점 수는 최악의 경우 Θ(n/g)입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Extremal theorem, simultaneous ordered cut bound and exchange estimates |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | The proofs are independent of the checks. The Python script tests 9,720 translations, 7,976 stage inequalities, 55,455 vertex subsets in a small example and 341 choices of the first distance level on 4,096 vertices. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived Theorems 1 to 3, the corollary and Lemmas 4 and 5 by hand from the English text and found no gap. GPT-6 readers in Codex had checked the parts and the assembled proof. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | In part. The first sentence of Theorem 1, the order g² / ln ln g of the smallest digraph, is proved in Lean 4 with Mathlib, lower and upper bound. The additions to Theorem 1 (strong connection, uniqueness, every minimum set) and Theorems 2 and 3 are not. The Lean kernel and the separate checker nanoda accept the proof. The Lean files were written by Claude Opus 5.6, and a second session of the same model checked that the statements match the paper. |
| Human expert review | None yet. |
| Prior work | Keevash, Li, Mohar and Reed (2013) proved the lower order √n and the upper bound √(3n log₂ n log₂ log₂ n) for digraphs that need more than two acyclic classes. Mohar conjectured that √n is the right order. This study improves the upper bound to O(√(n log log n)) and settles the order for the weaker condition on a minimum feedback vertex set. The search found no earlier result of this kind. It does not establish priority. |

**Scope and limits** The bounds are asymptotic with absolute constants. The examples are very large and admit two acyclic color classes. The square-root girth question for digraphs requiring a third color remains open here. A later study in this repository, [directed-network-decomposition](../directed-network-decomposition/README.md), proves the square-root bound. For minimum size kg the exchange bounds differ by a double logarithm in k where their ranges overlap. The unrestricted directed low-diameter decomposition loss is unresolved.

## 상태

| | |
|---|---|
| 결과의 종류 | 최단 순환 길이의 극값 정리, 부분집합별 절단 하한과 정점 교환 비용 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. Python으로 평행이동 9,720건과 단계별 부등식 7,976건을 검사했습니다. 작은 예에서 정점 부분집합 55,455개를 열거했고 정점 4,096개인 예에서 첫 층을 고르는 341가지 경우를 확인했습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 정리 1부터 3까지와 따름정리, 보조정리 4와 5를 다시 유도했고 빈틈을 찾지 못했습니다. 앞서 Codex의 GPT-6 검토자들이 각 부분과 합친 증명을 확인했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 일부를 증명했습니다. 정리 1의 첫 문장, 곧 가장 작은 유향 그래프의 정점 수가 g²/ln ln g에 비례한다는 것을 상한과 하한 모두 Lean 4와 Mathlib로 증명했습니다. 정리 1의 나머지 내용(강한 연결, 유일성, 모든 최소 집합이 순환을 포함하는 경우)과 정리 2, 3은 Lean으로 증명하지 않았습니다. Lean과, 따로 만든 검사기 nanoda가 모두 통과시켰습니다. Lean 파일은 Claude Opus 5.6이 썼고, 같은 모델의 다른 세션이 Lean 문장과 논문이 같은 뜻인지 확인했습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 순환 없는 두 무리로 나눌 수 없는 유향 그래프에 대해 Keevash, Li, Mohar, Reed(2013)가 하한 차수 √n과 상한 √(3n log₂n log₂log₂n)을 증명했습니다. Mohar는 √n이 맞는 차수라고 추측했습니다. 이 연구는 상한을 O(√(n log log n))으로 낮추고, 최소 피드백 정점 집합에 관한 더 약한 조건에서는 차수를 확정했습니다. 조사한 문헌에서 같은 결과를 찾지 못했지만, 조사만으로 우선권을 판단할 수는 없습니다. |

**적용 범위와 한계** 절대상수를 허용한 점근적 결과입니다. 하한을 보이는 그래프는 매우 크고 정점을 두 비순환 집합으로 나눌 수 있습니다. 세 번째 색이 필요한 그래프에 대한 제곱근 상한은 이 연구에서 풀지 못했습니다. 이 저장소의 뒤이은 연구 [directed-network-decomposition](../directed-network-decomposition/README.md)이 제곱근 상한을 증명합니다. 최소 크기가 kg일 때 일반적인 교환 비용의 상한과 하한은 두 범위가 겹치는 곳에서 k의 이중로그 인자만큼 차이가 납니다. 일반 유향 저지름 분해의 최적 손실도 풀지 못했습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Cyclic-Feedback-EN-HJ-Yeo.pdf), [Korean](paper/Cyclic-Feedback-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Cyclic-Feedback-EN-HJ-Yeo.typ](paper/Cyclic-Feedback-EN-HJ-Yeo.typ), [Cyclic-Feedback-KO-HJ-Yeo.typ](paper/Cyclic-Feedback-KO-HJ-Yeo.typ), [diagram.typ](paper/diagram.typ), [figure.typ](paper/figure.typ), [study.typ](paper/study.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Lean proof / Lean 증명 | [lean](lean/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/cyclic-feedback), [Korean](https://hyeongjunyeo.vercel.app/math/cyclic-feedback) |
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
