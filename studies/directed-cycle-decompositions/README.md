# Reducing directed low-diameter decompositions to two Hamiltonian cycles

**방향 그래프의 저지름 분해 문제를 두 해밀턴 순환으로 환원하는 방법**

HyeongJun Yeo, College of Pharmacy, Yonsei University

The general O(log n) question is equivalent to a uniform deletion bound over all the special pairs of Hamiltonian cycles in Section 2. For every sufficiently large integer r, every such pair on 4r³ vertices with unit lengths must admit deletion of at most C r² log r arcs for a single constant C, leaving components of weak diameter at most r in the original distances. The paper proves the equivalence and leaves that bound open. Separately, a direct order construction gives logarithmic loss on products of asymmetric cycles with a symmetric metric.

일반 그래프에서 O(log n) 손실을 얻는 문제를 2절의 조건에 맞는 모든 해밀턴 순환 쌍에서 삭제 수를 제한하는 문제로 환원했습니다. 충분히 큰 모든 정수 r에 대해 정점이 4r³개이고 간선 길이가 1인 해당 순환 쌍 모두에 같은 상수 C를 써서 C r² log r개 이하의 간선을 지우고 약한 지름을 r 이하로 만들어야 합니다. 두 문제의 동치를 증명했고 이 삭제 수 상한은 미해결입니다. 별도로, 비대칭 순환과 대칭 거리 공간의 곱에서 로그 손실을 얻는 순서를 직접 구성했습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Equivalence of two problems and a logarithmic bound for products of cycles |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | The proofs are independent of computation. Python checked 1,968 deletion projections, 6,044 array damage cases, 36 small layered examples and 985 weighted cycles. The layered tests use small parameters and do not implement the asymptotic size bound. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived Theorems 1 and 2, the lower bound and the corollary from the English text and found no gap. Small brute-force tests agreed. GPT-6 readers in Codex had checked the separate steps. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | No priority claim. The reduction specifies one radius per size, two lists determined by an involution and a uniform bound on the number of deletions. The earlier zero-one embedding of Salmasi, Sidiropoulos and Sridhar combined with Theorem 2 already suffices for logarithmic loss on products of cycles. Section 10 constructs the orders directly and guarantees separation weight at least half the roundtrip distance. This is a joint bound on the two directions. |

**Scope and limits** Distances are measured before deletion. The reduction allows nonnegative real lengths and preserves any improvement to o(log n log log n). It does not prove an improved bound on the test graphs or an efficient algorithm. The product result also allows one-vertex gluings of cycles and links, subspaces with the restricted distance and bounded distortion as specified in Section 9.

## 상태

| | |
|---|---|
| 결과의 종류 | 두 문제의 동치 증명과 순환 곱의 로그 손실 상한 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 파이썬으로 삭제 집합을 옮긴 사례 1,968개, 격자 손상 6,044개, 작은 층별 그래프 36개와 가중 순환 985개를 확인했습니다. 층별 검사에는 이론상 크기 상한보다 작은 별도의 매개변수를 썼습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 정리 1과 2, 하한, 따름정리를 다시 유도했고 빈틈을 찾지 못했습니다. 작은 사례를 모두 따져 본 결과도 맞았습니다. 앞서 Codex의 GPT-6 검토자들이 단계별로 확인했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 최초라고 주장하지 않습니다. 환원은 각 크기에서 반지름 하나를 쓰고 인덱스의 짝으로 정해지는 모든 두 순환에 같은 삭제 수 상한을 요구합니다. 순환의 곱에서 로그 손실을 얻는 데는 Salmasi, Sidiropoulos, Sridhar의 기존 결과와 정리 2만으로도 충분합니다. 10절은 순서를 직접 구성하고 두 점을 구분하는 가중치가 왕복 거리의 절반 이상임을 증명합니다. 이 하한은 두 방향을 합친 값에 적용됩니다. |

**적용 범위와 한계** 거리는 간선을 지우기 전에 잽니다. 길이가 0 이상인 실수여도 환원이 성립하며 o(log n log log n)으로의 개선도 보존합니다. 환원한 그래프에서 더 나은 삭제 수 상한이나 효율적인 알고리즘을 얻지는 못했습니다. 곱에 대한 정리는 한 정점에서 붙인 순환과 양방향 간선, 원래 거리를 유지한 부분 공간, 9절의 조건으로 왜곡이 제한된 경우에도 적용됩니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Directed-Cycle-Decompositions-EN-HJ-Yeo.pdf), [Korean](paper/Directed-Cycle-Decompositions-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Directed-Cycle-Decompositions-EN-HJ-Yeo.typ](paper/Directed-Cycle-Decompositions-EN-HJ-Yeo.typ), [Directed-Cycle-Decompositions-KO-HJ-Yeo.typ](paper/Directed-Cycle-Decompositions-KO-HJ-Yeo.typ), [pairing.typ](paper/pairing.typ), [references.typ](paper/references.typ), [typeset.typ](paper/typeset.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/directed-cycle-decompositions), [Korean](https://hyeongjunyeo.vercel.app/math/directed-cycle-decompositions) |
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
