# Deterministic near-linear construction of directed low-diameter decompositions

**유향 그래프의 저지름 분해를 위한 결정론적 준선형 시간 알고리즘**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For n vertices and m arcs, a deterministic algorithm constructs a distribution of deletion sets in O((m+n) log³(2n)) operations. Every remaining strong component has weak diameter at most D. Each arc is deleted with probability at most its length divided by D times O(log n log log n). The construction removes the polynomial dependence on D in the earlier deterministic time bound.

점 n개와 화살표 m개가 있는 그래프에서 어떤 화살표를 지울지 여러 가지 안을 만듭니다. 어느 안을 골라도 서로 오갈 수 있는 두 점은 원래 그래프에서 양쪽 거리가 모두 D 이하입니다. 같은 안이 여러 번 나올 수 있는 목록에서 번호를 같은 확률로 뽑으면 각 화살표를 지울 확률은 길이를 D로 나눈 값에 O(log n log log n)을 곱한 값 이하입니다. 모든 안을 준비하는 데 O((m+n) log³(2n))번의 연산이 들고, 이전 결정론적 시간 상한에 곱해지던 D²이 사라집니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI found the proof. Yeo does not claim credit for it. |
| Computer checks | The proof is independent of code. A Python checker tested 1,073 inputs including 729 exhaustive three-class cases. It compared all 226,790 indexed outcomes with direct routing and checked strong components, probabilities and shifted-time inequalities. It does not measure the time bound. |
| Second AI review | Two fresh Codex readers, GPT-6.2 Sol and GPT-6.2 Astra, independently saw only the English statement and proof. Both rederived the price recurrence, distance and probability bounds, and running time. They suggested clarifying retained intervals and the scope of the neighborhood bound. Neither found a mathematical defect. They did not check the code, Korean translation or priority. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the statement that indices, not distinct sets, are uniform, the comparison with earlier work at unit lengths, and three implementation details. The corrected text has not had another independent review. |
| Lean proof | No Lean proof. |
| Human expert review | None yet. |
| Novelty | Bringmann, Fischer, Haeupler and Latypov (ICALP 2025, Theorems 8 and 9) gave deterministic time Õ(mD²) and a sampler with near-linear expected time, for simple directed graphs with unit lengths and integer D ≥ 1. Work on padded decompositions and path covers gave deterministic shortest-path algorithms. Searches of arXiv, Hexagon, Zenodo, GitHub and Lean-related results found no equivalent near-linear deterministic LDD construction. Priority is unconfirmed. |

**Scope and limits** Distances are measured in the input graph. The extra log log n in the loss remains open. For arbitrary nonnegative lengths the lists share data, with time proportional to one plus the requested output size. With unit lengths one can write all lists separately in near-linear time. The constants are large and no practical speedup has been measured.

## 상태

| | |
|---|---|
| 찾은 AI | GPT-6.3 Astra(OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 찾았습니다. 여형준은 증명을 자기 공로로 내세우지 않습니다. |
| 컴퓨터 검산 | 증명은 코드에 의존하지 않습니다. Python으로 그래프 1,073개를 검사했습니다. 그중 729개는 세 묶음 사이에 정한 세 가지 간선 상태를 모두 조합한 예입니다. 번호를 붙인 결과 226,790개를 직접 계산한 값과 비교하고 강연결 성분, 삭제 확률, 시각을 옮긴 부등식을 확인했습니다. 실행 시간은 검증 코드로 측정하지 않았습니다. |
| 다른 AI의 검토 | 독립된 Codex 검토자 GPT-6.2 Sol과 GPT-6.2 Astra가 각각 영어 정리와 증명만 읽었습니다. 가중치 계산, 거리와 확률 상한, 실행 시간을 다시 따졌습니다. 구간을 저장하는 시점과 이웃에 대한 보장이 적용되는 범위를 더 명확히 쓰라고 제안했습니다. 두 검토자 모두 수학적 오류를 찾지 못했습니다. 코드, 한국어 번역, 선행 연구 여부는 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 서로 다른 집합이 아니라 번호를 균등하게 뽑는다는 점, 길이 1인 경우로 한정한 기존 결과와의 비교, 구현에 관한 세 가지 설명입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | Lean으로 확인하지 않았습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Bringmann, Fischer, Haeupler, Latypov의 ICALP 2025 논문 정리 8과 9는 결정론적 시간 상한 Õ(mD²)과 난수를 써서 한 번 뽑는 준선형 시간 알고리즘을 제시했습니다. 이후 구역을 겹치거나 경로를 덮는 방법으로 결정론적 최단 경로 알고리즘도 나왔습니다. arXiv, Hexagon, Zenodo, GitHub와 Lean 관련 자료를 검색했지만 같은 분해 결과는 찾지 못했습니다. 빠진 문헌이 있을 수 있습니다. |

**적용 범위와 한계** 거리 기준은 화살표를 지우기 전 그래프입니다. 삭제 확률에서 log log n까지 없앨 수 있는지는 모릅니다. 길이가 제각각이면 여러 삭제 목록이 자료를 공유합니다. 원하는 목록 하나는 그 길이에 상수 시간을 더한 만큼이면 읽을 수 있습니다. 길이가 모두 1이면 목록을 전부 따로 써도 준선형 시간 안에 끝납니다. 상수가 크고 실제 속도는 측정하지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Deterministic-Directed-LDD-EN-HJ-Yeo.pdf), [Korean](paper/Deterministic-Directed-LDD-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Deterministic-Directed-LDD-EN-HJ-Yeo.typ), [Korean text](paper/Deterministic-Directed-LDD-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/deterministic-directed-ldd), [Korean](https://hyeongjunyeo.vercel.app/math/deterministic-directed-ldd) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py --suite all
python -B check.py --suite sampled --seed 761009 --cases 257
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
