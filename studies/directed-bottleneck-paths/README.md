# Deterministic Single-Source Bottleneck Paths in Directed Graphs

**방향 그래프의 단일 출발점 병목 경로를 구하는 결정적 알고리즘**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For each destination, minimize the heaviest arc along a directed path from the source. The algorithm computes the optimal value of every vertex, infinity for unreachable ones, and one tree of optimal paths on the reachable vertices in O(M log^(2/5) M (1+log log M)^2) deterministic time for M = n + m + 2. It works with arbitrary real weights and compares them without inspecting their representation. It processes whole sets under common upper bounds and recovers the values in reverse order.

한 출발점에서 각 도착점까지 가는 경로 중 가장 무거운 간선의 무게를 최소화합니다. 정점 수 n과 간선 수 m에 대해 M = n + m + 2로 두면 모든 정점의 최적값과 도달 가능한 정점의 최적 경로 트리를 O(M log^(2/5) M (1+log log M)^2) 시간에 구합니다. 임의의 실수 가중치를 비교만 하는 결정적 알고리즘입니다. 여러 정점에 공통 상한을 적용해 먼저 처리하고, 역순으로 돌아오며 정확한 값을 복원합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the algorithm and proof. Yeo does not claim credit for the proof. |
| Computer checks | Three Python programs passed four runs in a separate copy. The bounded exhaustive run visited 1,203,384 states and recovered 274,338 histories on ranked three-vertex graphs. New seeds covered 3,200 additional histories, 4,500 stack simulations and 78,403 local group checks on 3,000 graphs. These checks cover separate invariants. They do not benchmark the full algorithm and the proof does not depend on them. |
| Second AI review | Two independent GPT-6.3 Astra readers in Codex saw only the English statement and proof. They checked the hidden offers, reverse recovery, boundary charging, splitting and membership counts, local incidence representation and delayed queues. One found a false reading of a claim about old blocks. The proof uses only a block present immediately before removal, and the text now says so. We also clarified admissions at creation and the reduction for loops and parallel arcs. These two readers did not verify implementation, translation or priority. A further Codex reader (GPT-6.3 Astra) then audited the proof, both language editions and the cited sources, and ran separate checks. It found no counterexample to the theorem and asked for corrections. Claude made the main changes on 30 December 2026. They concern the graph used in the opening explanation of large components, the convention for unreachable vertices, and the list saved for partial returns. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Searches through December 30, 2026 Korean time covered arXiv, Hexagon, Zenodo, GitHub and Lean repositories. For all destinations, the four-author 2018 version of Duan et al. gives a randomized bound with logarithmic exponent 1/2. A December 2026 preprint by Zwick announces a deterministic one and defers its proof. We did not locate an all-destination bound with a smaller exponent in this model among the sources checked. The search does not establish priority. |

**Scope and limits** All directed multigraphs, with no restriction on short cycles. Reversing comparisons gives widest paths. The model permits ordinary operations on logarithmic-size integer words and opaque real registers. The cost includes construction of the integer lookup tables. The bound is asymptotic and does not carry over to sums of edge lengths.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 알고리즘과 증명을 찾았습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 별도 사본에서 파이썬 프로그램 세 개로 네 가지 검사를 통과했습니다. 정점이 세 개인 그래프에 간선 순위를 주고 정해진 범위에서 상태 1,203,384개와 복원 기록 274,338개를 확인했습니다. 새 난수로 실행 기록 3,200건과 중첩 호출 4,500건, 그래프 3,000개의 부분 집합 구성 78,403건을 더 검사했습니다. 각 규칙을 따로 확인한 실험이며 전체 알고리즘의 속도는 측정하지 않았습니다. 증명은 실험에 의존하지 않습니다. |
| 다른 AI의 검토 | Codex에서 GPT-6.3 Astra 검토자 두 명이 영문 명제와 증명만 각각 읽었습니다. 후보값 보류, 역순 복원, 경계 간선별 비용, 분할과 편입 횟수, 국소 간선 정보와 대기열의 삽입 시점을 검산했습니다. 한 검토자가 과거의 모든 블록으로 읽으면 거짓이 되는 문장을 지적했습니다. 증명에 쓰는 범위인 정점 제거 직전의 블록으로 한정했습니다. 객체 생성 때의 편입과 자기 고리 및 평행 간선 처리도 명시했습니다. 두 검토자는 구현, 번역과 선행 여부를 확인하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 증명과 한국어판, 영문판, 인용 문헌을 함께 검토하고 별도 계산도 했습니다. 정리의 반례를 찾지 못했고 고칠 곳을 알려 주었습니다. 2026년 12월 30일에 Claude가 주요 의견을 반영했습니다. 고친 내용은 첫 쪽에서 큰 성분을 설명할 때 쓰는 그래프, 도달할 수 없는 정점의 표시, 부분 반환 때 쓰는 저장 목록입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 한국 시각 2026년 12월 30일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 모든 도착점을 다룬 Duan 등 네 명의 2018년 판은 무작위 알고리즘으로, Zwick의 2026년 12월 심사 전 논문은 결정적 알고리즘으로 로그 지수 1/2을 제시했습니다. Zwick의 논문은 이 결과를 예고하고 증명은 뒤로 미뤘습니다. 확인한 문헌에서는 같은 계산 모형에서 이보다 작은 지수로 모든 도착점을 처리한 결과를 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 짧은 순환이 얼마나 많든 모든 방향 다중 그래프에 적용됩니다. 비교 순서를 뒤집으면 경로의 최소 용량을 최대화할 수도 있습니다. 정수에는 입력 크기의 로그에 비례하는 비트 수의 워드를 쓰고 실수의 내부 표현은 읽지 않습니다. 정수 자료표 제작까지 계산한 점근적 상한입니다. 간선 길이를 더하는 최단 거리 문제에는 이 결론이 바로 적용되지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Directed-Bottleneck-Paths-EN-HJ-Yeo.pdf), [Korean](paper/Directed-Bottleneck-Paths-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Directed-Bottleneck-Paths-EN-HJ-Yeo.typ), [Korean text](paper/Directed-Bottleneck-Paths-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/directed-bottleneck-paths), [Korean](https://hyeongjunyeo.vercel.app/math/directed-bottleneck-paths) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B deferred-test.py all 3
python -B deferred-test.py sample 640173 3200
python -B batch-sim.py 781041 4500
python -B group-test.py 531883 3000
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
