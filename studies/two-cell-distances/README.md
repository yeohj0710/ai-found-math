# Two-Cell Decoding of Exact Distances in Sparse Graphs

**두 저장값으로 복원하는 희소 그래프의 정확한 거리**

HyeongJun Yeo, College of Pharmacy, Yonsei University

There are connected graphs of maximum degree eight on which exact recovery from any two stored real values requires n² / 2^O(√log n) cells. Storage is unrestricted and the decoder may select any smooth function from a fixed countable family. For every fixed 0 < τ < 1, polynomially bounded integer lengths still force n^(2−τ) cells under polynomially many bounded-degree algebraic tests per request. A related directed construction rules out any fixed saving in the exponent 1/2 for the ordered searches in Section 5.

한 정점에 붙은 간선이 8개 이하인 연결 그래프에서도 두 값을 골라 거리를 정확히 복원하려면 실수 칸이 n² / 2^O(√log n)개 필요할 수 있습니다. 값을 저장하는 방법은 자유롭고, 복원할 때는 미리 정한 가산 개의 매끄러운 함수 중 하나를 고릅니다. 길이를 다항식 크기 이내의 정수로 제한해도 질의마다 개수가 다항식 이하이고 차수가 유계인 대수 조건을 쓰면 임의로 고정한 0 < τ < 1에 대해 n^(2−τ)칸이 필요합니다. 방향 그래프에서는 5절의 탐색 조건을 지키면 로그의 지수 1/2을 일정한 폭만큼 낮출 수 없습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the constructions and proofs. Yeo does not claim credit for the proofs. |
| Computer checks | All four Python scripts passed from a separate copy. Checks include 780 terminal routes, 41,243 multigraph instances, 745,348 arrivals in five directed regions, 11,377 sum patterns, 1,200 signed patterns and a grid of 15,625 parameter triples. The proofs are independent of these tests. |
| Second AI review | Two fresh Codex readers using GPT-6.3 Astra independently checked the original English statements and proofs of Theorems 1 and 2. Both required explicit scope and a justification that replacing a prefix preserves the arc limit. Strict gaps force the same port and only forward steps, so the hop count is unchanged. Two further fresh readers using the same model checked Theorem 3, the uniform polynomial argument and the corrected prefix step. They required explicit quantifiers for the menu and exactly three nonzero coordinates. Their view omitted part of the previous directed proof. No check of translation, implementation or priority by these readers. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the limits on the menu in the abstract, the full-row condition for several equations, the use of actual distances at a cut, and misplaced subscripts. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | The search through December 30, 2026 Korean time included arXiv, Hexagon, Zenodo, GitHub and Lean repositories. It located work on vertex hubs in sparse graphs, Steiner hubs for product metrics and bounds on pivot distance oracles. It did not locate this two-cell bound with arbitrary storage on bounded-degree graphs. Search results are incomplete and do not establish priority. |

**Scope and limits** Each graph and the unmarked lengths may be known when the decoders are fixed, before the marked lengths are chosen. Arbitrary choices of addresses and branches are free. This counts real entries, including entries in exact two-hop labeling with arbitrary Steiner hubs. It gives no bit bound for unrestricted decoding. The search lower bound requires passage along long tree paths, ordered disjoint children and either locally competitive prices or specified payments. It leaves unrestricted single-source shortest paths open.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 그래프를 구성하고 정리를 증명한 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 별도 사본에서 파이썬 검사 네 개가 통과했습니다. 경로 780개, 다중 그래프 사례 41,243개, 방향 그래프의 다섯 구역에서 도착값 745,348개, 덧셈 조합 11,377개, 부호를 바꾼 조합 1,200개와 매개변수 세 개의 조합 15,625개를 확인했습니다. 증명은 이 검사에 의존하지 않습니다. |
| 다른 AI의 검토 | GPT-6.3 Astra를 쓴 새 Codex 검토자 두 명이 정리 1과 2의 영문 명제와 증명만 각각 읽고 검토했습니다. 두 명 모두 적용 조건과 경로 앞부분을 바꾸어도 간선 수 한도가 유지되는 이유를 명시하도록 지적했습니다. 비용 차이 때문에 같은 입구에서 순방향으로만 가야 하므로 간선 수가 같습니다. 같은 모델의 다른 두 검토자가 정리 3, 다항식 차수 상한 및 고친 경로 논증을 확인했습니다. 이들은 함수 목록의 선택 시점과 0이 아닌 좌표가 정확히 세 개라는 조건을 분명히 하도록 지적했습니다. 뒤의 두 검토자에게는 앞선 방향 그래프 증명의 중간 일부가 보이지 않았습니다. 검토자들은 번역과 구현, 선행 여부를 확인하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 요약에 빠진 다항식 목록의 제한, 여러 방정식을 풀 때의 조건, 경계에서 실제 거리를 쓴다는 점, 잘못 조판한 첨자입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 한국 시각 2026년 12월 30일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 희소 그래프의 정점 경유지, 곱 거리 공간의 외부 경유지, 기준점을 쓰는 거리 자료구조에 관한 연구를 확인했습니다. 차수가 유계인 그래프에서 저장 방법을 제한하지 않고 두 칸을 쓰는 이번 하한과 같은 결과는 조사한 범위에서 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 그래프 구조와 표시하지 않은 길이를 알고 복원 함수를 정해도 됩니다. 표시한 길이를 고르기 전에는 복원 함수족을 확정해야 합니다. 칸이나 분기를 선택하는 비용은 세지 않습니다. 그래프 밖의 경유지를 허용하는 정확한 2홉 거리 라벨링에도 적용되는 실수 항목 수의 하한입니다. 임의의 복원 방식에 필요한 비트 수는 다루지 않습니다. 탐색 시간 하한에는 긴 트리 경로의 정점을 거리순으로 분리된 자식 호출에 넘기고 임시 거리 조건을 만족하거나 정해진 비용을 내야 한다는 가정이 있습니다. 일반적인 단일 출발점 최단 거리 문제는 열려 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Two-Cell-Distances-EN-HJ-Yeo.pdf), [Korean](paper/Two-Cell-Distances-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Two-Cell-Distances-EN-HJ-Yeo.typ), [Korean text](paper/Two-Cell-Distances-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/two-cell-distances), [Korean](https://hyeongjunyeo.vercel.app/math/two-cell-distances) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B entry_grid_check.py
python -B finite_pattern_check.py
python -B grid_pair_check.py
python -B pair_graph_check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
