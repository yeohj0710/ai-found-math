# Steiner Hopsets on Unweighted Graphs with a Prescribed Number of Hops

**이동 횟수에 따른 무가중 그래프의 지름길 수**

HyeongJun Yeo, College of Pharmacy, Yonsei University

There are connected unweighted graphs of maximum degree three where even arbitrary auxiliary hubs and real prices require n^(2−o(1)) entries for exact two-hop distances. On the same family the optimal edge count for any fixed hop limit k ≥ 2 is n^(1+1/ceil(k/2)+o(1)). The upper bound uses only original vertices and is exact for all pairs. The lower bound permits additive error up to 1/4 for half the designated pairs, with no underestimation on any designated pair.

한 정점에 간선이 세 개 이하로 붙고 모든 간선의 길이가 1인 연결 그래프에서도 가상의 경유지와 임의의 실수 비용으로 두 번 안에 정확한 거리를 재현하려면 n^(2−o(1))개 항목이 필요할 수 있습니다. 같은 그래프족에서 허용 횟수 k ≥ 2를 고정하면 필요한 간선 수는 n^(1+1/ceil(k/2)+o(1))입니다. 원래 정점만으로 모든 쌍의 정확한 거리를 보존해 상한을 달성합니다. 하한은 지정한 모든 쌍의 거리를 줄이지 않고 그중 절반 이상에 대해서만 오차를 1/4 이하로 제한해도 성립합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the construction and proof. Yeo does not claim credit for the proof. |
| Computer checks | The four Python checks passed in a separate copy. They covered all 65,536 relations of a four-by-four instance, five unit-length graphs, 884,306 folded trace cases, 729 integer tables with signed price choices and 288 signed networks. In a negative control, repeating the ordering instead of reversing it can require an additional run. The proof is independent of the tests. |
| Second AI review | Two new Codex readers using GPT-6.3 Astra independently attacked the complete English statement and proof. They checked all prefix thresholds, conditional independence, the forced maximum in each class, signed bounded-hop prices, degree deletion, folded traversals, partial matching paths and exact size. Their comments led to explicit quantification over all coordinates and the constant cost of travel inside the state clusters. They did not check translation, implementation or priority. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern a missing condition in the cover summary, two bounds stated as equalities in Korean, and the credit for the reverse sweep. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Searches through December 30, 2026 Korean time included arXiv, Hexagon, Zenodo, GitHub and Lean repositories. They located lower bounds for vertex labels on sparse graphs, arbitrary hubs on product metrics, ordinary exact hopsets and Steiner hopsets with small edge budgets. They did not locate the same simultaneous tradeoff with matching exponents on an unweighted graph family. This search does not establish priority. |

**Scope and limits** The same graph at each sufficiently large n works for every integer k ≥ 2. The uniform loss in both directions is at most a factor 2^O(√(log n log log n)). The lower bound counts all network edges, including original ones if present. At fixed k, the exponent also holds for added edges in exact Steiner hopsets. The upper bound is for these graphs. The theorem gives no running-time lower bound for general single-source shortest paths.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 그래프를 구성하고 정리를 증명했습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 별도 사본에서 파이썬 검사 네 개가 통과했습니다. 양쪽 원소가 네 개씩인 두 집합 사이의 관계 65,536개 전부와 단위 길이 그래프 다섯 개, 전이 사례 884,306개, 음수 비용을 포함한 정수 거리표 729개와 네트워크 288개를 검사했습니다. 좌표를 두 번 같은 순서로 갱신하면 구간이 하나 더 필요한 예도 확인했습니다. 증명은 실험에 의존하지 않습니다. |
| 다른 AI의 검토 | GPT-6.3 Astra를 쓴 새 Codex 검토자 두 명이 영문 명제와 증명만 따로 읽고 반례와 오류를 찾았습니다. 접두부별 기준, 조건부 독립성, 각 묶음의 최댓값으로 정해지는 증가량, 음수 비용과 이동 제한, 큰 차수 정점의 제거, 층을 접었을 때의 경로와 짝 경로 일부, 정점 수 조정을 각각 검산했습니다. 모든 좌표에 조건을 적용한다는 점과 상태 블록 안의 고정 비용을 명시했습니다. 두 검토자는 번역, 구현과 선행 여부를 확인하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 표지 요약에 빠진 조건, 한국어판에서 등식으로 잘못 쓴 상한 두 개, 역순 훑기의 출처입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 한국 시각 2026년 12월 30일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 희소 그래프의 정점 라벨, 곱 거리 공간의 임의 경유지, 정확한 지름길 집합과 간선 수를 작게 제한한 슈타이너 지름길 집합에 대한 하한을 확인했습니다. 한 무가중 그래프족에서 모든 이동 횟수에 대해 이번과 같은 지수의 상한과 하한을 함께 주는 결과는 조사한 범위에서 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 충분히 큰 각 n에서 같은 그래프가 모든 정수 k ≥ 2에 쓰입니다. 두 방향의 오차는 최대 2^O(√(log n log log n))배입니다. 하한은 원래 간선이 있으면 이를 포함한 전체 간선 수를 셉니다. k를 고정하면 정확한 슈타이너 지름길 집합에서 추가 간선만 세어도 지수가 같습니다. 상한은 여기서 만든 그래프에 적용됩니다. 일반 단일 출발점 최단 거리 알고리즘에 대한 시간 하한은 얻지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Folded-Hopsets-EN-HJ-Yeo.pdf), [Korean](paper/Folded-Hopsets-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Folded-Hopsets-EN-HJ-Yeo.typ), [Korean text](paper/Folded-Hopsets-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/folded-hopsets), [Korean](https://hyeongjunyeo.vercel.app/math/folded-hopsets) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B prefix_class_check.py
python -B prefix_graph_check.py
python -B fold_trace_check.py
python -B fold_price_check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
