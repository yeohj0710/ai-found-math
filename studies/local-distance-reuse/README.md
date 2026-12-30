# The Cost of Reusing Local Distances in Ordered Shortest-Path Recursion

**거리순 최단 경로 재귀에서 임시 거리값을 재사용하는 비용**

HyeongJun Yeo, College of Pharmacy, Yonsei University

In an ordered shortest-path recursion, write C for real comparisons and A for additions. On sparse directed graphs, (C + n)(A + n) = Ω(n² log n) under the one-register search rule, even with unlimited reuse and the true tree and distances supplied. The product is tight on the constructed family. With prices represented by up to (log n)^{o(1)} earlier registers, a test against short competing walks still rules out any fixed reduction of the exponent 1/2.

거리순으로 나누는 최단 경로 재귀에서 실수 비교 횟수를 C, 덧셈 횟수를 A라고 합시다. 한 칸 규칙을 쓰면 최단 경로 트리와 실제 거리를 미리 알려 주고 계산한 값을 몇 번이든 다시 써도 희소 방향 그래프에서 (C + n)(A + n) = Ω(n² log n)입니다. 구성한 입력족에서 이 하한과 같은 차수를 달성합니다. 임시 거리를 레지스터 (log n)^{o(1)}개 이하의 합으로 나타내는 경우에도 짧은 경로보다 비싼 후보를 걸러 내면 로그의 지수 1/2을 고정된 폭만큼 낮출 수 없습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the constructions and proofs. Yeo does not claim credit for the proofs. |
| Computer checks | Five Python checks reran from a separate copy. They covered 88 path-region graphs with 286,570 boundary tests, 820 interval packings, 84 upper-bound hierarchies, 1,918 grid shortest paths by dynamic programming, and 4,368 priced paths in 20 explicit layered regions. They also exhibit a collision without the divisibility condition. Neither proof relies on these checks. |
| Second AI review | Two fresh Codex reviewers, inheriting the GPT-6.3 Astra session model, separately read only the English statements and proofs. They checked early stops, packing, isolation, the matching construction and the tag argument. Both identified the need to exclude sorted advice and to test full arrivals. These points are explicit in Section 1. They found no error under that reading. They did not review the Korean text, code, priority or correspondence with specific implementations. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the parameter limits in the abstract, the difference between the prefix test and the endpoint test, and several smaller precisions. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Searches through December 29, 2026 included arXiv, Hexagon, Zenodo, GitHub and Lean repositories. The earlier ordered-recursion bound counts repeats by call. The present bounds use distinct numerical information and allow short branches to stop. The search located no equivalent bound under these rules and does not establish priority. |

**Scope and limits** For fixed 0 < ε < 1 use 2 ≤ k ≤ R ≤ n^(1−ε). Ordered children must receive all vertices on directed k-vertex paths in the returned tree unless a base gives the distance order. Each ordinary call supplies prices for k vertices per reachable component with an active direct entry, or pays the separate cost in Section 1. The several-register rule tests full arrival prices even for relative representations. The bound does not cover all algorithms for the distance vector alone.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 그래프를 구성하고 정리를 증명한 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 사본에서 파이썬 검사 5개를 다시 실행했습니다. 경로 구역을 붙인 그래프 88개에서 경계 조건 286,570건을 확인했고, 구간 선택 820건과 상한을 달성하는 호출 구조 84개도 검사했습니다. 격자 최단 경로 1,918개를 동적 계획법으로 확인하고, 층별 구역을 직접 만든 예 20개에서 경로 4,368개의 비용을 검증했습니다. 배수 조건을 빼면 생기는 반례도 확인했습니다. 증명은 이 계산에 의존하지 않습니다. |
| 다른 AI의 검토 | GPT-6.3 Astra 세션과 같은 모델을 물려받은 별도의 Codex 검토자 둘이 영문 명제와 증명만 읽고 각각 검토했습니다. 잎이 먼저 멈추는 경우, 구간 선택, 구역 분리, 같은 차수의 구성법과 표시 간선 논증을 확인했습니다. 두 검토자 모두 정렬된 목록을 무료로 주지 않는다는 점과 전체 도착값을 검사한다는 점을 명시하도록 지적했습니다. 1절에 반영했고, 이 해석에서 증명 오류를 찾지 못했습니다. 국문판, 코드, 선행 여부와 특정 구현에 대한 적용은 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 요약에 빠진 매개변수 제한, 경로 중간 검사와 끝점 검사의 차이, 그 밖의 작은 표현입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 2026년 12월 29일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 확인했습니다. 앞선 거리순 재귀 하한은 호출별로 같은 방문을 다시 셉니다. 이번 하한은 서로 다른 계산값을 세며 짧은 곁가지도 먼저 빠질 수 있습니다. 조사한 범위에서 같은 조건의 하한을 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 고정한 0 < ε < 1에 대해 2 ≤ k ≤ R ≤ n^(1−ε)입니다. 기저 호출에서 순서를 밝히거나 반환한 트리의 정점 k개짜리 방향 경로 위에 있는 정점들을 거리순으로 자식에게 넘겨야 합니다. 일반 호출은 활성 입구가 있는 도달 그래프의 연결 성분마다 정점 k개의 값을 확보하거나 1절의 비용을 따로 냅니다. 여러 칸 규칙은 입구 뒤의 길이만 보관해도 입구까지 포함한 전체 도착값을 비교합니다. 최종 거리만 구하는 모든 알고리즘의 하한은 아닙니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Local-Distance-Reuse-EN-HJ-Yeo.pdf), [Korean](paper/Local-Distance-Reuse-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Local-Distance-Reuse-EN-HJ-Yeo.typ), [Korean text](paper/Local-Distance-Reuse-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/local-distance-reuse), [Korean](https://hyeongjunyeo.vercel.app/math/local-distance-reuse) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B hierarchy_check.py
python -B packing_check.py
python -B probe_check.py
python -B region_check.py
python -B tag_check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
