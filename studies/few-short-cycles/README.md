# Directed shortest paths with few short undirected cycles

**짧은 순환이 드문 방향 그래프의 최단 경로**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Take a directed graph with M vertices and arcs together and nonnegative real lengths that may only be added and compared. If the graph without directions has no cycle shorter than a certain bound of order (log M)^(3/5), or only few vertices lie on such cycles, a deterministic algorithm finds all distances from one source in O(M (log M)^(2/5) log log M) time. Random graphs of bounded average degree satisfy the condition with high probability, whatever directions and lengths are chosen.

길이가 음이 아닌 실수이고, 길이는 더하고 비교하기만 할 수 있는 방향 그래프가 있습니다. 정점과 간선의 수를 더해 M이라고 합시다. 방향을 지운 그래프에 (log M)^(3/5) 정도의 어떤 값보다 짧은 순환이 없거나 그런 순환에 놓인 정점이 적으면, 한 점에서 모든 점까지의 거리를 O(M (log M)^(2/5) log log M) 시간에 구합니다. 무작위로 고르는 일은 쓰지 않습니다. 평균 차수가 일정한 무작위 그래프는 방향과 길이를 어떻게 정하든 높은 확률로 이 조건을 만족합니다.

![Figure](figure.svg)

The figure shows a network with one short loop, the three yellow points. Every other loop goes around at least twelve points.

그림은 짧은 순환이 하나뿐인 연결망입니다. 노란 점 세 개가 그 순환입니다. 다른 순환은 모두 점을 열두 개 이상 지납니다.

## Status

| | |
|---|---|
| Found by | The algorithm and its proof: OpenAI GPT-6 family, run in Codex. The corollary on random graphs and the Korean text: Claude Opus 5.6 (Anthropic), run in Claude Code. |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal, ran the AI and publishes the result. The AI found the proof. Yeo does not claim credit for it. |
| Computer checks | Tests only, with small forced parameters. Programs written from the text compared the distances with those of Dijkstra’s algorithm and counted the events that Appendix B bounds, on more than 100,000 random graphs. No count exceeded its bound in the final versions. A separate program ran the queue of Appendix C 1,084 times. The true parameters cannot be run. The tests say nothing about running time. |
| Second AI review | Yes. Two separate sessions of Claude Opus 5.6 read the whole proof, one of them trying to break the time bound. Neither found a wrong step. The second one also checked the corollary. Its requests were met: letters with two meanings were renamed and the size at which the method starts is stated. Both sessions are the same model, so a common oversight is possible. The cited theorem on top trees was not proved again. The second session also compared the Korean text with the English one. It found no wrong condition, and its wording points were met. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Duan and co-authors gave O(m log^(2/3) n) and then about O(m √(log n)) time for all directed graphs, and later papers improved the smaller terms. We found no earlier bound for directed graphs with few short undirected cycles. The search was limited and does not show that the result is new. One paper lists an unverified public draft with a different bound. If that draft is right, ours is the smaller one only for sparse graphs. |

**Scope and limits** The bound needs few short cycles. For graphs with many short cycles it gives nothing new. The algorithm works on every input but does not test the condition. Up to a size of about 2^759369 it is simply Dijkstra’s algorithm, so there is no practical use. For integer lengths better bounds are known.

## 상태

| | |
|---|---|
| 찾은 AI | 알고리즘과 증명은 Codex에서 실행한 OpenAI GPT-6 계열 모델이 찾았습니다. 무작위 그래프에 관한 따름정리와 한국어 원고는 Claude Code에서 실행한 Claude Opus 5.6(Anthropic)이 썼습니다. |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했으며 결과를 공개합니다. 증명은 AI가 찾았습니다. 여형준은 증명을 자기 공로로 내세우지 않습니다. |
| 컴퓨터 검산 | 보조 시험만 했습니다. 원고를 보고 만든 프로그램에서 매개변수를 억지로 작게 잡고, 무작위 그래프 10만 개 이상에서 거리를 데이크스트라 알고리즘과 견주거나 부록 B가 제한하는 사건의 수를 셌습니다. 마지막 판에서 상한을 넘은 수는 없었습니다. 부록 C의 큐는 따로 만든 프로그램으로 1,084번 돌렸습니다. 실제 매개변수로는 돌려 볼 수 없고, 이 시험으로 실행 시간을 알 수는 없습니다. |
| 다른 AI의 검토 | 있음. 따로 연 Claude Opus 5.6 세션 두 개가 증명 전체를 읽었고, 그중 하나는 시간 상한을 깨 보려고 했습니다. 둘 다 틀린 단계를 찾지 못했습니다. 두 번째 세션은 따름정리도 확인했습니다. 두 가지 뜻으로 쓰던 글자를 바꾸고 새 방법이 시작되는 크기를 숫자로 적으라는 지적을 반영했습니다. 두 세션은 같은 모델이라 같은 실수를 함께 놓쳤을 수 있습니다. 인용한 탑 트리 정리는 다시 증명하지 않았습니다. 두 번째 세션은 한국어 원고도 영문과 견주었습니다. 틀린 조건은 찾지 못했고, 헷갈리는 표현을 고치라는 지적을 반영했습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Duan 등은 모든 방향 그래프에서 O(m log^(2/3) n) 시간, 그다음에는 약 O(m √(log n)) 시간의 방법을 냈고, 뒤의 논문들이 작은 항을 줄였습니다. 짧은 순환이 드문 방향 그래프에 대한 앞선 상한은 찾지 못했습니다. 찾아본 범위가 좁아서 새 결과라고 말할 수는 없습니다. 한 논문은 다른 꼴의 상한을 주장하는, 검증되지 않은 공개 초안도 소개합니다. 그 초안이 맞다면 우리 상한이 더 작은 것은 희소한 그래프에서뿐입니다. |

**적용 범위와 한계** 짧은 순환이 드물어야 합니다. 짧은 순환이 많은 그래프에서는 새로 얻는 것이 없습니다. 알고리즘은 모든 입력에서 옳은 답을 내지만 조건을 검사하지는 않습니다. 크기가 약 2^759369이 될 때까지는 데이크스트라 알고리즘과 똑같아서 실제로는 쓸모가 없습니다. 길이가 정수이면 더 좋은 방법이 알려져 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Shortest-Paths-Few-Short-Cycles-EN-HJ-Yeo.pdf), [Korean](paper/Shortest-Paths-Few-Short-Cycles-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Shortest-Paths-Few-Short-Cycles-EN-HJ-Yeo.md), [Korean text](paper/Shortest-Paths-Few-Short-Cycles-KO-HJ-Yeo.md), [make.mjs](paper/make.mjs) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/few-short-cycles), [Korean](https://hyeongjunyeo.vercel.app/math/few-short-cycles) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
```

The proof is in the paper. The programs only test the rules with small parameters.

증명은 논문에 있습니다. 프로그램은 작은 매개변수로 규칙만 시험합니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
