# A Square-Root Log Barrier for Ordered Shortest-Path Recursion

**거리순으로 나누는 최단 경로 재귀의 시간 하한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For ordered shortest-path recursion, let C count real comparisons, M count returned vertex occurrences and L = log₂ n. On bounded-degree digraphs with overlapping triangles, (C + n)M = Ω(n²L), and charging for returns or for the specified fresh connected searches forces Ω(n√L) time even when searches merge. The product bound is tight on a supplied shortest-path tree, where explicitly building the hierarchy at threshold k takes Θ(n(√L + L/k)) time in the worst case. Applications to four algorithms assume the return guarantees in the cited papers.

거리순으로 나누는 최단 경로 재귀에서 실수 비교 횟수를 C, 모든 호출이 돌려준 정점 수의 합을 M, log₂ n을 L이라 합시다. 차수가 작고 삼각형이 겹치는 희소 유향 그래프에서도 (C + n)M = Ω(n²L)입니다. 돌려준 정점이나 명시한 새 탐색에 비례해 시간을 쓰면 탐색을 합쳐도 Ω(n√L) 시간이 듭니다. 최단 경로 트리가 주어지면 곱의 하한과 같은 차수를 얻을 수 있고, 한도 k에서 재귀 구조를 직접 만드는 데 최악의 경우 Θ(n(√L + L/k)) 시간이 듭니다. 네 알고리즘에 적용할 때는 각 논문의 반환 조건을 가정합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Lower bound for a class of algorithms, with a matching hierarchy construction |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | Python checks of Sections 3 and 4 recover 120 path permutations and test 768 leaf separations, 293 scale counts and 109 interval charges. A separate 16,387-vertex digraph with 262,192 arcs checks distances, tight arcs, triangle witnesses, connectivity and boundaries of 64 path regions. The proof is independent of these checks, which do not test the four cited algorithms. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived the final version from the English text, mainly the extension to graphs with cycles, and found no error in the proofs. It asked for the range of k to be stated in the summary, which was done. GPT-6 readers in Codex had checked the separate steps. Nobody checked in the original papers the return guarantees quoted for the four algorithms. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | The recursion studied here comes from recent algorithms by Duan et al. and later authors, which are cited in the sources. Haeupler et al. proved a lower bound when the output must list the vertices in order of distance, a different requirement. The search found no published lower bound for this recursion. It does not establish priority. |

**Scope and limits** Children return disjoint sets in strict order of true keys. Every returned tree component containing a directed path on k vertices passes in full, or a childless base call determines its order. For fixed 0 < ε < 1 the range is 2 ≤ k ≤ n^(1−ε). For the search charge in Section 7, count each selected vertex once per call. Its true key is at least that call's minimum return key. Every required top must be in a connected piece of at least a constant times k selected vertices. Time must pay separately across calls. The comparison bounds require no such charge. Section 8 specifies the assumptions for all four applications, including a base-case boundary convention. The unrestricted directed shortest-path problem remains open.

## 상태

| | |
|---|---|
| 결과의 종류 | 특정 알고리즘 범위의 하한과 같은 차수의 재귀 구조 구성법 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 파이썬으로 3절과 4절의 예를 확인했습니다. 경로 순열 120개를 되찾고 잎 분리 768건, 규모별 개수 293건, 구간 비용 109건을 검사했습니다. 정점 16,387개, 간선 262,192개인 유향 그래프에서 거리와 삼각형, 연결성, 경로 영역 64개의 경계도 확인했습니다. 증명은 계산에 의존하지 않으며 인용한 네 알고리즘은 시험하지 않았습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 마지막 판을 영문 원고에서 다시 유도했고, 순환이 있는 그래프로 넓힌 부분을 중심으로 살펴 증명의 오류를 찾지 못했습니다. 요약에 k의 범위를 적으라는 지적을 반영했습니다. 앞서 Codex의 GPT-6 검토자들이 단계별로 확인했습니다. 네 알고리즘에서 인용한 반환 조건은 원래 논문에서 확인하지 않았습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 여기서 다루는 재귀는 Duan 등과 그 뒤 연구자들의 최근 알고리즘에서 왔고 출처에 적었습니다. Haeupler 등은 정점을 거리순으로 나열해 출력해야 할 때의 하한을 증명했는데, 요구 조건이 다릅니다. 이 재귀에 관한 하한은 조사한 문헌에서 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. |

**적용 범위와 한계** 자식 호출은 실제 거리 순서대로 서로 겹치지 않는 집합을 돌려줍니다. 돌려준 최단 경로 숲에서 정점 k개짜리 유향 경로가 있는 성분은 통째로 넘겨야 하고, 자식이 없는 호출은 순서를 직접 정해도 됩니다. 고정한 0 < ε < 1에 대해 2 ≤ k ≤ n^(1−ε)인 범위를 다룹니다. 7절의 탐색 조건에서는 호출마다 고른 정점을 한 번씩 세고, 탐색량으로 시간 하한을 얻으려면 호출별로 비용을 따로 내야 합니다. 비교 횟수의 하한에는 이 가정이 필요 없습니다. 네 논문에 적용하는 조건은 8절에 적었습니다. 제약 없는 유향 최단 경로 문제는 여전히 열려 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Ordered-Shortest-Paths-EN-HJ-Yeo.pdf), [Korean](paper/Ordered-Shortest-Paths-KO-HJ-Yeo.pdf) |
| Source / 원본 | [bibliography.typ](paper/bibliography.typ), [layout.typ](paper/layout.typ), [Ordered-Shortest-Paths-EN-HJ-Yeo.typ](paper/Ordered-Shortest-Paths-EN-HJ-Yeo.typ), [Ordered-Shortest-Paths-KO-HJ-Yeo.typ](paper/Ordered-Shortest-Paths-KO-HJ-Yeo.typ), [plot.typ](paper/plot.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/ordered-shortest-paths), [Korean](https://hyeongjunyeo.vercel.app/math/ordered-shortest-paths) |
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
