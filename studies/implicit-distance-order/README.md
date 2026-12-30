# The Exact Cost of Implicit Distance-Ordered Recursion

**정점마다 마지막 호출만 기록하는 거리순 재귀의 정확한 비용**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Given a rooted tree with increasing real keys, write L = log₂ n and r = min(k,D), where k is the threshold in vertices and D the height limit. The optimal cost including the linear output is Θε(n(1 + L/r + log₂(1 + L/log₂(2r)))). The construction stores one terminal pointer per vertex. For k and D of order log n it costs Θ(n log log n), even though writing all the visits could cost more.

실수값이 아래로 갈수록 커지는 트리가 있습니다. 실수값은 복사, 비교, 덧셈만 할 수 있습니다. 비용은 정점 수에 실수 비교 횟수를 더해 셉니다. 경로의 기준을 정점 k개, 높이 제한을 D라 하고 L = log₂ n, r = min(k,D)로 둡니다. 정점마다 마지막 호출의 위치 한 곳만 적으면 출력을 포함한 최적 비용은 Θε(n(1 + L/r + log₂(1 + L/log₂(2r))))입니다. k와 D가 log n 정도이면 분할 구조를 만드는 데 Θ(n log log n) 시간이 듭니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the constructions and proofs. Yeo does not claim credit for the proofs. |
| Computer checks | Three Python checks reran from a separate copy. They tested 20,956 hierarchy constructions, 144 pairs of inputs with subset dynamic programming, 66,136 tilings and 11,957 geometric sums. The proof does not depend on these tests. |
| Second AI review | Two fresh Codex reviewers inheriting the GPT-6.3 Astra session model separately saw only the English statement and proof. They found no flaw in Sections 1 to 6. One rejected the application with arbitrary increasing keys by a preorder example. Section 7 now requires actual distances first. Section 6 also distinguishes counting all marks from testing only interior cuts. They did not review the translations, implementation or priority. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the cost convention in the abstract, one count stated as an equality in Korean, and three implementation details. The corrected text has not had another independent review. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | Searches through December 29, 2026 included arXiv, Hexagon, Zenodo, GitHub and Lean repositories. An earlier ordered-recursion study charges repeated visits. Here the hierarchy is given by terminal pointers. The search did not locate the same sharp rate for this formulation and does not establish priority. |

**Scope and limits** Fix 0 < ε < 1 and 2 ≤ k ≤ n^(1−ε). The lower bound assumes that every vertex on a directed path of k vertices passes to ordered children or a base reveals the order. It holds for always correct algorithms with at most D visits per vertex on average, or without a visit limit if r = k. The upper bound also passes all components of size at least k. Computing an unknown shortest-path tree or intermediate search labels is outside the construction.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 그래프를 구성하고 정리를 증명한 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 사본에서 파이썬 검사 3개를 다시 실행했습니다. 호출 구조 20,956개를 만들고, 입력 144쌍을 부분집합 동적 계획법으로 검사했습니다. 구간 분할 66,136건과 등비수열의 합 11,957건도 확인했습니다. 증명은 이 검사에 의존하지 않습니다. |
| 다른 AI의 검토 | GPT-6.3 Astra 세션과 같은 모델을 물려받은 별도의 Codex 검토자 둘이 영문 명제와 증명만 읽고 각각 검토했습니다. 1절부터 6절까지 오류를 찾지 못했습니다. 한 검토자는 단순히 증가하는 키만 요구하면 전위 순회 번호로 응용 결과가 깨진다는 반례를 냈습니다. 7절에서 실제 거리를 먼저 비교하도록 고쳤습니다. 6절에서는 전체 표식을 세는 과정과 내부 경계만 검사하는 과정을 구분했습니다. 번역과 구현, 선행 여부는 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 요약에서 비용을 세는 방법, 한국어판에서 등식으로 잘못 쓴 개수 하나, 구현에 관한 세 가지 설명입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 2026년 12월 29일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 앞선 거리순 재귀 연구는 호출별로 반복한 방문을 셉니다. 이 연구에서는 마지막 호출의 위치만 기록합니다. 조사한 범위에서 이 조건의 같은 상한과 하한을 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 고정한 0 < ε < 1에 대해 2 ≤ k ≤ n^(1−ε)입니다. 기저 호출에서 순서를 밝히거나, 정점 k개짜리 방향 경로 위의 정점을 모두 순서가 있는 자식 호출에 넘겨야 합니다. 하한은 항상 정답을 내면서 정점당 평균 참여 횟수가 D 이하인 알고리즘에 적용하며, 참여 횟수에 제한이 없으면 r = k로 둡니다. 상한에서는 크기가 k 이상인 성분을 전부 넘깁니다. 미지의 최단 경로 트리나 탐색 중 임시 거리를 구하는 비용은 별개입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Implicit-Distance-Order-EN-HJ-Yeo.pdf), [Korean](paper/Implicit-Distance-Order-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Implicit-Distance-Order-EN-HJ-Yeo.typ), [Korean text](paper/Implicit-Distance-Order-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/implicit-distance-order), [Korean](https://hyeongjunyeo.vercel.app/math/implicit-distance-order) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B cell_count_check.py
python -B hierarchy_free_check.py
python -B interval_pair_check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
