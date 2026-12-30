# AI가 찾은 수학, 컴퓨터과학 연구 결과

[English](README.md) | [웹사이트](https://hyeongjunyeo.vercel.app/math) | [기계가 읽는 목록](studies.json)

이 저장소에는 AI(대부분 OpenAI의 GPT-6.3 Astra, 한 건은 Anthropic의 Claude Opus 5.6)가 증명이나 배치를 찾은 연구 67건이 있습니다. 여형준은 목표를 정하고 AI를 돌린 뒤, 연구자가 확인하고 쓸 수 있도록 결과를 공개합니다. 이 분야의 전문가가 아닌 약학대학 학생이며, 증명 자체의 공로는 주장하지 않습니다.

**아직 어떤 결과도 사람 전문가가 검토하지 않았습니다.** 확인이 필요한 심사 전 원고로 읽어 주세요. 무엇을 무엇으로 확인했고 무엇을 확인하지 않았는지 연구마다 적었습니다.

**출처로 여형준(H. J. Yeo), 연세대학교 약학대학과 이 저장소나 원문 주소를 밝히면 누구든지 이 자료를 쓰고, 고치고, 넓혀서 발표할 수 있습니다.** 증명은 AI가 찾았다는 점도 함께 적어 주세요. 이렇게 출처를 밝히면 CC BY 4.0(코드는 MIT)에 따라 따로 허락을 받을 필요는 없습니다([인용 방법](CITATION.cff)).

## 먼저 볼 연구 4건

### 1. [가장 작은 어트랙터에 비례하는 문자열 표현](studies/reachability/README.md)

반복이 많은 글은 몇 군데만 표시해도, 그 안의 모든 낱말이 적어도 한 번은 표시를 지납니다. 필요한 표시가 가장 적을 때의 개수를 γ라고 합니다. 길이가 n인 모든 문자열을 O(γ log n)비트로 저장하고 그대로 되돌릴 수 있음을 증명한 심사 전 초안입니다.

- 최초 여부: 최초라고 주장하지 않습니다. 이 초안을 공개한 뒤, 같은 결과를 먼저 얻은 연구자가 있다는 것을 알게 되어 ‘최초’라는 표현을 모두 뺐습니다. 그 연구는 아직 발표되지 않아 누구의 연구인지는 적지 않습니다. 이 증명은 그 연구를 모르는 상태에서 AI로 찾은 것입니다.
- 다른 AI의 검토: 있음. Claude Opus 5.6이 증명을 단계마다 다시 유도하고 프로그램을 따로 짰으며, 빈틈을 찾지 못했습니다. 공개한 원고의 설명도 이 AI가 다시 썼습니다.
- Lean 증명: 크기 증명만 완료. 크기 증명(정리 4.12)을 Lean 4로 끝까지 증명했습니다. 그래서 저장 공간의 상한과 γ의 도달 가능성은 컴퓨터가 확인했습니다. 알고리즘의 속도(5절)와 문자열 개수 정리(정리 1.2, 6절)는 Lean으로 옮기지 않았습니다. Lean에 적은 문장이 논문과 같은 뜻인지는 사람이 읽어 봐야 합니다.
- 논문: [한국어](studies/reachability/paper/String-Attractor-Representation-KO-HJ-Yeo.pdf), [영어](studies/reachability/paper/String-Attractor-Representation-EN-HJ-Yeo.pdf). [해설](https://hyeongjunyeo.vercel.app/math/reachability). 영상: [한국어](https://www.youtube.com/watch?v=a3gPUAalTQo), [영어](https://www.youtube.com/watch?v=goQWXY2qe6U)

### 2. [최소 문법 문제의 로그 미만 근사비](studies/smallest-grammar/README.md)

긴 문자열을 짧은 규칙 몇 개로 바꿔 쓰는 문제입니다. 가장 작은 규칙 묶음의 크기를 g라고 할 때, 새 알고리즘은 길이가 n인 문자열에서 크기가 g의 O(log(n/g) / log log(n/g))배 안에 드는 규칙 묶음을 빠르게 만듭니다. 알려진 바로는 최초로 일반 근사비 O(log(n/g))를 더 낮춘 심사 전 초안입니다.

- 최초 여부: 알려진 바로는 최초로, 일반 근사비 O(log(n/g))를 더 낮췄습니다. AI로 한 문헌 조사에 근거한 말이며, 최초임을 확정하는 근거는 아닙니다.
- 다른 AI의 검토: 있음. Claude Opus 5.6이 크기 증명을 다시 유도하고 프로그램을 따로 짰으며, 빈틈을 찾지 못했습니다. 실행 시간 부분은 읽어서 확인했고 구현하지는 않았습니다. 그 뒤 다른 AI 점검(GPT-6.3 Astra, 2026년 12월 22일)에서 순서를 고르는 5.1절에 빠진 경우 하나를 찾아 고쳤습니다. 정리와 상한은 바뀌지 않았습니다. 공개한 원고의 설명은 Claude Opus 5.6이 다시 썼습니다.
- Lean 증명: 크기와 다항 시간까지 증명했습니다. 비어 있지 않은 모든 자연수 문자열을 그 문자열을 만드는 문법으로 바꾸는 프로그램 하나가 있고, 다항 시간 안에 정리 1.1의 근사비와 정리 1.2의 두 상한을 지킨다는 것을 Lean 4로 증명했습니다. 정리 1.2의 맞는 하한도 증명했습니다. 여기서 시간은 문자열의 길이와 글자 값의 합에 대한 다항식입니다. 선형 실행 시간, 압축된 입력을 다루는 부분, 논문에 적은 알고리즘 자체는 Lean으로 옮기지 않았습니다. Lean에 적은 프로그램은 같은 생각으로 만든 더 단순한 다항 시간 알고리즘입니다. Lean에 적은 문장이 논문과 같은 뜻인지는 사람이 읽어 봐야 합니다.
- 논문: [한국어](studies/smallest-grammar/paper/Smallest-Grammar-KO-HJ-Yeo.pdf), [영어](studies/smallest-grammar/paper/Smallest-Grammar-EN-HJ-Yeo.pdf). [해설](https://hyeongjunyeo.vercel.app/math/smallest-grammar). 영상: [한국어](https://www.youtube.com/watch?v=5hV4oWWqlw4), [영어](https://www.youtube.com/watch?v=yMMZvL2wlcE)

### 3. [가중 문자열 어트랙터의 이중 로그 근사 상한과 하한](studies/string-attractor/README.md)

문자열에 표시를 남길 때, 위치마다 비용이 다르면 표시를 더 많이 해도 총비용이 줄 수 있습니다. 이 초안은 P ≠ NP를 가정할 때 다항 시간 알고리즘이 최악의 경우 보장할 수 있는 근사비의 차수가 Θ(log log n)임을 보입니다.

- 최초 여부: 조사한 문헌을 기준으로, 비용이 다른 문제에서 근사비의 상한과 하한이 같은 차수임을 처음 증명했습니다. 2026년 12월 22일까지 AI로 443건을 훑은 조사에 근거한 말이며, 최초임을 확정하는 근거는 아닙니다.
- 다른 AI의 검토: 있음. Claude Opus 5.6이 원고를 검토하고, 이어서 강화한 비용 하한도 검토했으며, 결론을 무너뜨리는 오류를 찾지 못했습니다. 그 뒤에 문장을 더 다듬었습니다.
- 논문: [한국어](studies/string-attractor/paper/Weighted-String-Attractors-KO-HJ-Yeo.pdf), [영어](studies/string-attractor/paper/Weighted-String-Attractors-EN-HJ-Yeo.pdf). [해설](https://hyeongjunyeo.vercel.app/math/string-attractor). 영상: [한국어](https://www.youtube.com/watch?v=rASPWz7MJaM), [영어](https://www.youtube.com/watch?v=vJCne2S8Dt4)

### 4. [이진 문자열 병합 후 토큰 수의 최적 근사율](studies/binary-merge/README.md)

이진 문자열을 압축한 뒤 남는 토큰 수에 대해 추측 38의 두 병합 방식에서 최적 근사율의 상한과 하한을 제시합니다. 하한은 지수 시간 가설(ETH)을 가정합니다.

- 최초 여부: 최초라고 주장하지 않습니다.
- 다른 AI의 검토: 일부. Claude Opus 5.5가 발췌본에서 보조정리 4와 10에 관한 두 질문을 검토했고 반례를 찾지 못했습니다. 논문 전체 검토는 끝내지 못했습니다. 증명을 찾은 AI가 하한을 더 짧게 다시 유도하기도 했습니다.
- 논문: [한국어](studies/binary-merge/paper/Binary-Merge-Approximation-KO-HJ-Yeo.pdf), [영어](studies/binary-merge/paper/Binary-Merge-Approximation-EN-HJ-Yeo.pdf). [해설](https://hyeongjunyeo.vercel.app/math/binary-merge). 영상: [한국어](https://www.youtube.com/watch?v=R8mNjZTycdo), [영어](https://www.youtube.com/watch?v=d3f_KjsehdM)

## 나머지 연구 63건

| 연구 | 결과의 종류 | 컴퓨터 검산 | 다른 AI의 검토 | Lean | 사람 전문가 | 본문 |
|---|---|---|---|---|---|---|
| [반복 규칙 문법과 단일문자 출력](studies/grammar-reduction/README.md) | 근사 알고리즘과 두 문제 사이의 환원 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/grammar-reduction/paper/Grammar-Reduction-KO-HJ-Yeo.pdf) |
| [양방향 복사 압축의 문구 수와 참조 깊이](studies/copy-depth/README.md) | 상한과 하한의 차수 일치 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/copy-depth/paper/Copy-Depth-KO-HJ-Yeo.pdf) |
| [간선을 적게 자르면서 내부 연결이 강한 그래프로 나누기](studies/expander-decomposition/README.md) | 결정론적 알고리즘의 시간과 확장률 보장 | 보조 시험 | 있음 | 없음 | 없음 | [주논문](studies/expander-decomposition/paper/Deterministic-Cut-Expander-Decomposition-KO-HJ-Yeo.pdf), [보조논문](studies/expander-decomposition/paper/Vertex-Dependent-Time-for-Expander-Decomposition-KO-HJ-Yeo.pdf) |
| [세 제안의 최적 관찰 순서와 기댓값 80% 보장](studies/three-offers/README.md) | 최적 정지의 정확한 보장 비율 | 증명의 일부 | 있음 | 전체 | 없음 | [PDF](studies/three-offers/paper/Three-Offer-Prophet-Inequality-KO-HJ-Yeo.pdf) |
| [세 후보 선거에서 균일 추첨이 왜곡률에 더하는 정확한 일차항](studies/three-candidate-lottery/README.md) | 최악의 비용 비율에 대한 점근식과 등호 조건 | 보조 시험 | 일부 | 없음 | 없음 | [PDF](studies/three-candidate-lottery/paper/Three-Candidate-Lottery-KO-HJ-Yeo.pdf) |
| [한 채점법으로 여러 경쟁자가 선두를 따라잡는 조건](studies/joint-score-thresholds/README.md) | 공통 문턱의 정확한 범위와 이진 예측 구성, 공통 문항 비교 | 자료 분석 | 일부 | 없음 | 없음 | [PDF](studies/joint-score-thresholds/paper/One-Scoring-Rule-for-Several-Rivals-KO-HJ-Yeo.pdf) |
| [작은 물건 단계에서 분기하는 온라인 빈 패킹 하한](studies/online-bin-packing-lower-bound/README.md) | 모든 결정론적 온라인 빈 패킹 알고리즘의 점근 하한 | 보조 시험 | 있음 | 일부 | 없음 | [PDF](studies/online-bin-packing-lower-bound/paper/Online-Bin-Packing-Lower-Bound-KO-HJ-Yeo.pdf) |
| [외로운 달리기 선수 추측의 속도 상한](studies/lonely-runner-height/README.md) | 정수 속도의 범위에 관한 컴퓨터 보조 증명 | 증명의 일부 | 일부 | 없음 | 없음 | [PDF](studies/lonely-runner-height/paper/Lonely-Runner-Height-KO-HJ-Yeo.pdf) |
| [일방통행 그래프의 k색 분해와 가장 짧은 순환](studies/directed-network-decomposition/README.md) | 상수배까지 정확한 그래프 정리와 전체 Lean 증명 | 보조 시험 | 있음(같은 모델) | 전체 | 없음 | [PDF](studies/directed-network-decomposition/paper/Directed-Network-Decomposition-KO-HJ-Yeo.pdf) |
| [Re-Pair의 근사비와 긴 부분 문자열의 개수](studies/repair-subpolynomial/README.md) | 최빈 쌍 치환으로 만드는 문법의 크기 상한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/repair-subpolynomial/paper/Re-Pair-Subpolynomial-KO-HJ-Yeo.pdf) |
| [Re-Pair 문법과 최소 문법의 크기 차이](studies/re-pair-grammars/README.md) | Re-Pair 근사비의 상한 개선과 더 큰 하한 | 보조 시험 | 있음 | 일부 | 없음 | [주논문](studies/re-pair-grammars/paper/common-cuts/Re-Pair-Common-Cuts-KO-HJ-Yeo.pdf), [보조 1](studies/re-pair-grammars/paper/lower/Superlogarithmic-Loss-for-Re-Pair-KO-HJ-Yeo.pdf), [보조 2](studies/re-pair-grammars/paper/perfect/Perfect-Subtrees-in-Re-Pair-KO-HJ-Yeo.pdf), [보조 3](studies/re-pair-grammars/paper/cube-root/Re-Pair-Cube-Root-KO-HJ-Yeo.pdf) |
| [이진 문자열에서 Greedy 문법 압축의 다항식 근사비 하한](studies/greedy-polynomial/README.md) | 전역 Greedy의 다항식 근사비 하한과 이진 문자열을 이용한 모사 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/greedy-polynomial/paper/Greedy-Polynomial-KO-HJ-Yeo.pdf) |
| [단말 순서로 정한 분리 문제에서 최대 흐름과 최소 절단의 격차](studies/ordered-cuts/README.md) | 거리 선형계획 격차의 최적 상한과 하한, 결정론적 반올림과 응용 | 보조 시험 | 있음 | 일부 | 없음 | [PDF](studies/ordered-cuts/paper/Ordered-Cuts-KO-HJ-Yeo.pdf) |
| [고정 마이너를 제외한 방향 그래프의 저지름 분해와 로그 손실 상한](studies/directed-ldd-minor-free/README.md) | 특정 그래프 부류의 상한 개선과 무작위 알고리즘 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/directed-ldd-minor-free/paper/Directed-LDD-Minor-Free-KO-HJ-Yeo.pdf) |
| [방향 그래프의 단일 출발점 병목 경로를 구하는 결정적 알고리즘](studies/directed-bottleneck-paths/README.md) | 단일 출발점 병목 경로의 정확한 결정적 시간 상한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/directed-bottleneck-paths/paper/Directed-Bottleneck-Paths-KO-HJ-Yeo.pdf) |
| [유향 그래프의 저지름 분해를 위한 결정론적 준선형 시간 알고리즘](studies/deterministic-directed-ldd/README.md) | 결정론적 그래프 알고리즘과 실행 시간 상한 증명 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/deterministic-directed-ldd/paper/Deterministic-Directed-LDD-KO-HJ-Yeo.pdf) |
| [유향 그래프의 강한 저지름 분해를 위한 준선형 기대 시간 알고리즘](studies/strong-directed-ldd/README.md) | 강한 지름과 한 정점에 닿은 여러 간선의 삭제 확률을 함께 보장하는 무작위 그래프 알고리즘 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/strong-directed-ldd/paper/Strong-Directed-LDD-KO-HJ-Yeo.pdf) |
| [유향 그래프의 유도 경로 덮개와 정점 복사 수의 다항로그 상한](studies/induced-directed-path-covers/README.md) | 결정론적 그래프 구성과 필요한 복사 수의 하한 증명 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/induced-directed-path-covers/paper/Induced-Directed-Path-Covers-KO-HJ-Yeo.pdf) |
| [탐욕적 바이트 쌍 인코딩이 남기는 토큰 수](studies/greedy-bpe/README.md) | 최악의 비율을 정하는 상한과 하한, 이진 문자열 구성 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/greedy-bpe/paper/Greedy-BPE-Residual-Length-KO-HJ-Yeo.pdf) |
| [치환 위치에 따른 LongestMatch의 근사비](studies/longest-match/README.md) | 일반 상한, 최악 근사비의 로그에 대한 상하한 일치, 세 구간에서의 정확한 증가율 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/longest-match/paper/LongestMatch-KO-HJ-Yeo.pdf) |
| [상관행렬의 최소 고윳값과 가우시안 BH 검정의 최대 거짓 발견률](studies/gaussian-bh-eigenvalue/README.md) | 최대 거짓 발견률의 점근식 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/gaussian-bh-eigenvalue/paper/Gaussian-BH-Eigenvalue-KO-HJ-Yeo.pdf) |
| [최소 피드백 정점 집합 안에 순환이 있을 때 최단 유향 순환의 길이](studies/cyclic-feedback/README.md) | 최단 순환 길이의 극값 정리, 부분집합별 절단 하한과 정점 교환 비용 | 보조 시험 | 있음 | 일부 | 없음 | [PDF](studies/cyclic-feedback/paper/Cyclic-Feedback-KO-HJ-Yeo.pdf) |
| [유향 그래프에서 희소 절단을 반복하는 방법의 한계](studies/directed-cut-limits/README.md) | 반복 절단 규칙의 최악 손실에 대한 상한과 하한, 그래프 구성 | 보조 시험 | 있음 | 없음 | 없음 | [주논문](studies/directed-cut-limits/paper/recursive-cuts/Recursive-Cuts-KO-HJ-Yeo.pdf), [보조 1](studies/directed-cut-limits/paper/directed-girth/Directed-Girth-KO-HJ-Yeo.pdf), [보조 2](studies/directed-cut-limits/paper/lopsided-expansion/Lopsided-Expansion-KO-HJ-Yeo.pdf) |
| [두 저장값으로 복원하는 희소 그래프의 정확한 거리](studies/two-cell-distances/README.md) | 정확한 거리의 저장 공간 하한과 순서를 지키는 탐색의 시간 하한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/two-cell-distances/paper/Two-Cell-Distances-KO-HJ-Yeo.pdf) |
| [이동 횟수에 따른 무가중 그래프의 지름길 수](studies/folded-hopsets/README.md) | 이동 횟수를 제한한 무가중 그래프족에서 지수가 일치하는 간선 수 상한과 하한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/folded-hopsets/paper/Folded-Hopsets-KO-HJ-Yeo.pdf) |
| [검정 수에 따른 가우스 BH 절차의 최대 거짓발견률](studies/gaussian-bh-finite-families/README.md) | 최댓값의 점근식과 차수가 같은 상한, 하한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/gaussian-bh-finite-families/paper/Gaussian-BH-for-Finite-Families-KO-HJ-Yeo.pdf) |
| [기각 기준에 상한을 둔 가우스 Storey 검정의 거짓발견률 초과분](studies/gaussian-storey-excess/README.md) | 고정된 극한값을 넘는 폭에 대한 같은 차수의 상한과 하한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/gaussian-storey-excess/paper/Gaussian-Storey-Excess-KO-HJ-Yeo.pdf) |
| [모든 귀무가설이 참인 가우스 검정에서 기각 기준에 상한을 둔 Storey 방식의 거짓발견률 점근식](studies/gaussian-storey-global/README.md) | 정확한 2차 계수, 그 값에 이르는 예와 추가 관측값을 제한한 가우스 Simes 부등식 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/gaussian-storey-global/paper/Gaussian-Storey-Global-KO-HJ-Yeo.pdf) |
| [가우스 BH 검정 거짓발견률의 로그 3분의 2승 상한](studies/gaussian-bh-power/README.md) | 검정 수가 다항식 범위에서 증가할 때의 균일한 점근 상한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/gaussian-bh-power/paper/Gaussian-BH-Power-KO-HJ-Yeo.pdf) |
| [가우스 BH 절차의 거짓발견률 범위](studies/gaussian-bh-nominal-levels/README.md) | 정수 계산으로 검증한 유한 표본의 상한과 하한 | 증명의 일부 | 있음 | 없음 | 없음 | [PDF](studies/gaussian-bh-nominal-levels/paper/Gaussian-BH-Nominal-Levels-KO-HJ-Yeo.pdf) |
| [거리순으로 나누는 최단 경로 재귀의 시간 하한](studies/ordered-shortest-paths/README.md) | 특정 알고리즘 범위의 하한과 같은 차수의 재귀 구조 구성법 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/ordered-shortest-paths/paper/Ordered-Shortest-Paths-KO-HJ-Yeo.pdf) |
| [정점마다 마지막 호출만 기록하는 거리순 재귀의 정확한 비용](studies/implicit-distance-order/README.md) | 거리순 호출 구조를 만드는 비용의 일치하는 상한과 하한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/implicit-distance-order/paper/Implicit-Distance-Order-KO-HJ-Yeo.pdf) |
| [거리순 최단 경로 재귀에서 임시 거리값을 재사용하는 비용](studies/local-distance-reuse/README.md) | 특정 재귀 방식의 시간 하한과 한 칸 규칙에서 같은 차수의 구성법 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/local-distance-reuse/paper/Local-Distance-Reuse-KO-HJ-Yeo.pdf) |
| [짧은 순환이 드문 방향 그래프의 최단 경로](studies/few-short-cycles/README.md) | 조건이 있는 그래프의 계산 시간 상한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/few-short-cycles/paper/Shortest-Paths-Few-Short-Cycles-KO-HJ-Yeo.pdf) |
| [SET-VC와 PERT-VC 사이의 무한히 커지는 격차](studies/set-vc-pert-vc/README.md) | 학습이론에서 두 차원이 다름을 증명 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/set-vc-pert-vc/paper/Unbounded-Gap-Between-SET-VC-and-PERT-VC-KO-HJ-Yeo.pdf) |
| [방향 그래프의 저지름 분해 문제를 두 해밀턴 순환으로 환원하는 방법](studies/directed-cycle-decompositions/README.md) | 두 문제의 동치 증명과 순환 곱의 로그 손실 상한 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/directed-cycle-decompositions/paper/Directed-Cycle-Decompositions-KO-HJ-Yeo.pdf) |
| [정사각형 10개와 11개의 최적 배치 수](studies/plus/README.md) | 최댓값 증명 | 보조 시험 | 있음 | 없음 | 없음 | [PDF](studies/plus/paper/packing-ko.pdf) |
| [그래프의 독립집합 개수에 나타나는 극댓값](studies/peaks/README.md) | 상한과 하한 | 보조 시험 | 일부 | 없음 | 없음 | [PDF](studies/peaks/paper/Peaks-KO-HJ-Yeo.pdf) |
| [같은 각도로 기울인 정사각형의 변 길이 합](studies/common-angle/README.md) | 최댓값 증명 | 보조 시험 | 없음 | 없음 | 없음 | [PDF](studies/common-angle/paper/CommonAngle-KO-HJ-Yeo.pdf) |
| [모두 높은 지지율로 당선돼도 대표가 없는 유권자들](studies/weak-sw-jr/README.md) | 계산 복잡도 증명 | 보조 시험 | 없음 | 없음 | 없음 | [PDF](studies/weak-sw-jr/paper/Weak-SW-JR-KO-HJ-Yeo.pdf) |
| [위원을 한 명씩 바꿔도 대표성을 지키는 조건](studies/ejr/README.md) | 상한 개선 | 보조 시험 | 없음 | 없음 | 없음 | [PDF](studies/ejr/paper/EJR-KO-HJ-Yeo.pdf) |
| [정사각형 5개를 자유롭게 돌려도 변 길이 곱은 최대 1/108](studies/five-squares/README.md) | 최댓값 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [PDF](studies/five-squares/paper/FiveSquares-KO-HJ-Yeo.pdf) |
| [한 조각의 회전과 변 길이의 합](studies/side-sum/README.md) | 하한 증명 | 보조 시험 | 없음 | 없음 | 없음 | [PDF](studies/side-sum/paper/SideSum-KO-HJ-Yeo.pdf) |
| [조금 돌려도 유지되는 최고점](studies/rotation/README.md) | 작은 변화에서 증명 | 보조 시험 | 일부 | 없음 | 없음 | [PDF](studies/rotation/paper/Rotation-KO-HJ-Yeo.pdf) |
| [목표 달성 확률의 선택과 최적 마감일](studies/target-probability/README.md) | 최적 조건 증명 | 보조 시험 | 없음 | 없음 | 없음 | [PDF](studies/target-probability/paper/Targets-KO-HJ-Yeo.pdf) |
| [원 9개의 최적 배치 네 가지](studies/nine/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/nine/code/proof.md) |
| [14개로 채운 상자와 한 칸 빈 격자](studies/grid14/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/grid14/code/proof.md) |
| [정사각형 9개 중 4개를 나란히 놓을 때의 최대 합](studies/four-chain/README.md) | 최댓값 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [PDF](studies/four-chain/paper/FourChain-KO-HJ-Yeo.pdf) |
| [정사각형 10개 중 하나만 돌리면 합이 3을 넘을까?](studies/ten-squares/README.md) | 부분 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [PDF](studies/ten-squares/paper/TenSquares-KO-HJ-Yeo.pdf) |
| [정사각형 10개를 모두 12도 이상 기울이면?](studies/walls/README.md) | 부분 증명 | 상수 비교 | 없음 | 없음 | 없음 | [PDF](studies/walls/paper/BoundaryTilts-KO-HJ-Yeo.pdf) |
| [돌 7무더기 게임의 승패 보존 조건](studies/nim-shifts/README.md) | 부분 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [PDF](studies/nim-shifts/paper/NimShifts-KO-HJ-Yeo.pdf) |
| [자와 컴퍼스로 그리는 원 7개의 최적 배치](studies/seven/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/seven/code/proof.md) |
| [원 6개에 남는 대각선 대칭](studies/six/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/six/code/proof.md) |
| [정사각형 12개의 세 가지 크기](studies/all12/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/all12/code/proof.md) |
| [13개의 최댓값과 다섯 가지 개선 사례](studies/lock/README.md) | 최댓값과 하한 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/lock/code/proof.md) |
| [원 8개의 대칭과 아홉 번째 원](studies/eight/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/eight/code/proof.md) |
| [원 5개가 고른 서로 다른 반지름](studies/five/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/five/code/proof.md) |
| [아홉 정사각형에 필요한 계산 규칙의 수](studies/strategies/README.md) | 하한 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [글](studies/strategies/code/README.md) |
| [정삼각형 5개부터 30개까지](studies/tri/README.md) | 하한 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [PDF](studies/tri/paper/Triangles-KO-HJ-Yeo.pdf) |
| [로봇 두 대로 세 생산 일정을 최적화하는 법](studies/mkt/README.md) | 최솟값 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [PDF](studies/mkt/paper/MKT-KO-HJ-Yeo.pdf) |
| [정사각형 7개의 최고점](studies/packing/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/packing/code/proof.md) |
| [운반 로봇 두 대의 최단 생산 일정](studies/mkt05/README.md) | 최솟값 증명 | 증명의 일부 | 없음 | 없음 | 없음 | [PDF](studies/mkt05/paper/MKT05-KO-HJ-Yeo.pdf) |
| [세 원은 두 크기, 네 원은 한 크기](studies/circles/README.md) | 최댓값 증명 | 증명의 일부 | 있음 | 없음 | 없음 | [글](studies/circles/code/proof.md) |

표 읽는 법은 이렇습니다.

- **컴퓨터 검산.** "증명의 일부"는 증명이 유한한 계산에 기대며, 그 계산을 다시 돌려 볼 수 있다는 뜻입니다. "보조 시험"은 프로그램이 예시만 확인하고 증명은 따로 있다는 뜻입니다. "상수 비교"는 숫자 비교만 맡았다는 뜻입니다. "자료 분석"은 정리는 따로 증명하고 관측값은 코드로 확인한다는 뜻입니다.
- **다른 AI의 검토.** 증명을 찾은 AI와 다른 모델이 논증을 읽었는지 적었습니다. "일부"는 정해진 질문만 봤다는 뜻입니다. AI의 검토는 동료 심사가 아닙니다.
- **Lean.** 증명 보조기 Lean으로 형식 증명을 했는지 적었습니다.
- **사람 전문가.** 그 분야 연구자가 확인했는지 적었습니다.

나머지 63건은 선취권을 주장하지 않습니다. 공개된 표의 값을 높인 연구에는 어느 표를 언제 보고 비교했는지 적어 두었습니다.

## 직접 검산하기

Python 3.10 이상이 필요합니다. 예측 채점 연구에는 Python 3.11 이상을 쓰세요. 일부 검산에는 Node.js, NumPy, SciPy, SymPy도 씁니다. 새 연구의 별도 검토 코드를 실행하려면 `python -m pip install sympy numpy scipy`로 세 패키지를 설치하세요.

```sh
git clone https://github.com/yeohj0710/ai-found-math.git
cd ai-found-math
python run_checks.py              # 빠른 검산 전부, 몇 분
python run_checks.py five-squares # 연구 하나만
python run_checks.py --slow       # 오래 걸리거나 컴파일이 필요한 검산까지(C++, Rust)
```

2026년 12월 22일에 당시 연구 33건을 새로 받아 Windows 11과 Python 3.13에서 검산했습니다. 오래 걸리는 검사를 포함해 모두 통과했습니다. 12월 25일에는 [그래프 분해 연구의 프로그램 8개](studies/expander-decomposition/code/README.md)를 별도 사본에서 실행해 모두 정상적으로 마쳤습니다. 12월 26일에는 [세 제안](studies/three-offers/code/README.md), [세 후보 추첨](studies/three-candidate-lottery/code/README.md), [예측 채점](studies/joint-score-thresholds/code/README.md), [온라인 빈 패킹](studies/online-bin-packing-lower-bound/code/README.md), [외로운 달리기 선수](studies/lonely-runner-height/code/README.md)의 코드를 별도 사본에서 실행했습니다. 12월 28일에는 그날 추가한 연구 11건의 프로그램을 별도 사본에서 실행해 모두 통과했습니다. 외로운 달리기 선수 연구의 유한 계산에는 C++17 컴파일러가 필요합니다. 증명에 필요한 정수 계산과 보조 시험은 각 연구에서 구분합니다.

## 폴더 구성

`studies/<이름>/` 안에 상태를 적은 README, 영어와 한국어 PDF와 TeX 또는 Typst 원본이 있는 `paper/`, 프로그램과 인증서가 있는 `code/`, 그림 `figure.svg`가 있습니다. 초기 연구 11건은 조판한 논문 대신 증명 글(`code/proof.md`)이나 예전 형식의 글을 실었습니다. 영상은 유튜브에 두고 링크만 겁니다. 재생목록: [한국어](https://www.youtube.com/playlist?list=PLS1S0xOo9-oE), [영어](https://www.youtube.com/playlist?list=PLeaQWW7UsNqo).

정사각형, 원, 정삼각형 배치 연구는 [packing-products](https://github.com/yeohj0710/packing-products)에 먼저 공개했습니다. 처음 만든 압축 파일과 시각 증명은 그곳에 그대로 있습니다.

## 영구 보관본

연구 33건이 모두 든 2026년 12월 22일 판을 Software Heritage에 보관했습니다. 식별번호는 [`swh:1:dir:11709e8a3da3f6a09cc5b79bddc0b97a6b55776e`](https://archive.softwareheritage.org/swh:1:dir:11709e8a3da3f6a09cc5b79bddc0b97a6b55776e;origin=https://github.com/yeohj0710/ai-found-math;visit=swh:1:snp:4a62e07e958468901fa7031c33c30b03b461c2af;anchor=swh:1:rev:85ce9a52cb1671ac78b5012f6cbb0fab98e5d1b1)입니다. 보관했다고 해서 심사를 받은 것은 아닙니다. 그 뒤에 고친 내용은 다시 보관하기 전까지 이 저장소에만 있습니다.

## 오류 제보

연구 이름, 쪽이나 줄 번호, 빠진 단계나 반례를 적어 [이슈](https://github.com/yeohj0710/ai-found-math/issues)로 알려 주세요. 확인한 빈틈은 그 연구의 상태에 표시합니다. 맞다고 확인한 경우에도 알려 주시면 큰 도움이 됩니다. [자세한 안내](CONTRIBUTING.md)

## 이용 허락

논문, 글, 그림은 [CC BY 4.0](LICENSE), 코드는 [MIT](LICENSE-CODE)입니다. 영상의 음악과 음성, PDF에 들어간 글꼴, 다른 연구자의 입력 자료는 여기에 들어가지 않습니다. [ForecastBench 자료와 가공 자료](studies/joint-score-thresholds/SOURCES.md)는 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)을 따릅니다. [예외 목록](NOTICE.md)
