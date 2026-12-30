# Induced directed path covers of polylogarithmic width

**유향 그래프의 유도 경로 덮개와 정점 복사 수의 다항로그 상한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Copy the vertices of a directed graph so that every walk of length at most qD lifts, while each strong component is an induced copy of diameter at most D. A deterministic near-linear construction for fixed q uses O(q log n log log n) copies per vertex and per arc. On a family of graphs even lifting only simple paths with weak diameter requires Ω(q log n) copies for some vertex.

유향 그래프의 정점을 복사해 길이가 qD 이하인 보행을 모두 보존하면서 강연결 성분 안의 지름을 D 이하로 제한했습니다. 원래 정점과 간선 하나마다 O(q log n log log n)개씩만 복사하며, q가 고정되어 있으면 난수 없이 준선형 시간에 만들 수 있습니다. 단순 경로만 보존하고 원래 그래프에서 거리를 재도 어떤 그래프에서는 적어도 한 정점에 Ω(q log n)개의 복사본이 필요합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI found the proof. Yeo does not claim credit for it. |
| Computer checks | The proof is independent of code. A Python checker tested 1,211 inputs, including seven conditional examples and 263 additional random inputs. It inspected 220,825 transitions in shortest-failing-walk tests using three groups, 1,296 local coefficient cases and 32,896 step budgets. It does not instantiate the full number of groups or verify the permutation argument or the time bound. |
| Second AI review | Two independent Codex readers, GPT-6.2 Sol and GPT-6.2 Astra, read only the English statement and proof. Both rederived lifting, the price induction with overlapping central steps, diameter, running time and the lower bound for simple paths. They recommended stating explicitly that the cover allows loops and parallel arcs and that weak diameter is directed. Neither found a counterexample. Code, translations and priority were outside their review. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources and judged the results correct. It suggested changes of wording. Claude made the main ones on 30 December 2026. They concern the range of q in the abstract and two sentences on the construction. The corrected text has not had another independent review. |
| Lean proof | No Lean proof. |
| Human expert review | None yet. |
| Novelty | Haeupler, Jiang and Saranurak, arXiv:2610.32556, Primitive 2 and Lemma 3.4, ask for polylogarithmic width after giving a parameterized subpolynomial construction. For fixed q this construction supplies polylogarithmic width with no diameter inflation. Searches of arXiv, Hexagon, Zenodo, GitHub and Lean-related results found no equivalent bound. Priority is unconfirmed. |

**Scope and limits** Finite nonnegative arc lengths, D positive, q a positive integer. Each strong component projects isomorphically onto the induced graph on its image. The logarithmic lower bound uses n=2k(qD+1), D=floor((log base 16 of k)/2) and 1≤q≤k, for arbitrarily large multiples k of eight. A log log n gap remains. Copied vertices allow different routes to use different occurrences. The result does not remove the extra factor for ordinary arc deletions.

## 상태

| | |
|---|---|
| 찾은 AI | GPT-6.3 Astra(OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 찾았습니다. 여형준은 증명을 자기 공로로 내세우지 않습니다. |
| 컴퓨터 검산 | 증명은 코드에 의존하지 않습니다. 조건을 직접 설정한 예 7개와 추가 무작위 입력 263개 등 입력 1,211개를 검사했습니다. 세 묶음을 이어 끊기는 보행이 있는지 살피면서 이동 220,825건을 확인했고, 국소 계수 1,296건과 단계별 상한 32,896건도 검산했습니다. 전체 반복 횟수, 순열을 쓰는 존재 증명과 실행 시간은 코드로 검증하지 않았습니다. |
| 다른 AI의 검토 | 독립된 Codex 검토자 GPT-6.2 Sol과 GPT-6.2 Astra가 영어 정리와 증명만 읽고 보행의 보존, 중심 집합이 겹칠 때의 가격 계산, 지름, 실행 시간과 단순 경로 하한을 다시 따졌습니다. 고리와 평행 간선을 허용하고 약한 지름도 방향을 따라 잰다는 점을 명시하라고 제안했습니다. 두 검토자 모두 반례를 찾지 못했습니다. 코드, 번역, 선행 연구 여부는 검토 범위에 없었습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토하고 결과가 맞다고 판단했습니다. 문구를 다듬으라는 의견도 냈습니다. 2026년 12월 30일에 Claude가 주요 의견을 반영했습니다. 고친 내용은 요약에 적은 q의 범위와 구성을 설명하는 문장 두 개입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | Lean으로 확인하지 않았습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Haeupler, Jiang, Saranurak은 arXiv:2610.32556의 두 번째 도구 설명과 보조정리 3.4에서 기존 상한을 제시하고 복사 수를 로그의 고정된 거듭제곱 이내로 제한할 수 있는지 물었습니다. q가 고정된 경우 목표 지름을 늘리지 않고 이 상한을 얻었습니다. arXiv, Hexagon, Zenodo, GitHub와 Lean 관련 자료를 검색했지만 같은 결과는 찾지 못했습니다. 빠진 문헌이 있을 수 있습니다. |

**적용 범위와 한계** 간선 길이는 유한한 0 이상의 수이고 D는 양수, q는 양의 정수입니다. 각 강연결 성분에는 대응하는 원래 정점들 사이의 간선이 모두 들어갑니다. 로그 하한은 임의로 큰 8의 배수 k에 대해 D를 밑이 16인 k의 로그의 절반을 내림한 값으로 두고, n=2k(qD+1), 1≤q≤k로 정한 예에서 성립합니다. 상한과 하한에 log log n 차이가 남습니다. 경로마다 같은 정점의 다른 복사본을 쓸 수 있어서 원래 그래프의 삭제 확률 문제는 아직 풀리지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Induced-Directed-Path-Covers-EN-HJ-Yeo.pdf), [Korean](paper/Induced-Directed-Path-Covers-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Induced-Directed-Path-Covers-EN-HJ-Yeo.typ), [Korean text](paper/Induced-Directed-Path-Covers-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/induced-directed-path-covers), [Korean](https://hyeongjunyeo.vercel.app/math/induced-directed-path-covers) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
python -B check.py --seed 905731 --number 211
python -B check.py --seed 841927 --number 263
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
