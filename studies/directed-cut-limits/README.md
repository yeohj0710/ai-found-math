# Limits of recursive sparse cuts in directed graphs

**유향 그래프에서 희소 절단을 반복하는 방법의 한계**

HyeongJun Yeo, College of Pharmacy, Yonsei University

A directed graph can be made acyclic by repeatedly cutting where the outgoing cost is smallest relative to the smaller side. With unit costs the recursive cuts paper proves that this rule costs Θ(log n) times the optimum in the worst case, and Θ(log² n) when the ratio includes a logarithmic factor. The directed girth paper shows that the shortest cycle length times the minimum logarithmic cut ratio is at most of order log log n and that this order is attained. The lopsided expansion paper shows that the known double logarithm in the diameter bound is necessary and that two natural decomposition rules lose a factor log n log log n.

유향 그래프에서 작은 쪽 크기에 비해 나가는 비용이 가장 적은 곳을 되풀이해 자르면 순환을 모두 없앨 수 있습니다. 반복 절단 논문은 간선 비용이 모두 1일 때 이 방법의 비용이 최악의 경우 최적값의 Θ(log n)배이고, 비율에 로그 인자를 넣으면 Θ(log² n)배임을 증명합니다. 최단 순환 논문은 가장 짧은 순환의 길이와 로그를 붙인 최소 절단 비율을 곱하면 log log n 차수를 넘지 않으며 이 차수에 도달하는 그래프가 있음을 보입니다. 불균형 확장 논문은 지름 상한에 나오는 이중로그가 꼭 필요하고, 자연스러운 두 분해 규칙에서 log n log log n배의 손실이 생김을 보입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching worst-case orders for recursive cut rules, with constructions |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | The proofs do not depend on computation. Python programs test cuts, distances and exact optima on small graphs, among them 1,606 digraphs with four vertices, two graphs with 17,856 and 33,984 vertices and nine cube products. Tests with logarithms use floating point. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived all three papers from the English text. It found no mathematical gap in two of them. In the girth paper it found that two statements failed at n = 2 and that one cost comparison needed a clearer reference value. Both were corrected. GPT-6 readers in Codex checked the arguments and the corrections. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | The upper bounds on diameter and girth adapt Bringmann, Fischer, Haeupler and Latypov. Fox, Keevash and Sudakov proved a counterpart for dense graphs. The upper bounds for the plain cut ratio use known charging arguments and are not claimed as new. The lower bounds, which hold for every way of breaking ties, and the bounded-degree examples were not found in earlier work. The search does not establish priority. |

**Scope and limits** The results concern the stated rules. They do not settle the best possible loss for directed low-diameter decomposition. No efficient way to find the minimizing cuts is claimed. Orders are exact up to constants, which can depend on the chosen power of the logarithm. The graphs that force the double logarithm admit cheaper decompositions by other methods. With both degrees exactly two and exponent one the girth product has a remaining gap.

## 상태

| | |
|---|---|
| 결과의 종류 | 반복 절단 규칙의 최악 손실에 대한 상한과 하한, 그래프 구성 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 파이썬 프로그램으로 작은 그래프에서 절단과 거리, 정확한 최적값을 확인했습니다. 정점 4개인 그래프 1,606개, 정점 17,856개와 33,984개인 그래프, 초입방체 곱 그래프 9개가 들어 있습니다. 로그가 나오는 검사에는 부동소수점을 썼습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 세 논문을 모두 영문 원고에서 다시 유도했습니다. 두 편에서는 빈틈을 찾지 못했습니다. 최단 순환 논문에서는 n = 2일 때 틀리는 문장 두 곳과 비교 기준이 분명하지 않은 비용 하나를 찾아 고쳤습니다. Codex의 GPT-6 검토자들이 논증과 고친 부분을 확인했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 지름과 최단 순환의 상한은 Bringmann, Fischer, Haeupler, Latypov의 방법을 응용했습니다. 간선이 많은 그래프에서는 Fox, Keevash, Sudakov가 비슷한 상한을 증명했습니다. 로그를 붙이지 않은 비율의 상한은 이미 알려진 비용 배분 방법에서 나오므로 새 결과로 주장하지 않습니다. 동률을 어떻게 처리해도 성립하는 하한과 차수가 작은 예는 앞선 연구에서 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. |

**적용 범위와 한계** 명시한 규칙에 관한 결과입니다. 유향 저지름 분해에서 가능한 최소 손실은 풀지 못했습니다. 비율이 가장 작은 절단을 빨리 찾는 방법도 제시하지 않습니다. 차수는 상수배까지 정확하고 상수는 로그의 지수에 따라 달라질 수 있습니다. 이중로그 손실을 보이는 그래프도 다른 방법을 쓰면 더 싸게 나눌 수 있습니다. 진입 차수와 진출 차수가 정확히 2이고 로그의 지수가 1인 경우에는 상한과 하한 사이에 차이가 남습니다.

## Files / 자료

| | |
|---|---|
| Paper 1 / 논문 1 | Recursive directed cuts for feedback arc sets: [English](paper/recursive-cuts/Recursive-Cuts-EN-HJ-Yeo.pdf), [Korean](paper/recursive-cuts/Recursive-Cuts-KO-HJ-Yeo.pdf) |
| Paper 2 / 논문 2 | Directed girth and recursive sparse cuts: [English](paper/directed-girth/Directed-Girth-EN-HJ-Yeo.pdf), [Korean](paper/directed-girth/Directed-Girth-KO-HJ-Yeo.pdf) |
| Paper 3 / 논문 3 | Limits of lopsided expansion for directed low-diameter decomposition: [English](paper/lopsided-expansion/Lopsided-Expansion-EN-HJ-Yeo.pdf), [Korean](paper/lopsided-expansion/Lopsided-Expansion-KO-HJ-Yeo.pdf) |
| Source / 원본 | [paper](paper/) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/directed-cut-limits), [Korean](https://hyeongjunyeo.vercel.app/math/directed-cut-limits) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B recursive-cuts/check.py
python -B directed-girth/check.py
python -B lopsided-expansion/check.py
```

Keep assertions enabled. The programs use only the Python 3.10+ standard library. Each folder in code has its own check instructions.

Python의 검증문을 켠 상태로 실행하세요. Python 3.10 이상이면 별도 패키지 없이 돌아갑니다. 실행 결과를 보는 방법은 code 안의 폴더마다 적었습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
