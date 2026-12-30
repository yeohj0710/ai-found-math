# A polynomial lower bound for global Greedy on binary strings

**이진 문자열에서 Greedy 문법 압축의 다항식 근사비 하한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For every fixed ε > 0 and all sufficiently large n, some binary word of length n forces every execution of global Greedy to have approximation ratio Ω_ε(n^(1/24−ε)). With growing alphabets we obtain Ω(n^(1/21)/log n). A margin controls repeated choices along a row, and a binary prefix makes the algorithm build the letters needed to simulate these choices.

임의의 양수 ε을 고정하면 충분히 큰 모든 n에 대해 어떤 길이 n의 이진 문자열에서 Greedy의 근사비가 늘 Ω_ε(n^(1/24−ε)) 이상입니다. 문자 종류를 늘리면 Ω(n^(1/21)/log n)의 하한을 얻습니다. 한쪽 여백이 줄 전체에서 반복되는 선택을 바꾸고, 이진 문자열의 앞부분은 그 선택에 필요한 기호를 Greedy가 직접 만들게 합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex. |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the argument and wrote the proof. Yeo does not claim credit for the mathematical argument. |
| Computer checks | Neither proof depends on computation. Weighted checks of the growing-alphabet construction found 280 unique scheduled maxima on four reduced examples, compared prefix search with direct enumeration on 1,800 random lists, and checked margins and projected counts at depths 5 and 6. Further checks cover the coordinate counts, spacings, 15 partially contracted or initial lists and five literal binary examples with 20 scheduled and 12 intervening steps. A sixth example records a failure when using much smaller populations than required. No full expanded input of the asymptotic family was run to termination. |
| Second AI review | Two fresh OpenAI GPT-6.3 Astra readers in Codex reviewed the growing-alphabet proof independently. Two further readers of the same model independently examined both parts for the binary theorem. They saw only statements and English proofs. The checks covered score competition, isolation, projected counts, input and grammar sizes, both coordinate calculations, spacing, partial substitutions, intervening choices, cuts and exact lengths. No material error was reported. These four readers did not check code, translation, typography, literature or priority. A further Codex reader (GPT-6.3 Astra) then audited both proofs, both language editions and the cited sources, and ran separate checks. It found no counterexample to the theorems and asked for corrections. The rule naming the separator letters had to say that different labels receive different letters. Claude made the main changes on 30 December 2026. They concern this rule, the citation of the global score, and several quantifiers. The corrected text has not had another independent review. |
| Lean proof | No Lean verification. |
| Human expert review | None yet. |
| Novelty | Charikar et al. (2005) gave the global upper bound O((n/log n)^(2/3)). Hucke (arXiv:2609.12106v1) proved a lower bound of Ω(log n/log log n) for Greedy on an infinite family over growing alphabets. This work uses auxiliary forcing and factor counting inspired by Hucke, with alternating gap lengths and a sequence of shared binary choices. A second construction preserves a complete execution through a sequence of alphabets down to two letters. Searches of arXiv and indexed Hexagon, Zenodo, GitHub and Lean material, including recent-date queries, did not locate a polynomial lower bound for this problem. The search cannot establish priority. |

**Scope and limits** A single string, including a binary string. Greedy maximizes immediate saving across all current right-hand sides. Ties and maximum disjoint families are arbitrary. It may stop when no positive saving remains or when no eligible factor remains. The binary reduction works for any input word. The threshold lengths can be very large and the sharp order remains open.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra(Codex에서 실행) |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 논증을 개발하고 증명을 썼습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 두 증명 모두 계산에 의존하지 않습니다. 문자 종류를 늘린 구성에서는 작은 예 네 개를 사본 수로 묶어 계산했고 280단계에서 예정한 구절만 최고점을 받았습니다. 무작위 목록 1,800개에서 접두사 검색과 직접 열거를 대조하고 깊이 5와 6에서 여백과 부분 문자열 수를 확인했습니다. 이진 구성에서는 좌표 계산, 반복 간격, 치환 전후의 목록 15개를 검사했습니다. 작은 이진 입력 다섯 개에서 예정한 치환 20회와 중간 치환 12회를 확인했습니다. 사본 수를 크게 줄여 실패한 예도 남겼습니다. 정리에 쓰인 큰 입력을 전부 펼쳐 종료까지 실행하지는 않았습니다. |
| 다른 AI의 검토 | Codex에서 OpenAI GPT-6.3 Astra 검토자 두 명이 문자 종류를 늘린 증명을 따로 검토했습니다. 같은 모델의 새 검토자 두 명이 이진 문자열 정리를 확인하기 위해 두 증명을 각각 검토했습니다. 모두 정리와 영문 증명만 받았습니다. 경쟁 점수, 구간 분리, 기호를 지운 뒤의 부분 문자열 수, 입력 길이와 문법 크기, 두 좌표 계산, 반복 간격, 일부 치환과 중간 선택, 절단선과 길이 보정을 확인했습니다. 결론을 바꾸는 오류를 보고하지 않았습니다. 이 네 검토자는 코드, 번역, 조판, 문헌과 우선권은 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 두 증명과 한국어판, 영문판, 인용 문헌을 함께 검토하고 별도 계산도 했습니다. 정리의 반례를 찾지 못했고 고칠 곳을 알려 주었습니다. 구분 문자의 이름이 다르면 다른 문자를 쓴다는 조건을 밝혀야 했습니다. 2026년 12월 30일에 Claude가 주요 의견을 반영했습니다. 고친 내용은 이 조건, 전역 점수의 출처, 몇몇 조건의 적용 범위입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | Lean 검증은 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Charikar 등은 2005년에 전역 알고리즘의 상한 O((n/log n)^(2/3))을 보였습니다. Hucke는 2026년 공개 논문에서 문자 종류가 늘어나는 무한한 입력열에 대해 Greedy의 하한 Ω(log n/log log n)을 보였습니다. 여기서는 Hucke의 보조 문자열과 부분 문자열 수 계산에서 착안해 서로 다른 길이의 틈을 교대로 놓고 여러 행에서 같은 선택을 반복시킵니다. 이어서 문자 종류를 단계별로 줄여 0과 1만으로 원래 실행 전체를 보존합니다. arXiv와 검색에 잡히는 Hexagon, Zenodo, GitHub, Lean 자료를 최근 날짜 조건과 함께 검색했으나 이 문제의 다항식 하한을 찾지 못했습니다. 이 검색이 우선권을 보장하지는 않습니다. |

**적용 범위와 한계** 0과 1만 쓰는 경우를 포함해 문자열 하나를 다룹니다. Greedy는 모든 규칙의 오른쪽을 살펴 매번 문법 크기를 가장 많이 줄이는 구절을 고릅니다. 동점 처리와 겹치지 않는 최대 개수의 자리 선택은 자유롭습니다. 더 줄일 수 없을 때나 후보가 없을 때 멈춰도 됩니다. 이진 문자열로 모사하는 방법은 임의의 입력에 적용됩니다. 필요한 길이는 매우 클 수 있으며 정확한 증가율은 아직 모릅니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Greedy-Polynomial-EN-HJ-Yeo.pdf), [Korean](paper/Greedy-Polynomial-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Greedy-Polynomial-EN-HJ-Yeo.typ), [Korean text](paper/Greedy-Polynomial-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/greedy-polynomial), [Korean](https://hyeongjunyeo.vercel.app/math/greedy-polynomial) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
python -B check.py --extended
python -B binary.py
python -B binary.py --extended
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
