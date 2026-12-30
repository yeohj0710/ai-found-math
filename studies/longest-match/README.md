# The approximation ratio of LongestMatch under different occurrence choices

**치환 위치에 따른 LongestMatch의 근사비**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For every input of length n, LongestMatch has approximation ratio at most 2^O(√(log n)) for all choices of disjoint occurrences. The logarithm of the worst ratio has order √(log n) when a maximum disjoint family can be chosen adversarially. The same order holds for the logarithm of the largest expected ratio under uniform maximum placement. Both lower bounds already hold for binary inputs with just three runs, where a complete scan from the left gives constant ratio.

입력 길이가 n일 때 LongestMatch는 치환 위치를 어떻게 골라도 크기가 최소 문법의 2^O(√(log n))배 이하인 문법을 만듭니다. 서로 겹치지 않는 구간을 가장 많이 고르는 방법 중 가장 불리한 방법을 쓰면 최악의 근사비에 로그를 취한 값이 √(log n)에 비례합니다. 각 방법을 같은 확률로 뽑아도 최대 기대 근사비의 로그는 같은 크기입니다. 두 하한은 같은 글자가 이어지는 구간이 세 개인 이진 문자열만으로 얻습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex. |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the argument and wrote the proof. Yeo does not claim credit for the mathematical argument. |
| Computer checks | The proof is independent of computation. Python checks visited 33,622 grammar states on binary inputs through length 12 up to complementation. A separate maximum-family test on all 455 three-run inputs through length 15 compared 1,984 distributions with literal occurrence choices. Integer queues tested up to 61,651 prescribed splits. One small random trial violated the sufficient spacing condition and was retained. |
| Second AI review | Four fresh OpenAI GPT-6.3 Astra readers in Codex received only English statements and proofs. Two checked the rollback, packing, active pieces and recurrence. The proof specifies expansion at every copy in the rollback. Two more checked the combined argument, including the run counts, index inequalities, simplex volume, rounding, conditional probability and threshold crossings. They did not check code, typesetting, translation, bibliography or novelty. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources and judged the results correct. It suggested changes of wording. Claude made the main ones on 30 December 2026. They concern the abstract, the meaning of uniform choice, and the convention for counting variables. The corrected text has not had another independent review. |
| Lean proof | No Lean verification. |
| Human expert review | None yet. |
| Novelty | Charikar et al. (2005) gave the general upper bound O((n/log n)^(2/3)) and a lower bound Ω(log log n) for LongestMatch with a left scan. We use their terminal-piece observation. The new upper bound controls replacements leaving long remainders. The lower bounds quantify the effect of interior placements. Searches including arXiv and indexed Hexagon, Zenodo, GitHub and Lean material located no matching estimates in the results examined. Priority is unverified. |

**Scope and limits** One finite word, any finite alphabet. A longest repeat is measured in current symbols across all right sides. The upper bound permits arbitrary ties and any disjoint subfamily of at least two occurrences, including the classical left scan. The lower bounds use worst or conditionally uniform choices among maximum families. They do not give a matching lower bound for a fixed left scan. On three runs, with W = √(2 log₂ n), the worst maximum placement gives ratio Θ(2^W/W) and a full scan from either end gives O(1).

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra(Codex에서 실행) |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 논증을 개발하고 증명을 썼습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 길이 12까지의 이진 입력에서 글자 이름을 서로 바꾼 중복을 제외하고 문법 상태 33,622개를 확인했습니다. 길이 15까지의 세 구간 입력 455개에서는 가장 많이 치환하는 방법들을 직접 열거해 결과 분포 1,984건을 계산식과 대조했습니다. 정수로 길이를 추적해 계획한 분할을 최대 61,651번 확인했습니다. 작은 매개변수에서 간격에 관한 충분조건이 깨진 무작위 표본 한 건도 기록했습니다. |
| 다른 AI의 검토 | Codex에서 새로 시작한 OpenAI GPT-6.3 Astra 검토자 네 명이 영문 정리와 증명만 받아 독립적으로 검토했습니다. 두 명은 치환을 되돌리는 과정, 구간 배치, 활성 조각 수와 점화식을 확인했습니다. 되돌릴 때 모든 사본을 펼친다고 명시했습니다. 다른 두 명은 전체 논증과 함께 연속 구간 수, 첨자 부등식, 단체의 부피, 내림 오차, 조건부 확률과 문턱을 지나는 시점을 확인했습니다. 코드, 조판, 번역, 문헌과 신규성은 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토하고 결과가 맞다고 판단했습니다. 문구를 다듬으라는 의견도 냈습니다. 2026년 12월 30일에 Claude가 주요 의견을 반영했습니다. 고친 내용은 요약, 균등 선택의 뜻, 변수의 횟수를 세는 방식입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | Lean 검증은 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Charikar 등은 2005년에 전역 알고리즘의 상한 O((n/log n)^(2/3))과 왼쪽부터 훑는 LongestMatch의 하한 Ω(log log n)을 보였습니다. 이번 상한은 그 논문의 단말 기호 조각에 관한 관찰을 이용해 치환하고도 긴 부분이 남는 자리의 수를 제한합니다. 이번 하한은 중간에서 치환하는 선택의 효과를 보여 줍니다. arXiv와 검색에 잡히는 Hexagon, Zenodo, GitHub, Lean 자료에서 같은 결과를 찾지 못했습니다. 이 검색이 우선권을 보장하지는 않습니다. |

**적용 범위와 한계** 유한한 알파벳으로 쓴 문자열 하나를 다룹니다. 모든 규칙의 오른쪽에서 현재 기호 수로 반복 문자열의 길이를 잽니다. 일반 상한은 길이가 같은 후보 중 무엇을 골라도, 겹치지 않는 자리를 둘 이상 어떻게 골라도 성립합니다. 하한은 가장 많이 치환하는 방법 중 가장 불리한 방법을 쓰거나 매번 같은 확률로 고르는 경우에 해당합니다. 세 구간에서는 W = √(2 log₂ n)일 때 가장 불리한 방법의 최악 근사비가 Θ(2^W/W)입니다. 한쪽 끝에서부터 훑으면 O(1)입니다. 왼쪽부터 훑는 고전적 방법에 대해서는 일반 입력에서 상한과 맞는 하한을 얻지 못했습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/LongestMatch-EN-HJ-Yeo.pdf), [Korean](paper/LongestMatch-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/LongestMatch-EN-HJ-Yeo.typ), [Korean text](paper/LongestMatch-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/longest-match), [Korean](https://hyeongjunyeo.vercel.app/math/longest-match) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
python -B check.py --extended
python -B placements.py
python -B placements.py --extended
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
