# Long factors and the approximation ratio of Re-Pair

**Re-Pair의 근사비와 긴 부분 문자열의 개수**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Re-Pair repeatedly gives a fresh name to a frequent pair of adjacent symbols. On one string of length n, the resulting grammar is at most 2^O(√(log n log log n)) times as large as a smallest grammar. For every fixed c > 0, the ratio is therefore below n^c on all sufficiently long strings. The earlier binary lower bound is 2^Ω(√(log n)).

Re-Pair는 자주 나오는 이웃 기호 둘을 하나로 묶는 일을 반복합니다. 길이가 n인 문자열 하나에서 이 방법으로 얻은 문법의 크기는 최소 문법의 2^O(√(log n log log n))배 이내입니다. 아무리 작은 양의 상수 c를 골라도 충분히 긴 모든 문자열에서 이 비율은 n^c보다 작습니다. 기존 이진 문자열 예의 하한은 2^Ω(√(log n))입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | OpenAI GPT-6.3 Astra, run in Codex. |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the argument and wrote the proof. Yeo does not claim credit for the mathematical argument. |
| Computer checks | The proof is independent of computation. A standard-library Python program checked selected local claims on all binary inputs through length 10 up to complement with all eligible choices until the disjoint maximum drops below two, 500 additional seeded inputs and constructed examples. It checked 43,581 intermediate lists and 24 path comparisons in the two explicit long-token examples, including 12 shifts for the left comparison. Further tests covered 48 rare cuts in two chains, 4,232 first-occurrence tests with 5,384 distinct extensions counted across tests, 216 synthetic placements with 5,656 centers, and 2,016 substring choices. These tests do not certify the asymptotic inequality. |
| Second AI review | Two independent OpenAI GPT-6.3 Astra readers in Codex received only the theorem and its English proof. Both checked replay, deferred doublings, the two directions of the path comparison, protection and its density, rank retention and amplification, long-factor transfer, the initial grammar estimate, cost conversion and substring simulation. Neither reported a mathematical gap or a required correction. They did not check the Korean translation, computer program, bibliography, priority or earlier lower bound. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the statement on BPE, which bounds a normalized count of passes, the longest-tie condition in the comparison with [2], and bibliographic details. The corrected text has not had another independent review. |
| Lean proof | No Lean verification of this bound. The earlier study has partial formal verification for its own results. |
| Human expert review | None yet. |
| Novelty | The preceding public study Re-Pair and the cube root of the length gave O(n^(1/3)(1+log n)^3) for disjoint counting and a fourth logarithmic power with overlaps. The present exponent on n tends to zero. Searches included arXiv and indexed Hexagon, Zenodo, GitHub and Lean material, with extra attention to the preceding six weeks. No other general subpolynomial bound or polynomial lower example was located. Search coverage was incomplete and establishes no priority. |

**Scope and limits** Use fresh symbols and scan from the same direction throughout. Ties are arbitrary. The chosen pair need only have raw frequency at least the current maximum disjoint frequency. This covers switching between the two usual counting conventions and any stopping point from the first disjoint maximum of at most one through a single token. For full greedy BPE on one word it bounds (2u+1)/g, where u counts all passes that introduce a rule and g is the minimum grammar size. It also bounds the size for the maximum-disjoint-frequency substring rule. The proof does not analyze savings for a fixed merge budget, arbitrary matchings or training on separate weighted words. On the logarithm of the worst ratio a factor of order √(log log n) remains between the upper and lower estimates.

## 상태

| | |
|---|---|
| 찾은 AI | OpenAI GPT-6.3 Astra(Codex에서 실행) |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 논증을 개발하고 증명을 썼습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 파이썬으로 길이 10 이하의 모든 이진 문자열에서 0과 1을 뒤바꾼 중복을 빼고 최대 비중첩 빈도가 2 미만으로 내려갈 때까지 허용되는 선택을 모두 확인했습니다. 난수로 만든 입력 500개와 별도로 구성한 예도 썼습니다. 중간열 43,581개를 확인했고 긴 토큰을 넣은 예 두 개에서 경로를 24번 비교했습니다. 이 중 12번은 왼쪽에서 짝짓기가 어긋나는 경우였습니다. 두 치환 예에서 드문 경계 48개, 최초 출현을 이용한 검사 4,232건에서 서로 다른 확장 구간 합계 5,384개, 가상 배치 216개에서 기준점 5,656개와 최빈 부분 문자열 선택 2,016건도 확인했습니다. 실험은 증명의 일부 성질만 확인합니다. |
| 다른 AI의 검토 | Codex에서 새로 시작한 OpenAI GPT-6.3 Astra 검토자 두 명이 정리와 영문 증명만 읽었습니다. 두 검토자가 재현 성질, 같은 기호 둘을 묶는 시점을 미루는 논증, 양방향 경로 비교, 보호 경계의 밀도, 순위 보존 비율을 높이는 논증, 긴 부분 문자열의 개수 추정, 문법 크기 환산과 부분 문자열 치환 모사를 각각 확인했습니다. 수학적 공백이나 꼭 고칠 오류를 찾지 못했습니다. 국문 번역, 계산 프로그램, 참고문헌, 우선권, 기존 하한은 검토 대상에 포함하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 훑기 횟수를 최소 문법 크기로 나눈 값에 관한 것임을 밝힌 BPE 문장, 문헌 [2]의 가장 긴 문자열 조건, 서지 정보입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | 새 상한의 Lean 검증은 없습니다. 기존 연구에서 그 연구의 일부 결과를 형식 검증했습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 앞서 공개한 연구는 비중첩 빈도에서 O(n^(1/3)(1+log n)^3), 겹친 자리도 셀 때는 로그의 네제곱을 곱한 상한을 얻었습니다. 새 상한에서 n에 붙는 지수는 0으로 수렴합니다. 최근 6주에 중점을 두고 arXiv와 검색에 잡힌 Hexagon, Zenodo, GitHub 및 Lean 자료를 조사했습니다. 같은 일반 상한이나 고정된 양의 거듭제곱만큼 손해가 커지는 예를 다른 자료에서 찾지 못했습니다. 검색 범위에 한계가 있어 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 매번 같은 방향으로 전체를 훑고 새 기호를 씁니다. 겹친 자리까지 센 빈도가 현재 최대 비중첩 빈도 이상인 쌍을 고르면 됩니다. 동점은 자유롭게 처리하고 두 가지 집계 방식을 바꿔 가며 써도 됩니다. 겹치지 않게 두 번 이상 나오는 쌍이 없어진 때부터 한 기호가 남을 때까지 어느 때나 멈출 수 있습니다. 한 문자열을 끝까지 처리하는 BPE에서는 규칙을 만드는 훑기 횟수를 u, 최소 문법 크기를 g라 할 때 (2u+1)/g가 같은 상한을 따릅니다. 비중첩 빈도가 가장 높은 부분 문자열을 치환하는 방식의 문법 크기도 같은 상한을 따릅니다. 병합 횟수가 정해진 경우의 절감량, 임의의 짝짓기, 가중치가 붙은 여러 단어의 학습은 다루지 않습니다. 최악의 비율에 로그를 취한 값의 상한과 하한 사이에 √(log log n) 인자가 남습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Re-Pair-Subpolynomial-EN-HJ-Yeo.pdf), [Korean](paper/Re-Pair-Subpolynomial-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Re-Pair-Subpolynomial-EN-HJ-Yeo.typ), [Korean text](paper/Re-Pair-Subpolynomial-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/repair-subpolynomial), [Korean](https://hyeongjunyeo.vercel.app/math/repair-subpolynomial) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
python -B check_positions.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
