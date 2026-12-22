# 이진 문자열 병합 후 토큰 수의 최적 근사율

H. J. Yeo, 2026년 12월 22일. 한글판과 영문판에 동일한 정리, 증명, 조건, 반례와 유한 검산을 실었다. PDF와 같은 이름의 TeX 파일이 원본이다.

## 결과를 읽는 순서

- 정리 1과 11은 한 이진 문자열에서 병합한 뒤 남는 토큰 수를 다룬다. 전체 예산에서 Θ(n/log log n)의 하한은 ETH를 쓴다. 예산을 ⌊√n⌋으로 정하면 P≠NP 아래 Θ(n/log n)이다. 상한을 달성하는 탐욕적 알고리즘은 3절에 있다.
- 보조정리 4는 경계를 넘는 규칙을 한 주기 안에서 세는 방법이다. 식 (3), (4)는 경계 조건 아래 부분 병합과 도달 가능한 OPE-seg의 정확한 최적값을 준다. 전체 병합에는 하한을 적용한다. 5절에서 두 반례를 볼 수 있다.
- 최적값이 n의 고정 거듭제곱 이상이라고 요구하는 정리 12는 예산 구간 전체를 이용한다. 알고리즘을 여러 번 부르는 증명이다.
- 임의의 어휘를 직접 선택하는 문제, 절감량을 기준으로 한 근사율, 실제 언어 모델의 성능은 이 정리의 대상이 아니다. 외부 심사를 받지 않았으며 최초성을 주장하지 않는다.

## 검산

압축을 푼 폴더에서 Python 3.10 이상으로 다음 명령을 실행한다. 외부 패키지와 네트워크 연결은 필요 없다. 검사는 최적화 옵션을 켜도 동작한다. 작은 입력과 예시 상수로 확인한 결과다. 큰 입력에 대한 보장과 복잡도 가정은 원고의 증명을 참조한다.

```text
python -B -O check.py
python -B -O construction.py
python -B -O challenge.py
```

`periodic.py`에서 0과 1은 글자이며 규칙은 2부터 순서대로 새 토큰 번호를 받는다. 아래 예제는 간선 하나에서 실제 이진 문자열과 전체 병합 순서를 만든다. 작은 법 p는 구성 검사용이다.

```python
from periodic import build, scan, greedy

instance = build(2, [(1, 2)], {1}, p=3, repeat=5)
sequence = tuple(map(int, instance.bits))
for label, pair in enumerate(instance.rules, 2):
    sequence = scan(sequence, pair, label)
assert len(sequence) == 1
assert instance.stages == (170, 313, 316)
print(len(instance.bits), len(instance.rules), len(sequence))
rules, tokens = greedy("01011011011010", 4, overlap=False)
print(rules, len(tokens))
```

## Tight approximation bounds for binary pair merges

H. J. Yeo, 22 December 2026. The English and Korean PDFs and TeX sources contain the same results, conditions, proofs and finite checks. This AI-assisted draft has not been externally reviewed. It makes no claim of priority.

Theorems 1 and 11 concern final length for one binary training string. The unrestricted lower bound uses ETH. The square-root budget result only requires P different from NP. Equations (3) and (4) are exact for partial replacement and reachable OPE-seg when the last-first pair is absent inside the period. The full-merge counterexample is in Section 5. The large-optimum result uses a range of budgets with several calls. These are not guarantees for the number of tokens saved, held-out performance or arbitrary direct vocabulary selection.

Extract the archive and run the three commands above with Python 3.10 or later. The scripts use the standard library and need no network. The example uses a small modulus for a construction test. In `periodic.py` letters are 0 and 1 and rule identifiers start at 2.

- `check.py` enumerates small ordered forests, reachable substring vocabularies and greedy choices. It also tests both counterexamples.
- `construction.py` executes graph schedules using nonoverlapping literal replacement and checks colour separation, marker positions, and anchored windows.
- `challenge.py` checks restrictions on larger forests, including repeated labels and multiple boundaries. The illustrative budget arithmetic does not set or estimate the PCP constants. The tests do not prove the asymptotic claims.

## 검산 출력 / Expected output

```text
Counterexample (size, rules, tokens): (6, 4, 8)
Ordered forests: {'clipped_periods': 119332, 'crossing': 100694, 'forests': 44948, 'joins': 207070}
Shortest parses: {'budgets': 3282, 'linear_tight': 3042, 'periods': 318, 'vocabularies': 70074}
Power identity: {'at_or_after': 192, 'budgets': 344, 'powers': 64}
Full exception: ([14, 9, 6, 5, 4, 3, 2, 1], '0CCXCCXCCXCBAA')
Greedy: {'bounds': 849804, 'moves': 237272, 'prefixes': 91906, 'runs': 4088}
All structural checks passed.
Full merge construction: {'bits': 15731904, 'covers': 131, 'cyclic_pairs': 235248, 'graphs': 46, 'literal_rules': 1406, 'periods': 184, 'replacements': 15731499, 'rules': 207346, 'schedules': 405}
Anchored decoding: {'unique': 97268, 'windows': 319626, 'words': 413}
All construction checks passed.
Projection: {'active': 5101, 'forests': 1456, 'multi_period': 14874, 'nodes': 262741, 'periods': 9100, 'reused': 104525, 'windows': 7181}
Illustrative budget checks: {'log_squared': 15, 'sqrt': 15}
All additional checks passed.
```

## 원고 조판 / Rebuilding the manuscripts

Tectonic 또는 XeLaTeX으로 조판한다. 영문판은 Times New Roman 또는 TeX Gyre Termes를 사용한다. 한글판은 Pretendard 정적 OTF 글꼴 네 가지(Regular, Bold, SemiBold, ExtraBold)를 원본 폴더에 둔다. PDF에 글꼴을 내장했다.

Use Tectonic or XeLaTeX. The English source uses Times New Roman or TeX Gyre Termes. Place static Pretendard Regular, Bold, SemiBold and ExtraBold OTF files next to the Korean source. Fonts are embedded in the PDFs.

## 공개본 수정 사항

정리 1의 최악 조건, 보조정리 4와 정리 6의 적용 범위, 6절의 가정과 인용, 보조정리 10의 분기 규칙, 정리 12의 상한 설명을 보완했다. 검산 코드는 원본과 같다.
