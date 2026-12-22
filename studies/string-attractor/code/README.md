# 가중 문자열 어트랙터의 이중 로그 근사 상한과 하한

한 문자열 안에서 가능한 한 적은 위치를 표시한다. 서로 다른 모든 부분문자열이 적어도 한 번은 표시를 포함해 나타나야 한다. 이렇게 얻은 위치 집합이 문자열 어트랙터다.

[한국어 논문](../paper/Weighted-String-Attractors-KO-HJ-Yeo.pdf)과 [영어 논문](../paper/Weighted-String-Attractors-EN-HJ-Yeo.pdf)은 각각 15쪽과 15쪽이다. PDF 책갈피에서 각 절로 바로 이동할 수 있다. [공통 Typst 원본](../paper/paper.typ)에서 입력 변수 `lang`을 `ko`로 두면 한국어, 그 외에는 영어로 조판한다. 여형준이 AI를 활용해 작성한 증명 후보이며 외부 검토와 최초성 확인은 남았다.

## 결과와 적용 범위

길이가 n인 문자열에서 L은 log₂(n+2)를 올림한 정수다. 아래 두 가중 하한의 위치 비용은 1, L², L³ 중 하나다. 세 값은 문자열 길이에 따라 달라진다.

| 대상 | 증명 후보 | 근거 |
| --- | --- | --- |
| 모든 길이와 임의의 위치별 비용 | 분수 최솟값의 \(O(1+\log\log(n+2))\)배 이내, 결정적 알고리즘 | 2절부터 11절 |
| 이진 문자열, 비용 1, L², L³ | 임의의 고정 \(0<\alpha<1/2\)에 대해 \(\alpha\log_2\log_2 n\) 근사가 NP-난해 | 12절부터 15절 |
| 이진 문자열, 비용 1, L², L³ | 기본 선형계획에 \(\Omega(\log\log n)\) 정수성 간극이 생기는 예 | 16절 |
| 비용은 모두 1, 길이 \(k\) 이하 또는 정확히 \(k\) | \(k=\Theta(\log n)\)일 때 같은 선형계획에 \(\Omega(\log k)\) 간극이 생기는 이진 문자열 | 17절과 18절 |

첫 결과는 모든 위치의 비용이 1인 원래 문제에 적용된다. 길이 \(n\)과 다항식 크기의 정수 비용 및 문자를 가정하면 이론상 시간과 공간은 \(n(\log(n+2))^{O(1)}\)이다. Python 코드는 검산용이다.

계산 하한은 \(P\ne NP\)일 때 가중 문제에 더 작은 차수의 다항 시간 근사비를 기대하기 어렵다는 뜻이다. 정수성 간극은 정수 최솟값과 분수 최솟값의 비율이다. **길이를 제한하지 않고 모든 비용을 1로 둔 원래 문제에는 이 하한들을 옮기지 못했다.**

### 가격 하한의 핵심

- 13절은 싼 구간의 양 끝과 싼 위치의 문자 1만 표시한다. 지정 위치의 비용을 P, 나머지 비싼 위치의 비용을 Q라 하자. 그래프의 최대 차수가 Δ이면 임의의 비싼 표시 하나가 만나는 원소가 최대 Δ+1개다. Q가 (Δ+1)P 이상이면 원소별로 선택지를 하나씩 고르는 비용을 감당할 수 있다.
- 15절에서 P=L², Q=L³으로 두면 충분히 큰 입력에서 이 조건을 만족한다. 싼 표시의 총비용은 근사 난이도에 필요한 두 비용의 차이에 비해 무시할 수 있다.
- 16절은 같은 세 가격에서 분수 최솟값과 정수 최솟값이 벌어지는 예를 만든다. 이때만 큰 수의 0을 덧붙인다. 15절의 다항 시간 환원에서는 SAT 입력 크기만큼만 붙인다.

## 실행 예

이 폴더에서 Python 3.13 표준 라이브러리로 확인했다. 위치는 0부터 센다.

```python
from attractor import solve

r = solve(b"mississippi")
print(r.positions, r.cost)
# [0, 5, 7, 9] 4
```

- [attractor.py](attractor.py)의 `solve(text, costs=None, k=None, strict=False, requested=None)`에 문자열, 바이트열 또는 음이 아닌 정수열을 준다. 문자열은 유니코드 코드 포인트 단위로 센다.
- `costs`는 위치별 음이 아닌 정수나 `Fraction`의 목록이다. 원소가 `None`이면 해당 위치를 금지한다. 목록을 생략하면 단위 비용이다.
- `k`는 최대 요청 길이다. `strict=True`이면 길이가 정확히 `k`인 부분문자열만 요구한다. `requested`에 `(시작 위치, 길이)` 목록을 주면 그 단어들만 요구한다. 같은 단어가 여러 번 들어오면 첫 요청 하나만 남긴다. 같은 단어가 다른 위치에 나오는 경우도 포함한다. 표시할 수 있는 위치가 없으면 `ValueError`를 낸다.
- [anchors.py](anchors.py)가 출현 구간을 질의로 바꾼다. [attractor_lower.py](attractor_lower.py)는 하한에 쓰인 집합 덮개와 이진 문자열 예를 만든다.

### 세 가지 가격의 예

`polylog_encoding`은 단위 비용의 집합족을 받는다. 원소는 0부터 m-1까지 번호를 붙인다. `padding`은 실제로 덧붙일 0의 개수다. `set_encoding`은 초기 실험의 비용을 재현할 때 쓴다.

```python
from attractor_lower import polylog_encoding
from check_att_lower import missed

text, words, prices, choices, marks = polylog_encoding(
    3, [{0, 1}, {1, 2}, {0, 2}], padding=17
)
L = (len(text) + 1).bit_length()
assert set(prices) == {1, L**2, L**3}
assert missed(text, [i in marks for i in range(len(text))]) == set(words)
marks.update(i for i, group in choices.items() if 0 in group)
assert not missed(text, [i in marks for i in range(len(text))])
```

## 재현

최적화 옵션 `-O`를 쓰면 검산용 단언문이 빠진다.

```powershell
python -B check_anchors.py
python -B check_attractor.py
python -B check_projection.py
python -B check_att_lower.py
python -B check_combined.py
python -B check_prices.py
```

| 파일 | 확인한 항목 |
| --- | --- |
| [check_anchors.py](check_anchors.py) | 질의와 일치하는 위치 1,174,656건, 주기 창 24,966개, 대표 요청 7,172건 |
| [check_attractor.py](check_attractor.py) | 해 853개, 불가능 16개, 직접 검사한 조건 19,605개. 완전탐색 850개 중 최적 817개, 최적보다 비싼 해 17개, 불가능 16개 |
| [check_projection.py](check_projection.py) | 목록 삽입과 삭제 63,972건, 일부 사본만 남긴 경우 18,440건 |
| [check_att_lower.py](check_att_lower.py) | 가중 이진 문자열 143개, 선택 목록 8,000쌍, 분수 조건 947개, 구분자 정렬 523,776건 |
| [check_combined.py](check_combined.py) | 하한 구성에서 얻은 입력과 금지 위치 및 무료 위치 변형 18개를 전체 알고리즘으로 풀어 별도 접미사 배열로 검산. 이 중 16개에서 지정한 위치의 비용 합이 원래 집합 덮개 최솟값에 해당 |
| [check_prices.py](check_prices.py) | 그래프 75개와 집합족 32,412개에서 새 가격과 원소 단어의 최소 비용을 대조했다. 전체 알고리즘은 추가로 6개 예에서 검산했다. 간극 예 2개에서 분수 제약을 확인하고 긴 0 구간은 길이로만 계산했다. |

유한 입력의 검사만으로 점근적 근사비, 계산 하한이나 최초성을 입증할 수 없다. 각 명제의 근거는 논문에 제시한 논증이다.

## Reproduction notes

Tight doubly logarithmic bounds for weighted string attractors

HyeongJun Yeo. AI-assisted draft, not peer reviewed.

The two manuscripts use the same source. Compile with Typst 0.15.2 and the Noto Serif KR, New Computer Modern, New Computer Modern Math and Consolas fonts.

```text
typst compile --input lang=en paper.typ Weighted-String-Attractors-EN-HJ-Yeo.pdf
typst compile --input lang=ko paper.typ Weighted-String-Attractors-KO-HJ-Yeo.pdf
```

Run the six Python commands above with assertions enabled. The first five reproduce the earlier benchmarks. The final script checks the sparse cheap marks and the three new prices. Its subset optimization covers the element words only. The six additional solver calls check feasibility for the full request family.
