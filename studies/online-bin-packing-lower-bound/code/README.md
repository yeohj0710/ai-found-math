# Exact checks for the branching lower bound

Run from this directory with Python 3.10 or later. Use a normal interpreter with assertions enabled. Neither program needs a package, data file, compiler, optimizer or network connection. Both checks are short and single-threaded.

```sh
python -B check_fork.py
python -B check_series.py
```

The paper gives an analytic proof. The programs are supporting checks written by the same AI.

## Depth two

`check_fork.py` uses the input of Section 2 with `N` a multiple of 25284 and `tau = 1/10^12`. It checks the physical volume of each offline group and the two endpoint count identities for the rounded number of openers. It tests the median rule on all 2,046 decision histories of lengths 1 through 10. The proof of separation for arbitrary lengths is in Section 4.

For an online bin with at least one U, replacing each V by 42 copies of U decreases the load and preserves the common weight. In the longer continuation a W is at least as large as 258 copies of U. The program uses these smaller loads, keeping the appropriate separate rewards for W. A backwards recurrence tests every allowed W count under this relaxation. The short and long continuations may choose their own A counts. Without U, the program tries all V and W counts compatible with their actual sizes. This computes the three upper bounds without using the five nominal thresholds from Section 7.

Expected results include 12,642 relaxed common loads, 7,545 pairs of counts, caps 301, 300 and 288, and a cap of 5 beyond the A opener. The previous polynomial is negative at 1.5427845 and the depth-two polynomial is positive. The check also verifies the explicit input scale in Section 10.

## Repeated branching

`check_series.py` recomputes the multipliers, per-bin divisibility, offline volumes and weighted stop sums at depths 1 to 7. It tests the identity on the zero vector and each coordinate vector for the opener counts and their rounding errors. Evaluation at 0, 1 and 2 suffices for the quadratic dependence on the test ratio. These algebraic tests need not describe actual packings. The proof establishes the general case.

The last comparison uses rational endpoints for the infinite remainder and exact polynomial signs. The limiting root lies strictly between 1.54278453765467285175924130081106951489683808 and that number plus `10^(-44)`. Decimal arithmetic serves only to print approximate roots.

## 한국어 안내

위 명령을 코드 폴더에서 차례로 실행합니다. 외부 패키지는 필요 없습니다. 두 프로그램은 모두 짧은 보조 검산이며 증명 본문은 코드에 의존하지 않습니다.

첫 프로그램은 깊이 2의 오프라인 묶음과 물건 수, 지수 선택의 짧은 예를 확인합니다. U가 있으면 V를 더 작은 U 42개로 대체하고 긴 경로에서 W의 부피를 U 258개로 낮춰 모든 경우를 포괄합니다. U가 없으면 실제 크기로 V와 W의 개수를 모두 따집니다. 두 번째 프로그램은 깊이 1부터 7까지의 식과 올림 오차를 확인합니다. 극한은 무한합의 꼬리와 이차식의 부호를 분수로 계산해 확인합니다.
