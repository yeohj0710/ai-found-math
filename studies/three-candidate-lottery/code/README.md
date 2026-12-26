# Exact checks for three-candidate metric voting

The proofs stand on their own. This program checks algebraic identities, rational bounds, a rounding inequality and one finite election. Its output is not needed to apply the theorems.

## Commands

Use Python 3.12 with SymPy 1.14.0. From this directory, install the dependency once if needed and run the check with assertions enabled.

~~~sh
python -m pip install sympy==1.14.0
python -B verify.py
~~~

On Windows with Python 3.12 selected by the Python launcher, the same commands are

~~~powershell
py -3.12 -m pip install sympy==1.14.0
py -3.12 -B verify.py
~~~

The check takes no arguments and reads no input files. It uses a single process, needs no network after installation and requires no compilation. It ran in under a minute with Python 3.12.10. Do not use `-O`. A successful run ends with `All checks passed.` Compare the lines with [expected/verify.txt](expected/verify.txt). The decimal values are for display. The tests use exact arithmetic.

| Paper | Checks |
|---|---|
| Section 1 | Recover the six distance witnesses from rankings. Check every three-edge detour, the maximum gap and the cost increments. |
| Sections 2 to 4 | Rebuild the comparison matrices and all 20 triples. Check the fixed-weight identity, the table, the square completion, the root interval and the signs at the extremizer. |
| Sections 5 to 7 | Differentiate the probabilities and the three transfers. Check the integer deviation identities and both rounding rules. For the strengthened rule the expressions are affine in each of the two variable groups separately. Testing all pairs of polygon vertices and rectangle corners suffices. |
| Sections 8 and 9 | Verify the two polynomial remainders modulo 13, the determinant for rational independence, the Hessian in both coordinate systems and the covering-radius identities. |
| Section 10 | Reconstruct the three regions in Section 5.3 of Charikar and Ramakrishnan. Check both stationary points and the exact signs along the stated directions. |
| Example on pages 1 and 6 | Generate six cost rows directly from distances for 40 voters. Compare all 617,716 ticket-count vectors of sum 1,110 with the proposed optimum 75/37. Four attain it. |

In the triple table `h` denotes the second share, written $s$ in the paper. The enumeration is a regression test for one profile. It establishes no general threshold on $K$.

## Rebuilding the papers

Each TeX file is self-contained, including its references. We used Tectonic 0.17.0. In a working copy of the `paper` directory, place the four static files `Pretendard-Regular.otf`, `Pretendard-SemiBold.otf`, `Pretendard-Bold.otf` and `Pretendard-ExtraBold.otf` from the [Pretendard distribution](https://github.com/orioncactus/pretendard/releases) next to the Korean source. Then run

~~~sh
tectonic Three-Candidate-Lottery-EN-HJ-Yeo.tex
tectonic Three-Candidate-Lottery-KO-HJ-Yeo.tex
~~~

Tectonic may download TeX resources on the initial build. If the resources are already cached, use `tectonic -C` in place of `tectonic`. The diagram at the study root illustrates Section 9 and is separate from the TeX sources.

## 한국어 실행 안내

Python 3.12와 SymPy 1.14.0을 사용합니다. 이 폴더에서 위 명령을 실행하세요. SymPy가 설치되어 있으면 두 번째 명령만 실행하면 됩니다. `-O` 옵션을 주면 검산에 필요한 단정문이 꺼집니다. 컴파일은 필요 없고 시험 환경에서 1분 안에 끝났습니다. 마지막 줄이 `All checks passed.`인지 확인하고 [예상 출력](expected/verify.txt)과 비교할 수 있습니다.

검산은 순위표에서 거리표와 행렬을 다시 만듭니다. 순위 세 종류의 조합 20개, 최악점에서의 부호, 정수 배정과 반올림, 이차 오차의 계수, 선행 논문의 두 정지점을 확인합니다. 소수는 결과를 읽기 쉽게 표시할 때만 씁니다. 유권자 40명의 예에서는 추첨표 1,110장을 세 후보에게 나누는 617,716가지 배정을 모두 비교합니다. 네 배정이 최솟값 75/37을 달성합니다. 일반 정리의 증명은 이 예나 검산 결과에 의존하지 않습니다.

각 논문의 참고문헌은 TeX 파일에 들어 있습니다. `paper` 폴더의 사본에 위에 적은 프리텐다드 정적 글꼴 네 개를 놓고 두 빌드 명령을 실행하면 됩니다. 한국어판만 이 글꼴을 사용합니다.

## Independent checks / 별도 검토

Claude Opus 5.6 wrote two additional checks for the main limit. Install SymPy, NumPy and SciPy. From this directory use the following commands.

~~~sh
python -m pip install sympy==1.14.0 numpy scipy
cd review
python -B check_algebra.py
python -B check_numeric.py
~~~

The algebra check reports two true identities in each of four rows, verifies equation (5) and the derivative of g, and inspects two stationary points. The numerical check compares 40 instances with a linear program and searches eight list sizes. Its printed lower bounds are numerical estimates. The reviewer did not re-derive the exact second-order formula.

두 검토 프로그램은 주정리의 극한을 확인합니다. 기호 계산은 네 행에서 각각 두 항등식을 대조하고 식 (5), g의 도함수, 두 정지점을 확인합니다. 수치 계산은 40가지 사례를 선형계획과 대조하고 명단 길이 여덟 가지를 탐색합니다. 수치로 구한 하계는 추정값입니다. 검토자는 이차항의 정확한 공식까지 다시 유도하지는 않았습니다.
