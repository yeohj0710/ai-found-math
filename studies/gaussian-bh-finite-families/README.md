# The worst Gaussian BH false discovery rate for a growing number of tests

**검정 수에 따른 가우스 BH 절차의 최대 거짓발견률**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For m jointly Gaussian tests at BH level q, the maximum possible false discovery rate is asymptotic to q√(log m)/(2√π) for one-sided tests and half that for two-sided tests when m grows and log m = o(√log(1/q)). The order q√(log(2m)) continues through log m = O(√log(1/q)). The upper bound allows any correlation matrix.

결합정규분포를 따르는 검정 m개에 수준 q로 BH 절차를 씁니다. m이 늘고 log m = o(√(log(1/q)))이면 거짓발견률의 최댓값은 단측 검정에서 q√(log m)/(2√π)에 가까워지고 양측 검정에서는 그 절반에 가까워집니다. log m = O(√(log(1/q)))까지는 q√(log(2m)) 차수가 그대로 이어집니다. 상한은 어떤 상관행렬에도 성립합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Sharp asymptotic equivalent and matching order bounds |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proof. Yeo does not claim credit for it. |
| Computer checks | Standard-library Python checks 36 signal profiles and 12 rows of analytic factors in the lower example. The proof does not depend on the calculations. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived the full proof, equations (1) to (8) and Sections 2 to 7 with their constants, from the English text and found no error. A GPT-6 reader in Codex had asked for two explicit range conditions, which were added. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | The signal construction for the lower bound starts from Wei. Lei and Dobriban gave lower bounds with a square root of a logarithm. Hoxha gives the order q log(1/q) when the number of tests is unrestricted, in recent preprints that we did not check. The search found no earlier sharp constant for a growing prescribed number of tests under arbitrary correlation. No priority claim is made. |

**Scope and limits** The exact equivalent requires m tending to infinity and q tending to zero in the stated range. Faster dimension growth and the coefficient for unrestricted family size remain unresolved here. No guarantee at a specific fixed nominal level follows.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값의 점근식과 차수가 같은 상한, 하한 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 만들었고, 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 파이썬 표준 라이브러리로 신호 구성 36가지와 하한 식의 계수 12개를 확인했습니다. 증명은 계산에 의존하지 않습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 식 (1)부터 (8)까지와 2절부터 7절까지의 증명을 상수까지 다시 유도했고 오류를 찾지 못했습니다. 그 전에 Codex의 GPT-6 검토자가 적용 범위 두 곳을 분명히 적으라고 해서 반영했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 하한에 쓴 신호 구성은 Wei의 연구에서 출발했습니다. 로그의 제곱근이 들어간 하한은 Lei와 Dobriban이 보였습니다. 검정 수에 제한이 없을 때의 차수 q log(1/q)는 Hoxha의 최근 초안에 있으며 우리가 확인하지는 않았습니다. 정해진 검정 수가 늘어날 때 모든 상관을 허용하고 상수까지 맞춘 앞선 결과는 찾지 못했습니다. 최초라고 주장하지 않습니다. |

**적용 범위와 한계** 정확한 값은 명시한 범위에서 m이 끝없이 커지고 q가 0으로 갈 때의 극한입니다. 검정 수가 더 빨리 늘 때와 검정 수에 제한이 없을 때의 계수는 여기서 정하지 못했습니다. 실제로 쓰는 특정한 q에서 얼마까지 보장된다는 뜻은 아닙니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Gaussian-BH-for-Finite-Families-EN-HJ-Yeo.pdf), [Korean](paper/Gaussian-BH-for-Finite-Families-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Gaussian-BH-for-Finite-Families-EN-HJ-Yeo.typ](paper/Gaussian-BH-for-Finite-Families-EN-HJ-Yeo.typ), [Gaussian-BH-for-Finite-Families-KO-HJ-Yeo.typ](paper/Gaussian-BH-for-Finite-Families-KO-HJ-Yeo.typ), [references.typ](paper/references.typ), [style.typ](paper/style.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/gaussian-bh-finite-families), [Korean](https://hyeongjunyeo.vercel.app/math/gaussian-bh-finite-families) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check.py
```

Keep assertions enabled. The programs use only the Python 3.10+ standard library. See the [check instructions](code/README.md) for expected output and limits.

Python의 검증문을 켠 상태로 실행하세요. Python 3.10 이상이면 별도 패키지 없이 돌아갑니다. 결과를 보는 방법은 [검산 안내](code/README.md)에 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
