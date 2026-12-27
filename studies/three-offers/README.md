# A sharp 80% guarantee for three offers in a chosen order

**세 제안의 최적 관찰 순서와 기댓값 80% 보장**

You see three offers one at a time and must accept or reject each immediately. If choosing after seeing all three would pay 100 points on average, choosing the order in advance and stopping optimally pays at least 80 on average. No larger percentage works for every triple.

세 제안의 값을 하나씩 보고 그 자리에서 결정해야 합니다. 세 값을 모두 보고 고르면 평균 100점을 얻는 상황에서, 관찰 순서를 미리 잘 정하고 언제 멈출지 정하면 평균 80점 이상을 얻습니다. 80%보다 큰 비율을 모든 분포에서 보장할 수는 없습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Sharp guarantee for optimal stopping |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal, ran the AI and publishes the result. The AI found the proof. Yeo does not claim credit for the proof. |
| Computer checks | The proof uses integer arithmetic to check nonnegative coefficients of seven polynomials on each of seven regions. A second calculation recovers all 3,528 degree-six coefficients by rational differences and rechecks the signs at degree twelve. Finite examples and numerical searches are diagnostic only. |
| Second AI review | Yes. Claude Opus 5.6 reviewed the proof on 26 December 2026. It re-derived the reduction from arbitrary distributions to finite ones, the treatment of the third variable, the removal of the middle constraints and the claim that the seven cases cover the whole range, and found no gap. It wrote its own symbolic program from the definitions, which confirmed the final polynomial and all signs in the seven cases. A separate numerical search for a counterexample from 146 starting points did not go below 0.80001. It did not assess priority. |
| Lean proof | The whole theorem. The 4/5 guarantee and its sharpness (Theorem 1) are proved in Lean 4 with Mathlib. The Lean kernel and the separate checker nanoda accept the proof. The Lean files were written by Claude Opus 5.6, and a second session of the same model checked that the statements match the paper. |
| Human expert review | None yet. |
| Prior work | Agrawal, Sethuraman and Zhang treat offers with at most two values each. Li gives the exact ratio for two unrestricted offers. Section 7.2 of the Evidence Press release asks whether the guarantee drops below 80% at three offers. An AI search found no equivalent result covering three arbitrary laws. This does not establish priority. |

**Scope and limits** The three independent offers are nonnegative with a positive finite expected maximum. Their known distributions may differ and may have infinite support. The player chooses the best of six orders before seeing any values and accepts at most one offer. The guarantee concerns expected payoffs. The four-offer case is left undecided.

## 상태

| | |
|---|---|
| 결과의 종류 | 최적 정지의 정확한 보장 비율 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했으며 결과를 공개합니다. 증명을 찾은 주체는 AI이고 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명의 마지막 단계에서 일곱 영역마다 다항식 일곱 개의 계수가 음이 아님을 정수 연산으로 확인합니다. 별도 검산에서 유리수 차분으로 6차 계수 3,528개를 복원해 대조하고 12차 다항식의 부호도 확인했습니다. 유한 분포 예제와 수치 탐색은 보조 시험입니다. |
| 다른 AI의 검토 | 있음. 2026년 12월 26일 Claude Opus 5.6이 증명을 검토했습니다. 임의의 분포를 유한한 분포로 줄이는 단계, 세 번째 변수의 처리, 중간 제약을 정리하는 단계, 일곱 경우가 전체 범위를 덮는다는 주장을 다시 유도했고 빈틈을 찾지 못했습니다. 정의에서 출발해 따로 짠 기호 계산으로 마지막 다항식과 일곱 경우의 부호를 모두 확인했습니다. 출발점 146개에서 반례를 찾는 수치 탐색도 했지만 비율은 0.80001 아래로 내려가지 않았습니다. 최초 여부는 판단하지 않았습니다. |
| Lean 증명 | 정리 전체를 증명했습니다. 80% 보장과 이 비율을 더 높일 수 없다는 것(정리 1)을 Lean 4와 Mathlib로 증명했습니다. Lean과, 따로 만든 검사기 nanoda가 모두 통과시켰습니다. Lean 파일은 Claude Opus 5.6이 썼고, 같은 모델의 다른 세션이 Lean 문장과 논문이 같은 뜻인지 확인했습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | Agrawal, Sethuraman, Zhang은 각 제안이 두 값 이하를 내는 경우를 다뤘습니다. Li는 임의의 두 제안에 대해 정확한 비율을 구했습니다. Evidence Press의 공개본 7.2절은 세 제안에서 80%가 깨지는지 묻습니다. AI가 확인한 문헌에서 임의의 세 분포에 대한 같은 결론을 찾지 못했습니다. 이 조사로 선취권을 판단할 수 없습니다. |

**적용 범위와 한계** 세 값은 서로 독립이고 음이 아니며 최댓값의 기댓값은 양수이고 유한합니다. 미리 아는 세 분포는 서로 달라도 되고 가능한 값이 무한히 많아도 됩니다. 여섯 순서 중 최선을 택해 최대 하나를 받습니다. 보장 대상은 기댓값입니다. 네 제안에 대한 결론은 내리지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Three-Offer-Prophet-Inequality-EN-HJ-Yeo.pdf), [Korean](paper/Three-Offer-Prophet-Inequality-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Three-Offer-Prophet-Inequality-EN-HJ-Yeo.tex](paper/Three-Offer-Prophet-Inequality-EN-HJ-Yeo.tex), [Three-Offer-Prophet-Inequality-KO-HJ-Yeo.tex](paper/Three-Offer-Prophet-Inequality-KO-HJ-Yeo.tex) |
| Code and data / 코드와 자료 | [code](code/) |
| Lean proof / Lean 증명 | [lean](lean/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/three-offers), [Korean](https://hyeongjunyeo.vercel.app/math/three-offers) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B verify.py
python -B crosscheck.py
python -B examples.py
# in code/review
python -B check_certificate.py
python -B search_minimum.py
```

Run each group in the directory indicated. Keep assertions enabled. The review programs use SymPy, NumPy and SciPy. See the [check instructions](code/README.md) for dependencies, expected output and limits.

각 명령은 표시한 폴더에서 실행하세요. 검산할 때는 Python의 검증문을 켜 두세요. 별도 검토 코드에는 SymPy, NumPy, SciPy가 필요합니다. [검산 안내](code/README.md)에서 실행 환경과 결과를 해석하는 방법을 확인할 수 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
