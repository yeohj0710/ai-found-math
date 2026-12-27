# Sharp false discovery rates for Gaussian BH with a lower eigenvalue bound

**상관행렬의 최소 고윳값과 가우시안 BH 검정의 최대 거짓 발견률**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Let D = log(1/q). If the least eigenvalue is at least λ with 0 < λ < 1 and λD/(log D)² tending to infinity, the worst false discovery rate of Gaussian Benjamini-Hochberg testing is asymptotic to q√(D/π) for right-sided tests and half that for two-sided tests. The number of tests, signals and common factors can grow without restriction.

D = log(1/q)로 둡니다. 상관행렬의 최소 고윳값이 λ 이상이고 0 < λ < 1, λD/(log D)²이 무한대로 가면 가우시안 BH 검정의 최대 거짓 발견률은 오른쪽 단측에서 q√(D/π)에, 양측에서 그 절반에 점근합니다. 검정 수, 신호 수, 공통 요인 수에 제한이 없습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Sharp asymptotic equivalent |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proof. Yeo does not claim credit for it. |
| Computer checks | The proof is analytic. A short Python program checks the telescoping, Gaussian and square-completion identities on finite rational inputs. No part of the proof depends on the program. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived the proof of Theorem 1 from the English text. It found one wrong denominator in a geometric series in Section 6. The correction does not change the theorem or its constant, and both editions include it. GPT-6.3 Astra readers in Codex had checked the separate steps. In a separate session Claude Opus 5.6 went through the whole English proof once more, less closely for Theorem 4 and Corollary 5, and found no further error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | Wei asked in Section 7 of his paper for the worst rate at unrestricted signal counts when the least eigenvalue is bounded below, and proved the sharp rate for a fixed number of common factors. This study answers the question with the same constant. The search found no earlier answer. No priority claim is made. |

**Scope and limits** The supremum is taken over finite Gaussian populations separately at each level. The result leaves the unrestricted leading constant open. A separate sharp high-threshold bound permits any positive eigenvalue bound below one. The singular-vector corollary requires convex survival sets.

## 상태

| | |
|---|---|
| 결과의 종류 | 최대 거짓 발견률의 점근식 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 만들었고, 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 이론 계산으로 완결됩니다. 파이썬으로 유한한 유리수 입력에서 합의 소거, 가우시안 계산, 완전제곱 항등식을 확인했습니다. 증명은 코드에 의존하지 않습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 정리 1의 증명을 다시 유도했습니다. 6절의 등비급수에서 분모 하나가 틀린 것을 찾았고, 고쳐도 정리와 상수는 그대로입니다. 두 언어판에 모두 반영했습니다. 앞서 Codex의 GPT-6.3 Astra 검토자들이 단계별로 확인했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 한 번 더 따라갔고 다른 오류를 찾지 못했습니다. 정리 4와 따름정리 5는 덜 꼼꼼히 봤습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | Wei는 공통 요인 수를 고정했을 때의 정확한 최댓값을 증명했고, 논문 7절에서 최소 고윳값에 하한이 있고 신호 수에 제한이 없으면 어떻게 되는지 물었습니다. 이 연구는 그 물음에 같은 상수로 답합니다. 앞선 답은 조사에서 찾지 못했습니다. 최초라고 주장하지 않습니다. |

**적용 범위와 한계** 각 수준에서 유한한 가우스 검정 모형 전체의 최댓값(상한값)을 구합니다. 상관에 제한이 없을 때의 상수는 풀지 못했습니다. 높은 문턱에서의 기여만 따로 보면 최소 고윳값의 하한이 0과 1 사이인 모든 경우에 같은 상수를 얻습니다. 특이 공분산에 관한 따름정리에는 볼록집합 조건이 필요합니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Gaussian-BH-Eigenvalue-EN-HJ-Yeo.pdf), [Korean](paper/Gaussian-BH-Eigenvalue-KO-HJ-Yeo.pdf) |
| Source / 원본 | [paper.typ](paper/paper.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/gaussian-bh-eigenvalue), [Korean](https://hyeongjunyeo.vercel.app/math/gaussian-bh-eigenvalue) |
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
