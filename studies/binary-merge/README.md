# Tight approximation bounds for binary pair merges

**이진 문자열 병합 후 토큰 수의 최적 근사율**

We give matching bounds on the approximation ratio for the number of tokens left in both merge models of Conjecture 38. The lower bound assumes the Exponential Time Hypothesis (ETH).

이진 문자열을 압축한 뒤 남는 토큰 수에 대해 추측 38의 두 병합 방식에서 최적 근사율의 상한과 하한을 제시합니다. 하한은 지수 시간 가설(ETH)을 가정합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching orders |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. Three programs test lemmas, counterexamples and the construction on small inputs. |
| Second AI review | Partial. Claude Opus 5.5 examined two questions about Lemmas 4 and 10 from an excerpt and found no counterexample. Its review of the full paper did not finish. The AI that found the proof also re-derived the lower bound in a shorter form. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** This covers both variants in Conjecture 38 of Baliga, Xie and Byju. Replace all nonoverlapping matches from left to right, or choose a subset. The lower bound need not hold separately for each fixed budget. The result does not measure language model speed.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한과 하한 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 프로그램 세 개가 작은 입력에서 보조정리, 반례와 구성을 확인합니다. |
| 다른 AI의 검토 | 일부. Claude Opus 5.5가 발췌본에서 보조정리 4와 10에 관한 두 질문을 검토했고 반례를 찾지 못했습니다. 논문 전체 검토는 끝내지 못했습니다. 증명을 찾은 AI가 하한을 더 짧게 다시 유도하기도 했습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** Baliga, Xie, Byju의 추측 38이 다룬 두 방식에 적용됩니다. 선택한 쌍을 왼쪽부터 겹치지 않게 모두 바꾸거나 일부만 바꿀 수 있습니다. 예산을 하나씩 고정해도 같은 하한이 성립한다는 뜻은 아닙니다. 실제 언어 모델의 처리 속도는 다루지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Binary-Merge-Approximation-EN-HJ-Yeo.pdf), [Korean](paper/Binary-Merge-Approximation-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/Binary-Merge-Approximation-EN-HJ-Yeo.tex`, `paper/Binary-Merge-Approximation-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/binary-merge), [Korean](https://hyeongjunyeo.vercel.app/math/binary-merge) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=R8mNjZTycdo), [English](https://www.youtube.com/watch?v=d3f_KjsehdM) |

## Run the checks / 검산

```sh
# in code
python -B check.py
python -B construction.py
python -B challenge.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
