# Nine squares with four side by side

**정사각형 9개 중 4개를 나란히 놓을 때의 최대 합**

Nine parallel squares in a unit box can reach a total side length of 3. If four must have non-overlapping projections on one axis, the exact maximum falls to 17/6.

한 변이 1인 상자에 정사각형 9개를 평행하게 놓으면 변의 합은 최대 3입니다. 가로나 세로로 네 조각의 그림자가 겹치지 않아야 한다면 최댓값은 정확히 17/6입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The checker verifies an integer certificate with 27,229 end cases. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** The sharp value 17/6 applies to nine squares under the projection condition. Add a tenth square and allow only that one to tilt, and the sum stays strictly below 37/12. The exact maximum for ten is still unknown here.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 끝 갈래 27,229개로 된 정수 인증서를 검산합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 17/6은 이 조건을 둔 9개의 정확한 최댓값입니다. 한 조각을 더 넣고 그 조각만 기울일 수 있으면 합은 항상 37/12 미만입니다. 10개에서 달성할 수 있는 정확한 최댓값은 아직 모릅니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/FourChain-EN-HJ-Yeo.pdf), [Korean](paper/FourChain-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/FourChain-EN-HJ-Yeo.tex`, `paper/FourChain-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/four-chain), [Korean](https://hyeongjunyeo.vercel.app/math/four-chain) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=104s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=98s) |

## Run the checks / 검산

```sh
# in code
python -B verify_four.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
