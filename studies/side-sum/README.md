# A tilted square and the sum of sides

**한 조각의 회전과 변 길이의 합**

For 17 parallel squares in a unit box the largest sum of side lengths is 4. One arbitrarily small tilt permits a layout with a sum above 4.

한 변이 1인 상자에 정사각형 17개를 나란히 넣으면 변 길이의 합은 최대 4입니다. 한 조각만 아주 조금 기울여도 4를 넘는 배치를 만들 수 있습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Lower bound |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. They verify the constructions at sample angles with exact arithmetic. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** This supplies a lower bound. The exact maximum and the unrestricted ten-square problem remain open here. The least possible threshold is unknown here.

## 상태

| | |
|---|---|
| 결과의 종류 | 하한 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 표본 각도에서 배치를 정확한 산술로 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 실제로 가능한 합의 하한입니다. 회전을 허용한 최댓값이나 10개 문제 전체를 해결한 결과는 아닙니다. 16이 가능한 가장 작은 기준인지는 모릅니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/SideSum-EN-HJ-Yeo.pdf), [Korean](paper/SideSum-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/SideSum-EN-HJ-Yeo.tex`, `paper/SideSum-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/side-sum), [Korean](https://hyeongjunyeo.vercel.app/math/side-sum) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=93s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=87s) |
| Interactive figure / 직접 돌려 보기 | [English](https://hyeongjunyeo.vercel.app/en/proofs/sum), [Korean](https://hyeongjunyeo.vercel.app/proofs/sum) |

## Run the checks / 검산

```sh
# in code
python -B check_sum.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
