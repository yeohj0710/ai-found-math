# The maximum side sum at a common orientation

**같은 각도로 기울인 정사각형의 변 길이 합**

For any number of mutually parallel squares, the largest side sum requires alignment with the container. No nonzero common tilt can tie it, even if all sizes and positions change.

정사각형끼리 서로 평행하면 몇 개를 놓든 상자의 변과 나란히 놓을 때 변 길이의 합이 가장 큽니다. 상자에 대해 함께 기울이면 크기와 위치를 다시 정해도 최댓값에 도달할 수 없습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. They test rational inequalities and sample shifts. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Even ten independently chosen signed angles between 9.75 and 10.25 degrees give a sum below 2.9991. The unrestricted ten-piece case remains open here. AI-assisted draft with no external review.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 유리수 부등식과 표본 이동을 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 각도가 서로 달라도 모두 같은 방향으로 9.75도에서 10.25도 사이로 기울인 10개는 합이 2.9991보다 작습니다. 열 조각의 각도를 아무렇게나 정할 때의 최댓값은 아직 모릅니다. AI와 함께 작성한 외부 심사 전 원고입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/CommonAngle-EN-HJ-Yeo.pdf), [Korean](paper/CommonAngle-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/CommonAngle-EN-HJ-Yeo.tex`, `paper/CommonAngle-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/common-angle), [Korean](https://hyeongjunyeo.vercel.app/math/common-angle) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check_common.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
