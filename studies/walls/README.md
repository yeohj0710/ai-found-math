# What if all ten squares tilt by at least 12°?

**정사각형 10개를 모두 12도 이상 기울이면?**

Even with different sizes and orientations, the side lengths sum to at most 3. The gaps along the walls set the limit.

각 조각의 크기와 방향을 다르게 정해도 변 길이의 합은 3을 넘지 못합니다. 상자 벽을 따라 남는 빈틈이 한계를 정합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Partial result |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Constant comparisons only. The program checks the numerical cutoffs with exact fractions. The geometric argument is in the paper. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** These conditions are necessary. Passing all four tests does not guarantee a sum above 3. With nine parallel pieces the tests hold automatically, so the one-tilt analysis instead bounds the size of the tenth square.

## 상태

| | |
|---|---|
| 결과의 종류 | 부분 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 상수 비교만 맡습니다. 프로그램이 기준 각도를 정확한 분수로 확인하고, 기하 논증은 논문에 있습니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 네 조건을 모두 만족해도 합이 3을 넘는다는 보장은 없습니다. 9개를 평행하게 두고 하나만 기울이면 각도 조건을 자동으로 만족합니다. 이 경우는 열 번째 조각의 크기를 따로 살펴야 합니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/BoundaryTilts-EN-HJ-Yeo.pdf), [Korean](paper/BoundaryTilts-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/BoundaryTilts-EN-HJ-Yeo.tex`, `paper/BoundaryTilts-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/walls), [Korean](https://hyeongjunyeo.vercel.app/math/walls) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=127s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=117s) |

## Run the checks / 검산

```sh
# in code
python -B verify_walls.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
