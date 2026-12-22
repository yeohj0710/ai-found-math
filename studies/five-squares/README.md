# Five squares in a unit square have a maximum side product of 1/108, even with rotation

**정사각형 5개를 자유롭게 돌려도 변 길이 곱은 최대 1/108**

Five squares in a unit square have a maximum side product of 1/108, even with independent rotations. Every optimal arrangement aligns all five with the box.

한 변이 1인 정사각형 안에 정사각형 5개를 넣을 때, 변 길이의 곱은 최대 1/108입니다. 각 조각을 마음대로 돌릴 수 있어도 하나라도 기울이면 최댓값에 이르지 못합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The checker verifies an integer certificate with 8,792 end cases. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** The proof establishes optimality of the 2019 Math Magic construction under arbitrary rotations. In a fixed box with equal pieces unlabelled, the four families correspond to the side occupied by the large pair. The paper gives the full range of motion in each family.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 끝 갈래 8,792개로 된 정수 인증서를 검산합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 2019년 Math Magic에 실린 배치가 자유 회전에서도 최적임을 증명했습니다. 상자를 고정하고 같은 크기의 조각을 구분하지 않으면 큰 두 조각이 놓인 변에 따라 최적 배치가 네 부류로 나뉩니다. 각 부류에서 조각을 움직일 수 있는 범위도 구했습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/FiveSquares-EN-HJ-Yeo.pdf), [Korean](paper/FiveSquares-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/FiveSquares-EN-HJ-Yeo.tex`, `paper/FiveSquares-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/five-squares), [Korean](https://hyeongjunyeo.vercel.app/math/five-squares) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=qyPA5SuW61Y), [English](https://www.youtube.com/watch?v=qnBjStabJ4U) |

## Run the checks / 검산

```sh
# in code
python -B verify.py
python -B test_five.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
