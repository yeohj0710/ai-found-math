# How many rules for nine squares?

**아홉 정사각형에 필요한 계산 규칙의 수**

One way to compute the smallest box for nine given squares needs at least 25 rules.

크기가 주어진 정사각형 9개를 담는 가장 작은 상자를 특정 방식으로 계산하려면 적어도 25개의 규칙이 필요합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Lower bound |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The program tests 25 examples and all 300 pairs of them. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** The bound concerns parallel squares and exact minima of convex functions. Sufficiency of 25 is unknown here. The diagram simply illustrates nine tiles.

## 상태

| | |
|---|---|
| 결과의 종류 | 하한 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 예 25개와 그 쌍 300개를 모두 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 변은 평행해야 합니다. 볼록함수의 최솟값으로 나타내는 경우에 한합니다. 25개면 충분한지는 모릅니다. 그림은 아홉 조각의 예입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | No typeset paper. The full argument is in [code/README.md](code/README.md). |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/strategies), [Korean](https://hyeongjunyeo.vercel.app/math/strategies) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=73s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=71s) |

## Run the checks / 검산


Slower or compiled checks:

```sh
# in code
rustc -O check.rs -o check && python -B verify.py check
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
