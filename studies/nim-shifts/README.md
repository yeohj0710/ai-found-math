# When adding stones preserves the winner in seven-pile Nim

**돌 7무더기 게임의 승패 보존 조건**

In exact slow 2-Nim with seven piles, any nonzero sorted addition that preserves the winner for every starting position must increase all seven piles.

돌을 더해도 모든 시작 상황에서 승패가 그대로이려면, 돌을 하나라도 더하는 순간 일곱 무더기 모두에 더해야 합니다. 가장 작은 무더기를 그대로 두는 방법은 없습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Partial result |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The program verifies the finite certificate in the paper. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Increasing every pile is necessary. If the last two increments agree and the shift preserves outcomes, optimal play lasts half the total increment longer. The general duration question remains open here.

## 상태

| | |
|---|---|
| 결과의 종류 | 부분 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 논문에 실린 유한한 인증서를 검산합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 모두 늘려야 한다는 필요조건입니다. 가장 큰 두 무더기에 같은 수를 더하면서 승패를 항상 보존하면 최적 수순은 추가한 돌 수의 절반만큼 길어집니다. 두 증가량이 다른 경우는 아직 일부만 해결했습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/NimShifts-EN-HJ-Yeo.pdf), [Korean](paper/NimShifts-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/NimShifts-EN-HJ-Yeo.tex`, `paper/NimShifts-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/nim-shifts), [Korean](https://hyeongjunyeo.vercel.app/math/nim-shifts) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check_nim.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
