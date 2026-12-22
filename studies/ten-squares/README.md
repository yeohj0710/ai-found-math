# Can tilting one of ten squares push the sum above 3?

**정사각형 10개 중 하나만 돌리면 합이 3을 넘을까?**

If the tilted square is at most 1/6 or at least 57.3% as wide as the box, the total cannot exceed 3. The gap between those sizes remains open.

한 조각의 변이 상자 너비의 1/6 이하이거나 57.3% 이상이면 그 조각을 돌려도 합은 3을 넘지 못합니다. 그 사이에서는 아직 답을 모릅니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Partial result |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The checker verifies 237 polynomial identities and 26,112 combinations. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** The first paper proves the projection condition. The follow-up narrows the possible side length s of a tilted square in a counterexample to 1/6 < s < 0.573. With at most one tilt, the sum is always below 37/12. Whether it can exceed 3, and what happens with multiple tilts, remain open here.

## 상태

| | |
|---|---|
| 결과의 종류 | 부분 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 다항식 항등식 237개와 조합 26,112개를 검산합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 아래 첫 원고는 배치 조건을 증명합니다. 후속 논문에서는 기울인 조각의 변을 s라 할 때 필요한 범위를 1/6 < s < 0.573으로 좁혔습니다. 한 조각만 회전할 수 있으면 언제나 합이 37/12 미만입니다. 합이 3을 넘는 배치의 존재 여부와 여러 조각을 회전하는 문제는 남아 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/TenSquares-EN-HJ-Yeo.pdf), [Korean](paper/TenSquares-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/TenSquares-EN-HJ-Yeo.tex`, `paper/TenSquares-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/ten-squares), [Korean](https://hyeongjunyeo.vercel.app/math/ten-squares) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=101s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=94s) |

## Run the checks / 검산

```sh
# in code
python -B verify.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
