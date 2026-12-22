# From five to thirty equilateral triangles

**정삼각형 5개부터 30개까지**

For 5, 6 and 12 equilateral triangles the side products beat the reference table by 6.68%, 1.03% and 16.32%.

정삼각형 5개, 6개, 12개의 변 길이 곱을 당시 공개표보다 각각 6.68%, 1.03%, 16.32% 높였습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Lower bound |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. Exact arithmetic checks 26 layouts and the bounds for fixed orientations. |
| Second AI review | Yes. Claude Opus 5.5 read the original proof note and the checking code on 20 December 2026 and found no error that changes the result. It did not run the programs. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Upper bounds for 5, 6 and 12 fix orientations and separation constraints. Unrestricted maxima remain unresolved here.

## 상태

| | |
|---|---|
| 결과의 종류 | 하한 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 정확한 산술로 배치 26개와 방향을 고정한 상한을 검산합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.5가 2026년 12월 20일에 처음 쓴 증명 글과 검산 코드를 읽었고, 결과가 바뀔 오류를 찾지 못했습니다. 프로그램을 직접 돌리지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 5개, 6개, 12개의 상한은 방향과 조각을 분리하는 조건을 고정할 때만 적용됩니다. 모든 방향을 허용한 최댓값은 모릅니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/tri.pdf), [Korean](paper/Triangles-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/tri.tex`, `paper/Triangles-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/tri), [Korean](https://hyeongjunyeo.vercel.app/math/tri) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=66s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=63s) |

## Run the checks / 검산

```sh
# in code
python -B verify.py
python -B dual.py
python -B families.py
python -B test_negative.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
