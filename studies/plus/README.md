# Counting optimal layouts for ten and eleven squares

**정사각형 10개와 11개의 최적 배치 수**

Infinitely many layouts maximize the product of side lengths for ten axis-aligned squares. For eleven squares, exactly eight layouts do.

변이 상자와 평행할 때 변 길이의 곱을 최대로 만드는 배치는 정사각형이 10개면 무한히 많고, 11개면 정확히 8가지입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. They test the published examples, algebraic identities and small grids. |
| Second AI review | Yes. Claude Opus 5.5 read the original proof note and the checking code on 20 December 2026 and found no error that changes the result. It did not run the programs. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** All edges stay parallel to the box. We count distinct positions in a fixed box, ignoring labels on equal squares.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 공개한 예시, 항등식과 작은 격자를 확인합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.5가 2026년 12월 20일에 처음 쓴 증명 글과 검산 코드를 읽었고, 결과가 바뀔 오류를 찾지 못했습니다. 프로그램을 직접 돌리지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 모든 변이 상자와 평행해야 합니다. 상자를 돌리거나 뒤집어 위치가 달라지면 따로 세고, 같은 조각끼리 번호만 바꾸면 한 가지로 셉니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/packing.pdf), [Korean](paper/packing-ko.pdf) |
| Source / 원본 | `paper/packing-ko.tex`, `paper/packing.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/plus), [Korean](https://hyeongjunyeo.vercel.app/math/plus) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI), [English](https://www.youtube.com/watch?v=BeogouktTWo) |
| Interactive figure / 직접 움직여 보기 | [English](https://yeohj0710.github.io/packing-products/?lang=en), [Korean](https://yeohj0710.github.io/packing-products/) |

## Run the checks / 검산

```sh
# in code
python -B check.py
python -B scan.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
