# Peaks in the counts of independent sets by size

**그래프의 독립집합 개수에 나타나는 극댓값**

Count ways to select points without taking neighbours together. As the selection size grows, the count can fall and rise again. We bound how often deep dips can occur in a family of graphs.

서로 연결된 점을 함께 고르지 않을 때, 고르는 점 수를 늘리면 선택 방법이 줄었다 다시 늘 수 있습니다. 특정 그래프에서 이런 깊은 굴곡이 얼마나 자주 나타날 수 있는지 밝혔습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching orders |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. They verify finite examples of separated peaks. |
| Second AI review | Partial. Claude Fable 5.2 answered targeted questions and contributed ideas while the proof was being developed. It did not review the finished paper. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Between consecutive selected peaks the count must fall to at most half the smaller height. The best upper bound without a depth condition remains open here.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한과 하한 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 떨어진 봉우리가 나오는 유한한 예를 확인합니다. |
| 다른 AI의 검토 | 일부. 증명을 만드는 동안 Claude Fable 5.2가 정해진 질문에 답하고 아이디어를 보탰습니다. 완성한 논문을 따로 검토하지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 두 봉우리 사이에서 낮은 쪽 높이의 절반 이하로 내려가야 따로 셉니다. 이 조건을 없앴을 때의 최적 상한은 남아 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/peaks.pdf), [Korean](paper/Peaks-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/Peaks-KO-HJ-Yeo.tex`, `paper/peaks.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/peaks), [Korean](https://hyeongjunyeo.vercel.app/math/peaks) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=82s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=77s) |

## Run the checks / 검산

```sh
# in code
python -B check.py
python -B check_partial.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
