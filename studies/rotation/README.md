# Can a small tilt help?

**조금 돌려도 유지되는 최고점**

Starting at any of the eight winning eleven-square layouts, every sufficiently small change lowers the product, even if tiles may turn, move and resize.

11개짜리 최적 배치에서는 조각을 조금씩 돌리고 옮기고 크기까지 바꿔도, 원래와 다른 배치라면 점수가 내려갑니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Local result |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. They verify the weights for sample sizes and one six-square example. |
| Second AI review | Partial. Claude Fable 5.2 answered targeted questions and contributed ideas while the proof was being developed. It did not review the finished paper. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** A better layout far away, or with larger rotations, is not ruled out.

## 상태

| | |
|---|---|
| 결과의 종류 | 작은 변화에서 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 여러 크기에서 가중치를 확인하고 정사각형 6개짜리 예 하나를 검산합니다. |
| 다른 AI의 검토 | 일부. 증명을 만드는 동안 Claude Fable 5.2가 정해진 질문에 답하고 아이디어를 보탰습니다. 완성한 논문을 따로 검토하지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 전혀 다른 배치나 큰 회전으로 더 높은 점수를 얻을 수 있는지는 남아 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/rotation.pdf), [Korean](paper/Rotation-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/Rotation-KO-HJ-Yeo.tex`, `paper/rotation.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/rotation), [Korean](https://hyeongjunyeo.vercel.app/math/rotation) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=22s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=20s) |

## Run the checks / 검산

```sh
# in code
python -B check_rotation.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
