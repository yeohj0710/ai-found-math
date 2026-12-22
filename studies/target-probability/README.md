# Choosing Success Probabilities for Targets and Promises

**목표 달성 확률의 선택과 최적 마감일**

If a team has even odds of finishing by Friday, should it promise Friday delivery? We derive an exact test for when separating the dates lowers expected cost.

팀이 금요일까지 끝낼 가능성이 50%라면 고객에게도 금요일을 약속해야 할까요? 두 날짜를 나눌 때 기대비용이 줄어드는 조건을 증명했습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Optimality criterion |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, proposed the question and the deadline example, ran the AI and publishes the result, without claiming credit for the proof. |
| Computer checks | Tests only. The proof does not depend on them. The program checks 231 parameter combinations and two extreme cases. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Completion responds affinely to the two dates. Early and late costs are each proportional to time. The numbers are illustrative. Run verify.py in the source archive to check 231 parameter combinations.

## 상태

| | |
|---|---|
| 결과의 종류 | 최적 조건 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 질문과 마감일 사례를 제안하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 매개변수 조합 231개와 극단 사례 두 개를 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 일정 변경이 완료 시점에 선형으로 작용하고 조기 완료와 지연 비용이 각각 시간에 비례한다고 가정했습니다. 수치는 실제 기업의 기록이 아닙니다. 첨부 파일의 verify.py로 231가지 조건을 검산할 수 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Targets-EN-HJ-Yeo.pdf), [Korean](paper/Targets-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/paper.typ` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/target-probability), [Korean](https://hyeongjunyeo.vercel.app/math/target-probability) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B verify.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
