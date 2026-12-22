# When popular winners leave voters unrepresented

**모두 높은 지지율로 당선돼도 대표가 없는 유권자들**

Even when every winner has more than two thirds approval, checking weak span-wise justified representation is coNP-complete.

모든 당선자가 유권자 3분의 2 넘게 지지를 받아도, 대표를 얻지 못한 집단이 있는지 확인하기는 여전히 어렵습니다. 약한 범부문 정당대표성 검사가 coNP 완전임을 증명했습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Complexity proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. The program tests the reduction on every labelled graph with up to five vertices. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** This draft addresses Definition 4 and the conjecture on page 11 of Aziz and Lee. It concerns the verification of a given committee, not every election rule.

## 상태

| | |
|---|---|
| 결과의 종류 | 계산 복잡도 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 꼭짓점이 5개 이하인 모든 그래프에서 환원을 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** Aziz와 Lee의 정의 4와 11쪽 추측을 다룬 연구 초안입니다. 이미 정해진 당선자 명단을 검사합니다. 선거 결과를 정하는 모든 방법에 관한 결론은 아닙니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Weak-SW-JR-EN-HJ-Yeo.pdf), [Korean](paper/Weak-SW-JR-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/Weak-SW-JR-EN-HJ-Yeo.tex`, `paper/Weak-SW-JR-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/weak-sw-jr), [Korean](https://hyeongjunyeo.vercel.app/math/weak-sw-jr) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check_weak_jr.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
