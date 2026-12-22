# Preserving representation one swap at a time

**위원을 한 명씩 바꿔도 대표성을 지키는 조건**

We reduced the sufficient group size multiplier during committee changes from 4 to about 2.618.

위원 교체 중에 대표성을 보장할 집단의 최소 인원 기준을 기존 4배에서 약 2.618배로 낮췄습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Improved upper bound |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. The program tests 3,273 small instances. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Compared with Theorem 3.9 of Dong et al. Whether 2 suffices remains open here. The swap bound does not guarantee an efficient algorithm for finding violations.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한 개선 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 작은 사례 3,273건을 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** Dong 등 정리 3.9와 비교했습니다. 계수 2로도 충분한지는 미해결입니다. 교체 횟수의 상한이 위반 집단을 빠르게 찾는 알고리즘을 보장하지는 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/EJR-EN-HJ-Yeo.pdf), [Korean](paper/EJR-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/EJR-EN-HJ-Yeo.tex`, `paper/EJR-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/ejr), [Korean](https://hyeongjunyeo.vercel.app/math/ejr) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
