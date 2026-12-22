# An optimal two-vehicle schedule for MKT05

**운반 로봇 두 대의 최단 생산 일정**

For MKT05 we improved the published schedule from 286 to 285 time units and independently proved that no schedule can finish sooner.

생산 일정 문제 MKT05에서 기존 논문에 실린 완료 시간 286을 285로 줄였습니다. 285보다 빨리 끝낼 수 없다는 하한도 별도로 증명했습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Minimum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The verifier enumerates 648 routes for the lower bound and checks the schedule. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** This result uses the MKT05 file distributed with Table 8 of Albrecht et al. Their schedule informed the search. No final return is required. The value applies only to this instance and model.

## 상태

| | |
|---|---|
| 결과의 종류 | 최솟값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 경로 648개를 세어 하한을 구하고 일정을 확인합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** Albrecht 등 논문 표 8과 함께 공개한 MKT05 입력 파일을 사용했습니다. 기존 일정의 일부를 출발점으로 삼았습니다. 마지막 공정이 끝난 뒤 출발지로 돌아갈 필요가 없는 조건입니다. 다른 입력이나 공장에는 같은 값이 적용되지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/MKT05-EN-HJ-Yeo.pdf), [Korean](paper/MKT05-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/MKT05-EN-HJ-Yeo.tex`, `paper/MKT05-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/mkt05), [Korean](https://hyeongjunyeo.vercel.app/math/mkt05) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B fetch_inputs.py
python -B verify_mkt05.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
