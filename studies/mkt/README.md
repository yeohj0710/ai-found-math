# Optimal schedules for MKT01, MKT02 and MKT04

**로봇 두 대로 세 생산 일정을 최적화하는 법**

We cut the published MKT04 time from 238 to 236. We also proved that 173 and 124 are optimal for MKT01 and MKT02.

MKT04의 완료 시간을 238에서 236으로 줄였습니다. MKT01과 MKT02의 기존 일정도 각각 173과 124보다 짧아질 수 없음을 증명했습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Minimum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The verifier enumerates machine routes and checks every schedule. The 35-trip minimum for MKT01 also needs a C++ program. |
| Second AI review | None on record. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** These results concern the three instances distributed with Table 8 of Albrecht et al. The MKT01 schedule is theirs. A separate report of 122 for MKT02 did not provide a schedule, so the discrepancy remains unexplained.

## 상태

| | |
|---|---|
| 결과의 종류 | 최솟값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 운반 경로를 모두 세고 일정을 하나하나 확인합니다. MKT01의 최소 운반 35회에는 C++ 프로그램도 필요합니다. |
| 다른 AI의 검토 | 기록 없음. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** Albrecht 등의 논문 표 8과 함께 공개한 세 입력 파일에 한정합니다. MKT01 일정은 원저자의 것입니다. MKT02에서 별도로 보고된 122는 일정이 공개되지 않아 차이의 원인을 알 수 없습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/MKT-EN-HJ-Yeo.pdf), [Korean](paper/MKT-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/MKT-EN-HJ-Yeo.tex`, `paper/MKT-KO-HJ-Yeo.tex` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/mkt), [Korean](https://hyeongjunyeo.vercel.app/math/mkt) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B fetch_inputs.py
python -B verify.py
```

Slower or compiled checks:

```sh
# in code
c++ -std=c++17 -O3 trips.cpp -o trips && python -B trips.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
