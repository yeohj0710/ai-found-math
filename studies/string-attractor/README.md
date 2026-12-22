# Tight doubly logarithmic bounds for weighted string attractors

**가중 문자열 어트랙터의 이중 로그 근사 상한과 하한**

When positions have different prices, more marks can cost less. Assuming P ≠ NP, this draft gives matching Θ(log log n) bounds on the best worst-case approximation ratio achievable in polynomial time.

문자열에 표시를 남길 때, 위치마다 비용이 다르면 표시를 더 많이 해도 총비용이 줄 수 있습니다. 이 초안은 P ≠ NP를 가정할 때 다항 시간 알고리즘이 최악의 경우 보장할 수 있는 근사비의 차수가 Θ(log log n)임을 보입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching orders |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. Six programs solve small inputs and test the constructions used in the proofs. |
| Second AI review | Yes. Claude Opus 5.6 reviewed the manuscript and then the strengthened price bound, and found no fatal error. The text was edited afterwards. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | To our knowledge, the first proof that the upper and lower approximation bounds for the weighted problem have the same order. This rests on an AI-run screening of 443 records up to 22 December 2026. It does not prove priority. |

**Scope and limits.** The hardness result allows different prices. With uniform prices and no length limit, the possibility of a constant approximation remains open here. The code checks finite examples and constructions used in the proofs.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한과 하한 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 프로그램 여섯 개가 작은 입력을 풀고 증명에 쓴 구성을 확인합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6이 원고를 검토하고, 이어서 강화한 비용 하한도 검토했으며, 결론을 무너뜨리는 오류를 찾지 못했습니다. 그 뒤에 문장을 더 다듬었습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 조사한 문헌을 기준으로, 비용이 다른 문제에서 근사비의 상한과 하한이 같은 차수임을 처음 증명했습니다. 2026년 12월 22일까지 AI로 443건을 훑은 조사에 근거한 말이며, 최초임을 확정하는 근거는 아닙니다. |

**적용 범위와 한계.** 위치별 비용을 허용한 문제의 하한입니다. 모든 비용이 1이고 낱말의 길이에 제한이 없을 때 상수배 근사가 가능한지는 이 원고에서 해결하지 못했습니다. 검산 코드는 작은 입력의 해와 증명에 쓰인 구성을 확인합니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Weighted-String-Attractors-EN-HJ-Yeo.pdf), [Korean](paper/Weighted-String-Attractors-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/paper.typ` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/string-attractor), [Korean](https://hyeongjunyeo.vercel.app/math/string-attractor) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=rASPWz7MJaM), [English](https://www.youtube.com/watch?v=vJCne2S8Dt4) |

## Run the checks / 검산

```sh
# in code
python -B check_anchors.py
python -B check_attractor.py
python -B check_projection.py
python -B check_att_lower.py
python -B check_combined.py
python -B check_prices.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
