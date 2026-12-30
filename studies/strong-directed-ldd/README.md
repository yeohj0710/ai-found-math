# Strong directed low-diameter decompositions in expected near-linear time

**유향 그래프의 강한 저지름 분해를 위한 준선형 기대 시간 알고리즘**

HyeongJun Yeo, College of Pharmacy, Yonsei University

A randomized algorithm samples an arc deletion set in expected near-linear time. Within every surviving strong component, all directed distances using the remaining arcs are at most D. At any vertex the probability of losing even one incident arc of length at most u is bounded by O(log n log log n) times u/D. The construction grows a central set while keeping the paths that certify its diameter.

일방통행 길을 일부 막은 뒤에도 서로 오갈 수 있는 두 지점은 남은 길만으로 어느 쪽이든 거리 D 안에 닿도록 합니다. 한 지점에 닿은 길이 u 이하의 도로 중 하나라도 막힐 확률은 u/D에 O(log n log log n)을 곱한 값 이하입니다. 짧은 왕복 경로를 남기면서 중심 구역을 넓혀 갑니다. 무작위로 차단안 하나를 뽑는 데 평균적으로 준선형 시간이 걸립니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI found the proof. Yeo does not claim credit for it. |
| Computer checks | The proof does not depend on code. A Python checker compared distance calculations and verified the geometry and cuts in 1,087 traces with exact eligibility flags, including 729 exhaustive three-class cases and 96 additional boundary cases. It also checked 105,492 radius intervals and 768 diameter budgets. The traces neither estimate the sampling probabilities nor measure asymptotic time. |
| Second AI review | Two independent Codex readers, GPT-6.2 Sol and GPT-6.2 Astra, saw only the English statement and proof. They checked intrinsic paths, restart probability, incident-arc estimates and work bounds. One reader refuted a sentence counting all completed nonsingleton calls as splits. The corrected tree counts a call that terminates on its entire input as a leaf. Neither reader found a counterexample to the theorem. They did not review the code, translation or priority. A further Codex reader (GPT-6.3 Astra) then audited both language editions and the cited sources. It found the main results sound and asked for corrections. Claude made them on 30 December 2026. They concern the scope of the abstract, the additive term in the earlier guarantee of [2], the conditioning in Section 8, and two implementation details. The corrected text has not had another independent review. |
| Lean proof | No Lean proof. |
| Human expert review | None yet. |
| Novelty | Bringmann, Cassis and Fischer (FOCS 2023, full version Theorem 5) gave efficient strong sampling with O(log³ n) loss. Bringmann, Fischer, Haeupler and Latypov (ICALP 2025) noted strong existence at the smaller loss. Their efficient sampler uses weak diameter. Searches of arXiv, Hexagon, Zenodo, GitHub and Lean-related results found no equivalent near-linear strong sampler with this loss. Priority is unconfirmed. |

**Scope and limits** Nonnegative finite lengths, directed multigraphs, positive D and exact comparisons. Expected time is O((m+n) log³(2n) (log(2+log(2n)))²). The constants are large. No practical speedup was measured. Removing the log log n in the loss remains open here.

## 상태

| | |
|---|---|
| 찾은 AI | GPT-6.3 Astra(OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 증명은 AI가 찾았습니다. 여형준은 증명을 자기 공로로 내세우지 않습니다. |
| 컴퓨터 검산 | 증명은 코드에 의존하지 않습니다. Python으로 후보를 정확히 판정한 분할 과정 1,087개에서 거리 계산을 대조하고 구역과 삭제 조건을 확인했습니다. 세 묶음 사이의 간선 상태를 모두 조합한 729개와 별도로 만든 경계 사례 96개가 포함됩니다. 반지름 구간 105,492개와 지름 상한 768개도 검사했습니다. 이 검산으로 추출 확률이나 실행 시간의 증가율을 측정하지 않았습니다. |
| 다른 AI의 검토 | 독립된 Codex 검토자 GPT-6.2 Sol과 GPT-6.2 Astra가 영어 정리와 증명만 읽고 내부 경로, 재시작 확률, 간선 삭제 확률과 연산 수를 확인했습니다. 한 검토자가 정점이 여럿인 호출은 끝날 때 항상 분할을 만든다는 문장의 반례를 찾았습니다. 입력 전체를 그대로 확정하는 호출을 잎으로 세도록 고쳤습니다. 두 검토자 모두 정리의 반례를 찾지 못했습니다. 코드, 번역, 선행 연구 여부는 검토하지 않았습니다. 이후 다른 Codex 검토자(GPT-6.3 Astra)가 한국어판과 영문판, 인용 문헌을 함께 검토했습니다. 주된 결과는 맞다고 보았고 고칠 곳을 지적했습니다. 2026년 12월 30일에 Claude가 고쳤습니다. 고친 내용은 요약의 적용 범위, 문헌 [2]의 보장에 들어 있는 덧셈 오차, 8절의 조건부 확률, 구현에 관한 두 가지 설명입니다. 고친 원고를 다시 독립적으로 검토하지는 않았습니다. |
| Lean 증명 | Lean으로 확인하지 않았습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | Bringmann, Cassis, Fischer의 FOCS 2023 논문 전체판 정리 5는 강한 지름을 보장하는 빠른 알고리즘에서 O(log³ n)의 손실을 얻었습니다. Bringmann, Fischer, Haeupler, Latypov의 ICALP 2025 논문은 작은 손실로도 강한 지름 분해가 존재한다고 밝혔습니다. 그 논문의 빠른 알고리즘은 약한 지름을 씁니다. arXiv, Hexagon, Zenodo, GitHub와 Lean 관련 자료를 검색했지만 이 손실과 강한 지름을 함께 보장하는 같은 준선형 시간 결과는 찾지 못했습니다. 빠진 문헌이 있을 수 있습니다. |

**적용 범위와 한계** 길이가 0 이상인 유향 다중 그래프와 양수 D를 다룹니다. 길이를 정확히 비교할 수 있다고 가정합니다. 정점 n개와 간선 m개에서 기대 연산 수는 O((m+n) log³(2n) (log(2+log(2n)))²)입니다. 상수가 크고 실제 속도는 측정하지 않았습니다. 삭제 확률의 상한에서 log log n을 없애는 문제는 남아 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Strong-Directed-LDD-EN-HJ-Yeo.pdf), [Korean](paper/Strong-Directed-LDD-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Strong-Directed-LDD-EN-HJ-Yeo.typ), [Korean text](paper/Strong-Directed-LDD-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/strong-directed-ldd), [Korean](https://hyeongjunyeo.vercel.app/math/strong-directed-ldd) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
```

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
