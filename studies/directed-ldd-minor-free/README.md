# Logarithmic loss for directed low-diameter decompositions of minor-free graphs

**고정 마이너를 제외한 방향 그래프의 저지름 분해와 로그 손실 상한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

In a directed graph, cutting a few arcs can leave groups whose vertices can still reach one another. This draft bounds the chance of cutting each arc while making the original directed distances within each such group at most D. It proves O(log n) loss whenever the underlying graph excludes a fixed minor, including for planar digraphs. The planar sampler takes O((n + m) log³(2 + n)) time given an embedding.

방향 그래프에서 간선을 일부 지우면, 여전히 서로 오갈 수 있는 정점끼리 묶을 수 있습니다. 각 묶음 안에서 원래 그래프로 잰 거리가 D 이하가 되도록 하면서, 간선마다 지울 확률을 얼마나 낮출 수 있는지 증명했습니다. 방향을 지운 그래프가 고정한 마이너를 포함하지 않으면 손실은 O(log n)입니다. 평면에 교차 없이 그린 그래프가 주어지면 O((n + m) log³(2 + n)) 시간에 지울 간선을 뽑을 수 있습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Improved upper bound and randomized algorithm for a restricted graph class |
| Found by | OpenAI GPT-6, run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | The proof is independent of computation. A Python program used exact rational probabilities on 4,189 finite instances and ran 51 additional tests of the mass and endpoint arguments. It does not check the full structure theorem or the running time. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived every proof from the English text and found no gap. The result for general minor-free graphs quotes the graph minor structure theorem, whose proof and exact wording were not checked. The planar case does not use it. GPT-6 readers in Codex had checked the separate steps. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | Known before: O(log² n) for planar digraphs (Kawarabayashi and Sidiropoulos), a loss proportional to pathwidth (An and Filtser), and O(log n log log n) for all digraphs (Bringmann et al., Li). Salmasi, Sidiropoulos and Sridhar treated series-parallel digraphs and bounded pathwidth for uniform demands. The search found no earlier O(log n) bound for every fixed excluded minor. It does not establish priority. |

**Scope and limits** The constant depends on the excluded minor. The result covers nonnegative real arc lengths. The running times use exact arithmetic, comparisons and uniform real draws. Paths witnessing weak diameter may leave a component. For unrestricted digraphs the paper recovers the known O(log n log log n) order. It does not resolve the extra factor there.

## 상태

| | |
|---|---|
| 결과의 종류 | 특정 그래프 부류의 상한 개선과 무작위 알고리즘 |
| 증명을 찾은 AI | OpenAI GPT-6, Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 파이썬 프로그램으로 작은 사례 4,189개의 확률을 유리수로 계산하고, 질량과 끝점 조건을 51개 사례에서 더 확인했습니다. 그래프 마이너 구조 정리 전체나 실행 시간을 검증한 것은 아닙니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 모든 증명을 다시 유도했고 빈틈을 찾지 못했습니다. 일반적인 마이너 제외 그래프의 결과는 그래프 마이너 구조 정리를 인용하며, 그 정리의 증명과 정확한 문장은 확인하지 않았습니다. 평면 그래프의 결과에는 이 정리를 쓰지 않습니다. 앞서 Codex의 GPT-6 검토자들이 단계별로 확인했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 평면 유향 그래프의 O(log² n)(Kawarabayashi, Sidiropoulos), 경로폭에 비례하는 손실(An, Filtser), 모든 유향 그래프의 O(log n log log n)(Bringmann 등, Li)이 알려져 있었습니다. Salmasi, Sidiropoulos, Sridhar는 균일 수요에서 직렬 병렬 그래프와 경로폭이 작은 그래프를 다뤘습니다. 고정 마이너를 제외한 모든 그래프에서 O(log n)을 얻은 앞선 결과는 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. |

**적용 범위와 한계** 상수는 제외하는 마이너에 따라 달라집니다. 간선 길이는 0 이상의 실수입니다. 시간은 정확한 실수 연산과 비교, 균등 난수 추출을 각각 한 번으로 셉니다. 약한 지름을 잴 때 경로가 성분 밖을 지나도 됩니다. 일반 방향 그래프에서는 기존 O(log n log log n) 상한을 다시 얻었고, 마지막 인자를 줄이는 문제는 남아 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Directed-LDD-Minor-Free-EN-HJ-Yeo.pdf), [Korean](paper/Directed-LDD-Minor-Free-KO-HJ-Yeo.pdf) |
| Source / 원본 | [bridge.typ](paper/bridge.typ), [Directed-LDD-Minor-Free-EN-HJ-Yeo.typ](paper/Directed-LDD-Minor-Free-EN-HJ-Yeo.typ), [Directed-LDD-Minor-Free-KO-HJ-Yeo.typ](paper/Directed-LDD-Minor-Free-KO-HJ-Yeo.typ), [references.typ](paper/references.typ), [typeset.typ](paper/typeset.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/directed-ldd-minor-free), [Korean](https://hyeongjunyeo.vercel.app/math/directed-ldd-minor-free) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check.py
```

Keep assertions enabled. The programs use only the Python 3.10+ standard library. See the [check instructions](code/README.md) for expected output and limits.

Python의 검증문을 켠 상태로 실행하세요. Python 3.10 이상이면 별도 패키지 없이 돌아갑니다. 결과를 보는 방법은 [검산 안내](code/README.md)에 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
