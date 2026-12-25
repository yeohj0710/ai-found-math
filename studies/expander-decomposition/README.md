# Deterministic graph decomposition with near-optimal cut expansion

**간선을 적게 자르면서 내부 연결이 강한 그래프로 나누기**

Let ξ be the fraction of edges we may cut. The main paper gives a deterministic partition with at most ξm crossing edges and internal cut expansion at least ξ/ℓ^(1+o(1)) relative to the original degrees. Its running time is (m + n^(1+o(1)))ℓ^O_c(1). The companion paper supplies the compression, trimming and rational rounding arguments.

그래프를 여러 부분으로 나눌 때 잘라도 되는 간선의 비율을 ξ라고 합시다. 주논문은 무작위 선택 없이 간선을 ξm개 이하로 자르고, 각 부분에서 원래 차수를 기준으로 ξ/ℓ^(1+o(1)) 이상의 컷 확장률을 보장합니다. 시간 상한은 (m + n^(1+o(1)))ℓ^O_c(1)입니다. 보조논문은 그래프 압축과 정점 제거, 유리수 반올림을 다룹니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Deterministic time and cut-expansion bounds |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal, ran the AI and publishes the result. The AI found the proof. Yeo does not claim credit for the proof. |
| Computer checks | Tests only. The proofs do not depend on them. Small instances covered 4,978 supported-pair queries and 8,160 cut transfers. Some tests use reduced thresholds or exhaustive search. Separate code tested replacement, bounded-height flow and rounding. These tests do not verify the asymptotic time bound. |
| Second AI review | Yes. Claude Opus 5.6 produced two independent reports on 25 December 2026. One re-derived the routing, cost and partition arguments of main Theorem 1 and checked Corollary 9. The other checked companion Theorem 2, Lemma 7 and the rounding in Corollary 8. Neither found an error affecting those conclusions. They did not reprove Chuzhoy’s theorem or the Gabber–Galil bound, check Appendix A or a full fast implementation, or assess priority. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | An AI-run search found no earlier result matching the time, quality and determinism together. That does not establish priority. Chuzhoy gave deterministic decompositions. Henzinger, Münk and Räcke obtained a related randomized time bound. Bansal, Jambulapati and Saranurak, followed by Anand, treated the stronger flow objective in polynomial time. |

**Scope and limits.** The input is an undirected multigraph with n vertices and m ≥ 1 explicitly listed edges. Set ℓ = ⌈log₂(4(n + m))⌉ and ℓ^(-c) ≤ ξ ≤ 1 for a fixed integer c ≥ 1. Time is near-linear when m ≥ n^(1+a) for any fixed a > 0. The general sparse case remains open. The guarantee concerns cuts and does not imply a routing guarantee for every multicommodity demand inside a part.

## 상태

| | |
|---|---|
| 결과의 종류 | 결정론적 알고리즘의 시간과 확장률 보장 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했으며 결과를 공개합니다. 증명을 찾은 주체는 AI이고 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 검산에 의존하지 않습니다. 작은 그래프에서 경로 질의 4,978건과 원래 그래프로 옮긴 컷 8,160건을 확인했습니다. 일부 실험은 작은 기준값이나 전수 탐색을 썼습니다. 별도 구현으로 압축, 높이를 제한한 흐름과 반올림을 시험했습니다. 전체 알고리즘의 점근 시간은 실험으로 확인하지 않았습니다. |
| 다른 AI의 검토 | 있음. 2026년 12월 25일 Claude Opus 5.6이 두 건의 독립 검토를 진행했습니다. 한 검토에서는 주논문 정리 1의 경로 구성, 비용과 분할 계산, 따름정리 9를 다시 유도했습니다. 다른 검토에서는 보조논문 정리 2, 보조정리 7, 따름정리 8의 반올림을 다시 확인했습니다. 결론을 바꿀 오류는 보고하지 않았습니다. Chuzhoy의 정리와 Gabber와 Galil의 상한 자체, 부록 A, 빠른 자료구조의 전체 구현과 최초 여부는 확인하지 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | AI가 조사한 범위에서는 같은 시간과 품질을 동시에 보장하는 결정론적 결과를 찾지 못했습니다. 이 조사만으로 선취권을 판단할 수 없습니다. Chuzhoy가 결정론적 분해를, Henzinger, Münk, Räcke가 비슷한 형태의 무작위 시간 상한을 제시했습니다. Bansal, Jambulapati, Saranurak과 뒤이은 Anand는 더 강한 흐름 조건을 다항 시간에 다뤘습니다. |

**적용 범위와 한계.** 정점 n개와 명시적으로 나열한 간선 m ≥ 1개가 있는 무방향 다중 그래프에서 ℓ = ⌈log₂(4(n + m))⌉, ℓ^(-c) ≤ ξ ≤ 1이며 c ≥ 1은 고정 정수입니다. 임의의 고정된 a > 0에 대해 m ≥ n^(1+a)이면 준선형 시간입니다. 일반 희소 그래프에서 같은 시간 보장을 얻는 문제는 남았습니다. 각 부분 안에서 모든 다품종 수요에 경로를 배정할 수 있다고 보장하지 않습니다.

## Files / 자료

| | |
|---|---|
| Main paper / 주논문 | [English](paper/Deterministic-Cut-Expander-Decomposition-EN-HJ-Yeo.pdf), [Korean](paper/Deterministic-Cut-Expander-Decomposition-KO-HJ-Yeo.pdf) |
| Companion paper / 보조논문 | [English](paper/Vertex-Dependent-Time-for-Expander-Decomposition-EN-HJ-Yeo.pdf), [Korean](paper/Vertex-Dependent-Time-for-Expander-Decomposition-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Main, KO](paper/Deterministic-Cut-Expander-Decomposition-KO-HJ-Yeo.tex), [Main, EN](paper/Deterministic-Cut-Expander-Decomposition-EN-HJ-Yeo.tex), [Companion, KO](paper/Vertex-Dependent-Time-for-Expander-Decomposition-KO-HJ-Yeo.tex), [Companion, EN](paper/Vertex-Dependent-Time-for-Expander-Decomposition-EN-HJ-Yeo.tex) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/expander-decomposition), [Korean](https://hyeongjunyeo.vercel.app/math/expander-decomposition) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B verify_routing.py
python -B verify_density.py
python -B verify_pipeline.py
python -B verify_compress.py
python -B compress.py
# in code/review
python -B check_rounding.py
python -B check_trimming_flow.py
python -B check_replacement.py
```

See the [check instructions](code/README.md) for inputs and limits. The last script uses NumPy. The repository runner checks for both NumPy and SciPy before running it.

입력과 적용 범위는 [검산 안내](code/README.md)에 있습니다. 마지막 프로그램은 NumPy를 씁니다. 저장소의 일괄 실행 도구는 NumPy와 SciPy가 모두 있을 때 이 프로그램을 실행합니다.

Do not use `python -O`. Some programs rely on assertions.

Prior work and files / 선행 연구와 파일: [SOURCES.md](SOURCES.md).

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
