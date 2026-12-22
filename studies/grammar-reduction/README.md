# Run-length grammars and unary outputs

**반복 규칙 문법과 단일문자 출력**

A long text can be rewritten as short rules that rebuild it. Let G be the smallest total size of such rules when one rule may repeat a block many times, and let L = 1 + ln(n/G) for a text of length n. This draft gives a polynomial-time algorithm that finds rules of total size O(G √L ln(2 + L)). When repeat rules are not allowed, it shows that an approximation ratio below the order of log n / log log n can be reached for all texts exactly when it can be reached for the simpler task of building several runs of one letter.

긴 글은 그 글을 다시 만들어 내는 짧은 규칙 묶음으로 바꿔 쓸 수 있습니다. 규칙 하나로 같은 토막을 여러 번 반복해도 될 때 가장 작은 규칙 묶음의 크기를 G, 글의 길이를 n이라 하고 L = 1 + ln(n/G)로 둡니다. 이 초안은 크기가 O(G √L ln(2 + L))인 규칙 묶음을 다항 시간에 찾는 알고리즘을 제시합니다. 반복 규칙을 쓸 수 없을 때는, 모든 글에서 근사비를 log n / log log n보다 낮은 차수로 내릴 수 있는지가 한 글자를 여러 길이로 늘어놓는 더 단순한 문제에서 그럴 수 있는지와 같다는 것도 보입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Approximation algorithm and a reduction between two problems |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI found the proof and picked the specific problem. |
| Computer checks | Tests only. The proof does not depend on them. The programs build and decode grammars for finite texts and test the conditions used in the proof. |
| Second AI review | Yes. Claude Opus 5.6 re-derived both theorems step by step. It found one missing case in Section 17 of the proof and in the code, and repaired both. It wrote its own programs for the partitions, the periodic part and the covering step, but did not reimplement the full construction. No other AI has checked the repair. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. One direction of the comparison with one-letter texts is due to Charikar et al. (2005). A literature search run with AI up to 22 December 2026 found no earlier proof of Theorem 1 or of the other direction. It does not prove priority. |

**Scope and limits.** This is a theoretical result for very long texts. The running time is polynomial but far too slow for real compression. It does not lower the ratio for ordinary grammars by itself, and whether a constant ratio is possible stays open in both models. The separate smallest-grammar study gives a better ratio for ordinary grammars directly. This one treats grammars with repeat rules, and shows that lowering the ordinary ratio further comes down to one-letter texts. The draft has not been peer reviewed.

## 상태

| | |
|---|---|
| 결과의 종류 | 근사 알고리즘과 두 문제 사이의 환원 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 증명을 찾고 구체적인 문제를 고른 것은 AI입니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 프로그램이 유한한 문자열의 문법을 만들었다가 되돌리고, 증명에 쓴 조건을 시험합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6이 두 정리를 단계마다 다시 유도했습니다. 증명 17절과 코드에서 빠진 경우 하나를 찾아 둘 다 보충했습니다. 분할, 주기, 묶음 선택 단계는 프로그램을 따로 짰지만 전체 구성을 새로 구현하지는 않았습니다. 보충한 부분을 또 다른 AI가 확인하지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. 한 글자 문제와 비교하는 두 방향 중 하나는 Charikar 등(2005)의 결과입니다. 2026년 12월 22일까지 AI로 문헌을 찾아보았으나 정리 1이나 나머지 방향을 먼저 증명한 글은 나오지 않았습니다. 이 조사로 최초임을 확정할 수는 없습니다. |

**적용 범위와 한계.** 아주 긴 글에 대한 이론 결과입니다. 다항 시간이지만 실제 압축에 쓰기에는 너무 느립니다. 이 결과만으로 일반 문법의 근사비가 낮아지지는 않으며, 두 방식 모두 상수배 근사가 가능한지는 아직 모릅니다. 따로 공개한 최소 문법 연구는 일반 문법의 근사비를 직접 낮췄습니다. 이 연구는 반복 규칙이 있는 문법을 다루고, 일반 문법의 근사비를 거기서 더 낮추는 문제가 한 글자 문제로 바뀐다는 것을 보입니다. 심사를 받지 않은 초안입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Grammar-Reduction-EN-HJ-Yeo.pdf), [Korean](paper/Grammar-Reduction-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/paper.typ` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/grammar-reduction), [Korean](https://hyeongjunyeo.vercel.app/math/grammar-reduction) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code/checks-1
python -B check_periods.py
python -B check_marks.py
python -B check_groups.py
python -B check_generator.py
python -B check_cover.py
python -B check_reduction.py
python -B check_short.py
# in code/checks-2
python -B own_check.py cover
```

Slower or compiled checks:

```sh
# in code/checks-2
python -B own_check.py partition
python -B own_check.py periods
```

Do not use `python -O`. Some programs rely on assertions.

Prior work and files / 선행 연구와 파일: [SOURCES.md](SOURCES.md).

**Related study.** [A sublogarithmic approximation for the smallest grammar](../smallest-grammar/README.md) lowers the ratio for ordinary rules, without repetition. This study is about something else. It allows rules that repeat a block. For ordinary rules it lowers no ratio, but shows which simpler one-letter problem decides whether the ratio can fall further.

**관련 연구.** [최소 문법 문제의 로그 미만 근사비](../smallest-grammar/README.md)는 반복 규칙이 없는 일반 문법의 근사비를 낮췄습니다. 이 연구는 같은 토막을 반복하는 규칙을 허용합니다. 일반 문법에서는 근사비를 낮추지 않고, 더 낮출 수 있는지가 한 글자만 쓰는 더 단순한 문제에 달려 있음을 보입니다.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
