# Size and depth in bidirectional copying

**양방향 복사 압축의 문구 수와 참조 깊이**

A text can be stored as phrases that either spell one letter or copy an equal stretch from elsewhere in the text. Reading one letter may then mean following many copies in a row. For every limit on that number of steps, this draft determines the worst-case number of phrases up to a constant factor. For example, some two-letter texts of length n that need at most five phrases need about √n phrases, up to a constant factor, once only one step is allowed.

글을 저장할 때 글자를 직접 적거나, 같은 내용이 나오는 다른 곳을 가리키는 문구로 나눌 수 있습니다. 그러면 글자 하나를 읽으려고 가리키는 곳을 여러 번 따라가야 할 때가 있습니다. 이 초안은 따라가는 횟수를 제한할 때 최악의 경우 문구가 몇 개 필요한지를 모든 제한값에서 상수배 안으로 구했습니다. 예를 들어 문구 다섯 개 이내로 쓸 수 있는 길이 n의 두 글자짜리 글도, 한 번만 따라가게 하면 √n에 비례하는 수의 문구가 필요할 수 있습니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching orders |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI found the proof and picked the specific problem. |
| Computer checks | Tests only. The proof does not depend on them. Two separately written sets of programs test the steps of the construction and the lower bound on finite texts. |
| Second AI review | Yes. Claude Opus 5.6 re-derived both theorems step by step, wrote its own programs and found no gap. It corrected the account of prior work. It checked the running-time section only in outline. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. Shibata and Fujie (arXiv 2608.03351, August 2026) had proved bounds of the same form for LZ77 with large depth limits. A literature search run with AI up to 22 December 2026 found no earlier result for bidirectional copying at every depth. It does not prove priority. |

**Scope and limits.** This is a theoretical result about reading by following copies. An index that computes letters in other ways is not covered. It holds when the phrase budget is above a fixed constant, and the hidden constants are not evaluated. The section on running time is a sketch. The draft has not been peer reviewed.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한과 하한의 차수 일치 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 증명을 찾고 구체적인 문제를 고른 것은 AI입니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 따로 짠 두 벌의 프로그램이 유한한 문자열에서 구성 단계와 하한의 조건을 시험합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6이 두 정리를 단계마다 다시 유도하고 프로그램을 따로 짰으며, 빈틈을 찾지 못했습니다. 선행 연구에 대한 서술도 바로잡았습니다. 실행 시간을 다룬 절은 큰 흐름만 확인했습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. LZ77에서 깊이 제한이 클 때의 같은 꼴 결과는 Shibata와 Fujie(arXiv 2608.03351, 2026년 8월)가 먼저 증명했습니다. 2026년 12월 22일까지 AI로 문헌을 찾아보았으나 양방향 복사에서 모든 깊이를 다룬 앞선 결과는 나오지 않았습니다. 이 조사로 최초임을 확정할 수는 없습니다. |

**적용 범위와 한계.** 복사 원본을 따라가며 글자를 읽는 방식에 대한 이론 결과입니다. 다른 계산으로 글자를 찾는 색인에는 적용되지 않습니다. 문구 예산이 정해진 상수보다 클 때 성립하고, 숨은 상수는 계산하지 않았습니다. 실행 시간을 다룬 절은 개요만 적었습니다. 심사를 받지 않은 초안입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Copy-Depth-EN-HJ-Yeo.pdf), [Korean](paper/Copy-Depth-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/paper.typ` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/copy-depth), [Korean](https://hyeongjunyeo.vercel.app/math/copy-depth) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code/checks-1
python -B demo.py
python -B contour.py
python -B check_balance.py
python -B check_phase.py
python -B check_rules.py
python -B check_entropy_line.py
python -B check_budget.py
# in code/checks-2
python -B own_check.py
```

Slower or compiled checks:

```sh
# in code/checks-2
python -B shortcut_check.py
```

Do not use `python -O`. Some programs rely on assertions.

Prior work and files / 선행 연구와 파일: [SOURCES.md](SOURCES.md).

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
