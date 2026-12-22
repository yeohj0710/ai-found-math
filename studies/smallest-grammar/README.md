# A sublogarithmic approximation for the smallest grammar

**최소 문법 문제의 로그 미만 근사비**

The task is to rewrite a long string as a few short rules. Let g be the size of the smallest set of rules. For a string of length n, the new algorithm quickly finds rules at most O(log(n/g) / log log(n/g)) times that size. To our knowledge, this is the first improvement on the general ratio O(log(n/g)). The draft has not been peer reviewed.

긴 문자열을 짧은 규칙 몇 개로 바꿔 쓰는 문제입니다. 가장 작은 규칙 묶음의 크기를 g라고 할 때, 새 알고리즘은 길이가 n인 문자열에서 크기가 g의 O(log(n/g) / log log(n/g))배 안에 드는 규칙 묶음을 빠르게 만듭니다. 알려진 바로는 최초로 일반 근사비 O(log(n/g))를 더 낮춘 심사 전 초안입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Improved upper bound |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. Two separately written implementations compress and restore finite strings and test conditions used in the proof. |
| Second AI review | Yes. Claude Opus 5.6 re-derived the size proofs, wrote its own implementation and found no gap. It read the running time sections without implementing them. A later AI check (GPT-6.3 Astra, 22 December 2026) found one missing case in Section 5.1, on choosing the orders. It is corrected here. The theorems and bounds did not change. Claude Opus 5.6 also prepared the published exposition. |
| Lean proof | Size bounds and polynomial time. Lean 4 proves that one fixed program turns every nonempty string of natural numbers into a grammar that generates it, in polynomial time, with the approximation ratio of Theorem 1.1 and within both upper bounds of Theorem 1.2. The matching lower bound of Theorem 1.2 is proved too. The time is polynomial in the length plus the sum of the letters. Not formalized: the linear running time, the version for compressed input, and the paper's own algorithm. The program in Lean is a simpler polynomial-time algorithm built on the same ideas. Whether the Lean statement matches the paper still has to be read by a person. |
| Human expert review | None yet. |
| Novelty | To our knowledge, the first improvement on the general approximation ratio O(log(n/g)). This rests on a literature search run with AI. It does not prove priority. |

**Scope and limits.** This is an asymptotic result for very long strings, not a practical compressor. Whether a fast algorithm can stay within a constant factor of the minimum remains open. The code checks compression, recovery and the conditions used in the proof on finite strings.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한 개선 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 따로 짠 두 프로그램이 유한한 문자열을 압축했다가 되돌리고, 증명에 쓴 조건을 확인합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6이 크기 증명을 다시 유도하고 프로그램을 따로 짰으며, 빈틈을 찾지 못했습니다. 실행 시간 부분은 읽어서 확인했고 구현하지는 않았습니다. 그 뒤 다른 AI 점검(GPT-6.3 Astra, 2026년 12월 22일)에서 순서를 고르는 5.1절에 빠진 경우 하나를 찾아 고쳤습니다. 정리와 상한은 바뀌지 않았습니다. 공개한 원고의 설명은 Claude Opus 5.6이 다시 썼습니다. |
| Lean 증명 | 크기와 다항 시간까지 증명했습니다. 비어 있지 않은 모든 자연수 문자열을 그 문자열을 만드는 문법으로 바꾸는 프로그램 하나가 있고, 다항 시간 안에 정리 1.1의 근사비와 정리 1.2의 두 상한을 지킨다는 것을 Lean 4로 증명했습니다. 정리 1.2의 맞는 하한도 증명했습니다. 여기서 시간은 문자열의 길이와 글자 값의 합에 대한 다항식입니다. 선형 실행 시간, 압축된 입력을 다루는 부분, 논문에 적은 알고리즘 자체는 Lean으로 옮기지 않았습니다. Lean에 적은 프로그램은 같은 생각으로 만든 더 단순한 다항 시간 알고리즘입니다. Lean에 적은 문장이 논문과 같은 뜻인지는 사람이 읽어 봐야 합니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 알려진 바로는 최초로, 일반 근사비 O(log(n/g))를 더 낮췄습니다. AI로 한 문헌 조사에 근거한 말이며, 최초임을 확정하는 근거는 아닙니다. |

**적용 범위와 한계.** 길이가 매우 길 때의 이론 결과이며 실용적인 압축기는 아닙니다. 최솟값의 상수배 안에 드는 빠른 알고리즘이 있는지는 여전히 모릅니다. 검산 코드는 유한한 문자열에서 압축과 복원, 증명에 쓰인 조건을 확인합니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Smallest-Grammar-EN-HJ-Yeo.pdf), [Korean](paper/Smallest-Grammar-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/paper-en.typ`, `paper/paper-ko.typ` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/smallest-grammar), [Korean](https://hyeongjunyeo.vercel.app/math/smallest-grammar) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=5hV4oWWqlw4), [English](https://www.youtube.com/watch?v=yMMZvL2wlcE) |

## Run the checks / 검산

```sh
# in code/checks-1
python -B audit.py
python -B check_joint.py
python -B check_slp.py
python -B check_stride.py
python -B verify.py
# in code/checks-2
python -B run2.py low 1
python -B run3.py
```

Slower or compiled checks:

```sh
# in code/checks-2
python -B run1.py 1 20
python -B run2.py cover 1
```

The programs in `checks-2` need NumPy and, for `lp.py`, SciPy.

The Lean 4 proof is in [lean](lean/README.md). `lake exe cache get && lake build --log-level=error` checks it. The statements to compare with the paper are `MainPoly`, `JointUpper` and `Tight` in [Statement.lean](lean/Grammar/Statement.lean).

Lean 4 증명 원본은 [lean](lean/README.md)에 있습니다. 논문과 견주어 볼 문장은 [Statement.lean](lean/Grammar/Statement.lean)의 `MainPoly`, `JointUpper`, `Tight`입니다.

Do not use `python -O`. Some programs rely on assertions.

**Related study.** [Run-length grammars and unary outputs](../grammar-reduction/README.md) allows rules that repeat a block, and shows which one-letter problem decides whether the ratio for ordinary rules can fall further.

**관련 연구.** [반복 규칙 문법과 단일문자 출력](../grammar-reduction/README.md)은 반복 규칙을 허용한 문제를 다룹니다. 일반 문법의 근사비를 더 낮출 수 있는지가 어떤 한 글자 문제에 달려 있는지도 보입니다.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
