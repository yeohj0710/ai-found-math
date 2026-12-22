# Representing strings in space proportional to their smallest attractor

**가장 작은 어트랙터에 비례하는 문자열 표현**

In a repetitive text, a few marks are enough for every substring to pass through a mark at least once. Let γ be the smallest number of marks needed. This draft proves that every string of length n can be stored in O(γ log n) bits and restored exactly. It has not been peer reviewed.

반복이 많은 글은 몇 군데만 표시해도, 그 안의 모든 낱말이 적어도 한 번은 표시를 지납니다. 필요한 표시가 가장 적을 때의 개수를 γ라고 합니다. 길이가 n인 모든 문자열을 O(γ log n)비트로 저장하고 그대로 되돌릴 수 있음을 증명한 심사 전 초안입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Improved upper bound |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Tests only. The proof does not depend on them. Two separately written implementations compress and restore finite strings and test conditions used in the proof. |
| Second AI review | Yes. Claude Opus 5.6 re-derived the proof step by step, wrote its own programs and found no gap. It also prepared the published exposition. |
| Lean proof | Size bound only. The size bound (Theorem 4.12) is fully proved in Lean 4, so the space bound and the reachability of γ are machine-checked. The running time of the algorithms (Section 5) and the counting theorem (Theorem 1.2, Section 6) are not formalized. Whether the Lean statement matches the paper still has to be read by a person. |
| Human expert review | None yet. |
| Novelty | No claim of being first. After posting this draft, we learned that another researcher had already obtained the same result, so we removed the word “first”. That work is not published yet, so we do not say whose it is. This proof was found with AI, without knowledge of that work. |

**Scope and limits.** This is a theoretical result about storage space. It does not give fast access to single letters. The hidden constants are large, so it is not a practical compressor. The code checks storage and recovery on short strings and tests the conditions used in the proof. The proof for all lengths is in the paper.

## 상태

| | |
|---|---|
| 결과의 종류 | 상한 개선 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 보조 시험입니다. 증명은 이 계산에 기대지 않습니다. 따로 짠 두 프로그램이 유한한 문자열을 압축했다가 되돌리고, 증명에 쓴 조건을 확인합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6이 증명을 단계마다 다시 유도하고 프로그램을 따로 짰으며, 빈틈을 찾지 못했습니다. 공개한 원고의 설명도 이 AI가 다시 썼습니다. |
| Lean 증명 | 크기 증명만 완료. 크기 증명(정리 4.12)을 Lean 4로 끝까지 증명했습니다. 그래서 저장 공간의 상한과 γ의 도달 가능성은 컴퓨터가 확인했습니다. 알고리즘의 속도(5절)와 문자열 개수 정리(정리 1.2, 6절)는 Lean으로 옮기지 않았습니다. Lean에 적은 문장이 논문과 같은 뜻인지는 사람이 읽어 봐야 합니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. 이 초안을 공개한 뒤, 같은 결과를 먼저 얻은 연구자가 있다는 것을 알게 되어 ‘최초’라는 표현을 모두 뺐습니다. 그 연구는 아직 발표되지 않아 누구의 연구인지는 적지 않습니다. 이 증명은 그 연구를 모르는 상태에서 AI로 찾은 것입니다. |

**적용 범위와 한계.** 저장 공간에 관한 이론 결과입니다. 원하는 글자 하나를 빠르게 꺼내는 기능은 없습니다. 식에 숨은 상수도 커서 실용적인 압축기로 쓰기는 어렵습니다. 검산 코드는 짧은 문자열에서 저장과 복원이 맞는지, 증명에 쓰인 조건이 지켜지는지 확인합니다. 모든 길이에 대한 증명은 논문에 있습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/String-Attractor-Representation-EN-HJ-Yeo.pdf), [Korean](paper/String-Attractor-Representation-KO-HJ-Yeo.pdf) |
| Source / 원본 | `paper/paper-en.typ`, `paper/paper-ko.typ` |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/reachability), [Korean](https://hyeongjunyeo.vercel.app/math/reachability) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=a3gPUAalTQo), [English](https://www.youtube.com/watch?v=goQWXY2qe6U) |

## Run the checks / 검산

```sh
# in code/checks-1
python -B check_charges.py
python -B check_entropy.py
python -B check_layers.py
python -B check_public.py
python -B check_spectrum.py
# in code/checks-2
python -B lp.py
```

Slower or compiled checks:

```sh
# in code/checks-2
rustc -O t1.rs -o check && ./check
```

`checks-2/lp.py` needs NumPy and SciPy.

The Lean 4 proof of the size bound is in [lean](lean/README.md). `lake exe cache get && lake build --log-level=error` checks it. The statement to compare with the paper is in [Statement.lean](lean/Attractor/Statement.lean).

크기 증명의 Lean 4 원본은 [lean](lean/README.md)에 있습니다. 논문과 견주어 볼 문장은 [Statement.lean](lean/Attractor/Statement.lean)에 있습니다.

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
