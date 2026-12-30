# How far Re-Pair can be from the smallest grammar

**Re-Pair 문법과 최소 문법의 크기 차이**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Re-Pair compresses a string by repeatedly replacing a most frequent pair of neighboring symbols. For strings of length n its grammar is at most O(n^(1/3) (1 + log n)^3) times the smallest grammar. For every sufficiently large N some binary string of length N makes it larger than the smallest grammar by a factor 2^Ω(√(log N)). A third paper bounds the part of the output built from perfect binary trees by 2^O(√(log N)) times the smallest grammar.

Re-Pair는 가장 자주 나오는 이웃한 두 기호를 새 기호 하나로 바꾸는 일을 되풀이해 문자열을 압축합니다. 길이가 n이면 결과 문법은 최소 문법의 O(n^(1/3) (1 + log n)^3)배 이내입니다. 충분히 큰 모든 N에 대해 결과가 최소 문법의 2^Ω(√(log N))배로 커지는 이진 문자열도 있습니다. 세 번째 논문은 결과 가운데 포화 이진 트리로 이루어진 부분이 최소 문법의 2^O(√(log N))배 이내임을 보입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Improved upper bound and larger lower bound for the approximation ratio of Re-Pair |
| Found by | OpenAI GPT-6 and GPT-6.3 Astra, run in Codex, for papers 1 to 3. Claude Opus 5.6 (Anthropic), run in Claude Code, for paper 4 with the exponent 1/3. |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | The proofs do not depend on computation. Programs follow surviving cuts through small grammars, test 1,228 phase schedules, 768 paths with the stated parameters and 6,138 small binary runs. For one data letter they run Re-Pair with the full constants on a compressed input of 264,747,098,176,014 bits. For paper 4, Lemma 1 was tested on 13,067 random words. Two programs tested Lemma 5 on 20,664 and 14,707 random words. None failed. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived papers 1 to 3 from the English text and found no gap. Brute-force tests on about 94,700 random merge histories and all binary words up to length 10 agreed with the key lemmas of the upper bound. GPT-6 readers in Codex had checked the separate steps. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. These reviews did not check the Korean text. Paper 4 was read in both languages by a second session of Claude Opus 5.6, the same model that found the proof. It derived Theorem 3 again by hand, found no error in the mathematics and asked for one missing case in the text, which was added. The same session read Theorems 4 to 7 and compared their Lean statements with the text. It tested the steps of these proofs on random words, lists and grammars without a failure, and the corrections of wording it asked for were made. No review re-proved the cited theorems. |
| Lean proof | In part. Theorems 1 and 2 of paper 4 are proved in Lean 4 with Mathlib, and so are the first bound of Theorem 3, which counts with overlaps, the bounds of Theorem 4 for the rule that replaces a most frequent substring, and Theorem 5 on byte-pair encoding of a list of words. They bound the output by the size and the depth of any grammar for the string. The last step to O(n^(1/3) (1 + log n)^3), with the power four for overlaps, uses the balancing theorem of Ganardi, Jeż and Lohrey, which is cited and not proved in Lean. The bound O(n^(2/5) (1 + log n)^(4/5)) of paper 1 is proved in Lean without a cited theorem. A weaker balancing theorem, with depth O(log^2 n), is proved in Lean. With it the bound O(n^(1/3) (1 + log n)^(11/3)) needs no cited theorem. Theorem 7 of paper 4, a bound for small grammars with explicit constants, is proved in Lean for disjoint counting, also without a cited theorem. The bound of paper 1 is for pairs counted by disjoint occurrences. The bound for small grammars in paper 1, which also covers counting with overlaps and most frequent substrings, word lists with real weights or counted with overlaps, and papers 2 and 3 have no Lean proof. The Lean kernel and the separate checker nanoda accept the proof. The Lean files were written by Claude Opus 5.6, and a second session of the same model checked that the statements match the papers. |
| Human expert review | None yet. |
| Prior work | Charikar et al. (2005) proved the upper bound O((n/log n)^(2/3)). Bannai et al. proved the lower bound Ω(log n / log log n), also for binary strings. Better ratios are known for other algorithms, including an earlier study in this repository. They do not concern Re-Pair. Outside this study the search found no earlier improvement of either bound for Re-Pair. It does not establish priority. |

**Scope and limits** Ties are arbitrary and replacement scans from left to right. The exponent 1/3 holds for both usual counts of a pair, by disjoint occurrences and with overlaps. With overlaps the logarithm has the power four. The exponent 1/3 also holds for the rule that replaces a most frequent substring. For byte-pair encoding on a list of words with counts, let E_j be the number of tokens beyond one per word after j merges, for disjoint counting. For every fixed k the same method bounds E_j/E_0 by 1/j^k times powers of g and of a logarithm. One counting rule must be kept throughout. The lower bound also allows switching between the usual counts. A large gap remains between these two bounds. A later study in this repository, repair-subpolynomial, rules out a loss by a fixed power of the length. The lower bound is asymptotic only. Its explicit form exceeds one from log₂ N = 5,473,632,256 on, so it says nothing about real files. The third paper bounds one part of the output and does not improve the general ratio.

## 상태

| | |
|---|---|
| 결과의 종류 | Re-Pair 근사비의 상한 개선과 더 큰 하한 |
| 증명을 찾은 AI | 논문 1부터 3까지는 OpenAI GPT-6와 GPT-6.3 Astra(Codex에서 실행), 지수 1/3을 얻은 논문 4는 Claude Opus 5.6(Anthropic, Claude Code에서 실행) |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 프로그램으로 작은 문법에서 남는 경계를 추적하고 단계 묶음 1,228가지, 정리의 매개변수를 쓴 경로 768개, 작은 이진 문자열의 실행 6,138가지를 확인했습니다. 데이터가 한 글자일 때는 원래 상수를 그대로 써서 압축된 상태의 264,747,098,176,014비트 입력에 Re-Pair를 끝까지 실행했습니다. 논문 4의 보조정리 1은 무작위 단어 13,067개로 시험했습니다. 보조정리 5는 프로그램 두 개로 20,664개와 14,707개에서 시험했습니다. 어긋난 경우는 없었습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 논문 1부터 3까지 영문 원고에서 다시 유도했고 빈틈을 찾지 못했습니다. 무작위 병합 기록 약 94,700개와 길이 10 이하의 모든 이진 문자열로 상한의 핵심 보조정리를 시험한 결과도 맞았습니다. 앞서 Codex의 GPT-6 검토자들이 단계별로 확인했습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 이 세 논문의 국문 원고는 검토하지 않았습니다. 논문 4는 증명을 찾은 것과 같은 모델인 Claude Opus 5.6의 다른 세션이 영문과 국문을 모두 읽었습니다. 정리 3은 손으로 다시 유도했습니다. 수학에서 틀린 곳은 찾지 못했고, 글에서 빠진 경우 하나를 지적해 넣었습니다. 정리 4부터 7까지도 같은 세션이 읽고 Lean 문장과 견주었습니다. 증명의 단계들을 무작위 단어, 목록, 문법으로 시험했고 어긋난 경우가 없었습니다. 이 세션이 고치라고 한 문장은 모두 고쳤습니다. 인용한 다른 논문의 정리는 어느 검토에서도 다시 증명하지 않았습니다. |
| Lean 증명 | 일부를 증명했습니다. 논문 4의 정리 1과 2, 그리고 겹친 것까지 세는 정리 3의 첫 상한과 가장 자주 나오는 부분 문자열을 바꾸는 정리 4의 상한, 단어 목록에 대한 정리 5를 Lean 4와 Mathlib로 증명했습니다. 같은 문자열을 만드는 문법의 크기와 깊이로 결과의 크기를 묶는 정리입니다. 여기서 O(n^(1/3) (1 + log n)^3)으로, 겹쳐 세면 로그의 네제곱으로 가는 마지막 단계는 Ganardi, Jeż, Lohrey의 균형화 정리를 인용하고, 이 정리는 Lean으로 증명하지 않았습니다. 논문 1의 상한 O(n^(2/5) (1 + log n)^(4/5))은 인용 없이 Lean으로 증명했습니다. 깊이를 O(log^2 n)으로 줄이는 조금 약한 정리는 Lean으로 증명했으므로, O(n^(1/3) (1 + log n)^(11/3))이라는 상한은 인용 없이 성립합니다. 작은 문법에 대한 상한을 상수까지 적은 논문 4의 정리 7도 겹치지 않게 세는 경우에 Lean으로 증명했고, 역시 인용이 없습니다. 논문 1의 상한은 겹치지 않게 세는 경우입니다. 겹쳐 세는 경우와 부분 문자열까지 다루는 논문 1의 작은 문법에 대한 상한, 가중치가 정수가 아니거나 겹쳐 세는 단어 목록, 논문 2와 3은 Lean으로 증명하지 않았습니다. Lean과, 따로 만든 검사기 nanoda가 모두 통과시켰습니다. Lean 파일은 Claude Opus 5.6이 썼고, 같은 모델의 다른 세션이 Lean 문장과 논문이 같은 뜻인지 확인했습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 상한 O((n/log n)^(2/3))은 Charikar 등(2005)이, 하한 Ω(log n / log log n)은 Bannai 등이 이진 문자열까지 포함해 증명했습니다. 이 저장소의 앞선 연구를 비롯해 다른 알고리즘에는 더 좋은 근사비가 알려져 있지만 Re-Pair에 관한 결과는 아닙니다. 이 연구 말고 Re-Pair의 상한이나 하한을 먼저 개선한 연구는 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. |

**적용 범위와 한계** 동률이면 어떤 쌍을 골라도 되고 치환은 왼쪽부터 합니다. 지수 1/3은 쌍을 겹치지 않게 세든 겹친 것까지 세든 성립합니다. 겹쳐 세면 로그가 네제곱입니다. 가장 자주 나오는 부분 문자열을 바꾸는 규칙에서도 지수는 1/3입니다. 횟수가 붙은 단어 목록에 쓰는 바이트 쌍 인코딩에서는 단어마다 하나씩 꼭 남는 토큰을 빼고 셉니다. 고정한 k마다, j번 합친 뒤의 이 수는 처음 수에 1/j^k과 g, 로그의 거듭제곱을 곱한 값을 넘지 않습니다. 겹치지 않게 세는 경우입니다. 상한에서는 빈도를 세는 방식 하나를 끝까지 유지해야 합니다. 하한은 흔히 쓰는 두 방식을 바꿔 가며 써도 성립합니다. 이 연구의 상한과 하한은 차이가 큽니다. 이 저장소의 뒤이은 연구 repair-subpolynomial이 길이의 거듭제곱만큼 손해를 보는 문자열은 없음을 증명했습니다. 하한은 길이가 아주 클 때만 의미가 있습니다. 구체적인 식은 log₂ N이 5,473,632,256 이상일 때부터 1을 넘으므로 실제 파일에 관해서는 말해 주지 않습니다. 세 번째 논문은 결과의 한 부분만 제한하며 전체 근사비를 낮추지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper 1 / 논문 1 | Common cuts and the approximation ratio of Re-Pair: [English](paper/common-cuts/Re-Pair-Common-Cuts-EN-HJ-Yeo.pdf), [Korean](paper/common-cuts/Re-Pair-Common-Cuts-KO-HJ-Yeo.pdf) |
| Paper 2 / 논문 2 | A superlogarithmic lower bound for Re-Pair on binary strings: [English](paper/lower/Superlogarithmic-Loss-for-Re-Pair-EN-HJ-Yeo.pdf), [Korean](paper/lower/Superlogarithmic-Loss-for-Re-Pair-KO-HJ-Yeo.pdf) |
| Paper 3 / 논문 3 | Perfect subtrees in Re-Pair grammars: [English](paper/perfect/Perfect-Subtrees-in-Re-Pair-EN-HJ-Yeo.pdf), [Korean](paper/perfect/Perfect-Subtrees-in-Re-Pair-KO-HJ-Yeo.pdf) |
| Paper 4 / 논문 4 | Re-Pair and the cube root of the length: [English](paper/cube-root/Re-Pair-Cube-Root-EN-HJ-Yeo.pdf), [Korean](paper/cube-root/Re-Pair-Cube-Root-KO-HJ-Yeo.pdf) |
| Source / 원본 | [paper](paper/) |
| Code and data / 코드와 자료 | [code](code/) |
| Lean proof / Lean 증명 | [lean](lean/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/re-pair-grammars), [Korean](https://hyeongjunyeo.vercel.app/math/re-pair-grammars) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B common-cuts/check_cuts.py
python -B lower/check.py
python -B perfect/check.py
python -B cube-root/check.py
```

Keep assertions enabled. The programs use only the Python 3.10+ standard library. Each folder in code has its own check instructions.

Python의 검증문을 켠 상태로 실행하세요. Python 3.10 이상이면 별도 패키지 없이 돌아갑니다. 실행 결과를 보는 방법은 code 안의 폴더마다 적었습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
