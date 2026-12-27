# Tokens left by greedy byte-pair encoding

**탐욕적 바이트 쌍 인코딩이 남기는 토큰 수**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For every sufficiently large n, a binary word of length n can be reduced to one token within a budget for which greedy byte-pair encoding leaves Ω(n/log log n) tokens. The matching upper bound gives a tight worst-case length ratio. The example works for every way of resolving ties and switching between raw and replacement counts.

길이가 충분히 큰 모든 n에 대해 다음과 같은 이진 문자열을 만들 수 있습니다. 병합 순서를 잘 고르면 토큰 하나만 남지만, 같은 횟수로 탐욕적 바이트 쌍 인코딩을 하면 Ω(n/log log n)개가 남습니다. 이 하한은 알려진 상한과 차수가 같으며 빈도 계산법과 동률 처리에 관계없이 성립합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Matching worst-case bounds and an explicit binary construction |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI chose the question, developed the arguments and wrote the proofs. Yeo does not claim credit for them. |
| Computer checks | Tests only. The proof does not depend on them. The checks cover the 24 initial orders, cell schedules, projected frequencies, 5,292 budget choices and small end-to-end examples. |
| Second AI review | Yes. Claude Opus 5.6 (Anthropic) re-derived all four parts of the theorem from the English text and found no error. Small exact simulations agreed. An earlier GPT-6.3 Astra reader in Codex found a pair counted wrongly at a delimiter, which was corrected before that review. In a separate session Claude Opus 5.6 went through the whole English proof once more, statement first, and found no error. The reviews did not re-prove the cited theorems or check the Korean text. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | Baliga, Xie and Byju (arXiv 2611.07346v3, Theorem 7 and Corollary 58) already proved for greedy merging on one binary string that the worst ratio has order n/log n when the number k of merges is of order n/log n. Their Theorem 5 also gives the upper order n/log k for the tokens that greedy leaves. This study adds lower bounds of order n/log k for every prescribed k from 256 log₂ n to n/(10^5 log₂ n), with k ≥ 2^36, and with them the larger overall worst case n/log log n. Kozma and Voderholzer gave bad inputs whose alphabet grows. An earlier study in this repository concerns the best ratio of any polynomial-time algorithm. No priority claim is made. |

**Scope and limits** The objective is the number of tokens left on one training string. For every prescribed k with k ≥ 2^36 and 256 log₂ n ≤ k ≤ n/(10^5 log₂ n), the worst length ratio is Θ(n/log k). The result does not estimate held-out performance or completed Re-Pair grammar size.

## 상태

| | |
|---|---|
| 결과의 종류 | 최악의 비율을 정하는 상한과 하한, 이진 문자열 구성 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. 문제를 고르고 증명을 만들고 쓴 것은 AI입니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 초기 순서 24가지, 한 칸의 병합 순서, 단계별 빈도, 병합 횟수 5,292가지와 작은 입력의 전체 병합 과정을 확인했습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.6(Anthropic)이 영문 원고에서 정리의 네 부분을 모두 다시 유도했고 오류를 찾지 못했습니다. 작은 입력의 정확한 모의실험도 맞았습니다. 그 전에 Codex의 GPT-6.3 Astra 검토자가 구분 기호 근처에서 잘못 센 쌍을 찾아 고쳤습니다. 따로 연 대화에서 Claude Opus 5.6이 영문 증명 전체를 정리부터 다시 따라가며 한 번 더 확인했고 오류를 찾지 못했습니다. 인용한 다른 논문의 정리와 국문 원고는 검토하지 않았습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 이진 문자열 하나에 탐욕적 병합을 쓸 때, 병합 횟수 k가 n/log n 정도이면 최악의 비율이 n/log n 차수라는 사실은 Baliga, Xie, Byju(arXiv 2611.07346v3, 정리 7과 따름정리 58)가 먼저 증명했습니다. 탐욕적 병합이 남기는 토큰 수의 상한 n/log k도 그 논문의 정리 5에 있습니다. 이 연구가 더한 것은 k ≥ 2^36이면서 256 log₂ n부터 n/(10^5 log₂ n)까지인 모든 k에서 성립하는 n/log k 차수의 하한과, 여기서 나오는 더 큰 전체 최악값 n/log log n입니다. Kozma와 Voderholzer는 글자 종류가 늘어나는 나쁜 입력을 만들었습니다. 이 저장소의 앞선 연구는 다항 시간 알고리즘 전체의 최선 비율을 다룹니다. 최초라고 주장하지 않습니다. |

**적용 범위와 한계** 학습 문자열 하나에 남은 토큰 수를 비교합니다. k ≥ 2^36이고 256 log₂ n ≤ k ≤ n/(10^5 log₂ n)인 범위에서는 병합 횟수 k를 미리 정해도 최악의 비율이 Θ(n/log k)입니다. 새 문자열에서의 성능과 완성된 Re-Pair 문법 크기는 다루지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Greedy-BPE-Residual-Length-EN-HJ-Yeo.pdf), [Korean](paper/Greedy-BPE-Residual-Length-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Greedy-BPE-Residual-Length-EN-HJ-Yeo.typ](paper/Greedy-BPE-Residual-Length-EN-HJ-Yeo.typ), [Greedy-BPE-Residual-Length-KO-HJ-Yeo.typ](paper/Greedy-BPE-Residual-Length-KO-HJ-Yeo.typ), [layout.typ](paper/layout.typ), [references.typ](paper/references.typ) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/greedy-bpe), [Korean](https://hyeongjunyeo.vercel.app/math/greedy-bpe) |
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
