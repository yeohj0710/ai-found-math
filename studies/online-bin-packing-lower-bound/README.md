# A lower bound for online bin packing by branching before the adaptive stage

**작은 물건 단계에서 분기하는 온라인 빈 패킹 하한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

A packing algorithm must place each item immediately, before it knows what comes next. Two different continuations of the same small items force a loss in a shared bin. Repeating this choice gives an asymptotic lower bound of 1.54278453765467… on the ratio to the minimum number of bins with advance knowledge. The lower bound of Balogh, Békési, Dósa, Epstein and Levin is approximately 1.542780906473.

물건이 올 때마다 다음 물건을 모르는 채로 상자를 골라야 합니다. 작은 물건을 똑같이 보낸 뒤 두 가지로 이어 가면 이미 채운 상자에서 손실이 생깁니다. 이 선택을 반복하면 입력을 미리 알 때 필요한 상자 수와 비교한 최적 점근 경쟁비가 1.54278453765467… 이상임을 증명할 수 있습니다. Balogh, Békési, Dósa, Epstein, Levin의 기존 하한은 1.54278090647296…입니다.

![Two continuations of the same partially filled bin](figure.svg)

## Status

| | |
|---|---|
| Result type | Asymptotic lower bound for all deterministic online bin packing algorithms |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the branching proof and checks. Yeo does not claim credit for the proof. |
| Computer checks | The proof is analytic and does not depend on code. At depth two an exact check covers 12,642 relaxed loads and 7,545 pairs of counts. A separate program by the same AI checks depths 1 through 7, all stop coefficients and a rational enclosure of the limiting root. |
| Second AI review | Claude Opus 5.6 (Anthropic) read the whole proof and found no gap. With its own program, written from the statement and Sections 3 to 9 only, it recomputed the stop coefficients, offline costs and item weights and found the same bound at depths 1 to 6 (depth 2 gives 1.542784520462848, the limit 1.542784537654672851759241300...). At depth two it searched bin contents with actual sizes and both extreme adaptive sizes and obtained the caps 300 and 288 for bins opened by V and W and 301 for bins with U (sampled). It did not separately re-derive the median rule for arbitrary lengths beyond reading it. |
| Lean proof | In part. The bound 1.5427845, which the paper reaches at depth two, is proved in Lean 4 with Mathlib for every deterministic online algorithm and every additive constant. The slightly larger limit 1.54278453765467... over all depths is not. The Lean kernel and the separate checker nanoda accept the proof. The paper is older than the Lean proof and still says that there is none. The Lean files were written by Claude Opus 5.6, and a second session of the same model checked that the statements match the paper. |
| Human expert review | None yet. |
| Prior work | The adaptive items and their three continuations come from Balogh, Békési, Dósa, Epstein and Levin. Martin studied extensions preserving the original batches and tested several prefix changes. This proof combines different small sizes, a choice of when to begin the adaptive stage, and integer rounding of a joint bin weight. The literature search did not establish priority. |

**Scope and limits** Classical unit bins, arbitrary order, immediate placement, no moves and deterministic algorithms. The additive constant can be arbitrary and independent of the input. The proof gives finite rational inputs at every fixed depth. The exact ratio is still open. Randomized algorithms are outside the proof.

## 상태

| | |
|---|---|
| 결과의 종류 | 모든 결정론적 온라인 빈 패킹 알고리즘의 점근 하한 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 분기 논증과 검산 코드를 만들었습니다. 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 수학적 증명에 컴퓨터 검산은 필요 없습니다. 깊이 2에서는 제약을 완화한 부피 12,642개와 개수 조합 7,545개를 유리수로 확인했습니다. 같은 AI가 따로 작성한 프로그램으로 깊이 1부터 7까지 모든 중단점의 계수를 확인하고 극한의 근을 분수로 감쌌습니다. |
| 다른 AI의 검토 | Claude Opus 5.6(Anthropic)가 증명 전체를 읽었고 빈틈을 찾지 못했습니다. 정리와 3절부터 9절만 보고 따로 짠 프로그램으로 중단점 계수, 오프라인 비용, 물건 가중치를 다시 계산해 깊이 1부터 6까지 같은 하한을 얻었습니다(깊이 2는 1.542784520462848, 극한은 1.542784537654672851759241300...). 깊이 2에서는 실제 크기와 적응 물건의 양 끝 크기로 상자 내용을 탐색해 V와 W로 연 상자의 상한 300과 288, U가 든 상자의 상한 301(표본 탐색)을 확인했습니다. 임의 길이에서 중앙값 규칙이 성립한다는 부분은 읽기만 하고 따로 다시 유도하지 않았습니다. |
| Lean 증명 | 일부를 증명했습니다. 논문의 깊이 2에서 얻는 하한 1.5427845를 모든 결정론적 온라인 알고리즘과 모든 덧셈 상수에 대해 Lean 4와 Mathlib로 증명했습니다. 모든 깊이를 합쳐 얻는, 이보다 조금 큰 극한값 1.54278453765467...은 Lean으로 증명하지 않았습니다. Lean과, 따로 만든 검사기 nanoda가 모두 통과시켰습니다. 논문은 Lean 증명보다 먼저 나와서 Lean으로 검증하지 않았다고 적혀 있습니다. Lean 파일은 Claude Opus 5.6이 썼고, 같은 모델의 다른 세션이 Lean 문장과 논문이 같은 뜻인지 확인했습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | 배치를 보고 크기를 바꾸는 물건과 그 뒤의 세 갈래는 Balogh, Békési, Dósa, Epstein, Levin의 연구에서 왔습니다. Martin은 원래 묶음을 유지하는 확장을 연구하고 앞부분을 바꾸는 실험도 했습니다. 여기서는 작은 물건의 크기를 바꾸고 다음 단계로 넘어갈 시점을 나눈 뒤 같은 상자의 가중치를 합해 정수 상한을 얻었습니다. 문헌 조사만으로 선취권을 판단할 수 없습니다. |

**적용 범위와 한계** 용량 1인 상자에 임의 순서로 오는 물건을 즉시 넣고 다시 옮기지 않는 결정론적 알고리즘을 다룹니다. 입력과 무관한 덧셈 상수는 얼마든지 허용합니다. 각 깊이에서 유한한 유리수 입력을 만듭니다. 최적 경쟁비의 정확한 값은 미해결입니다. 무작위 알고리즘에는 이 증명을 적용하지 않습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Online-Bin-Packing-Lower-Bound-EN-HJ-Yeo.pdf), [Korean](paper/Online-Bin-Packing-Lower-Bound-KO-HJ-Yeo.pdf) |
| Source / 원본 | [Online-Bin-Packing-Lower-Bound-EN-HJ-Yeo.tex](paper/Online-Bin-Packing-Lower-Bound-EN-HJ-Yeo.tex), [Online-Bin-Packing-Lower-Bound-KO-HJ-Yeo.tex](paper/Online-Bin-Packing-Lower-Bound-KO-HJ-Yeo.tex) |
| Code and data / 코드와 자료 | [code](code/) |
| Lean proof / Lean 증명 | [lean](lean/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/online-bin-packing-lower-bound), [Korean](https://hyeongjunyeo.vercel.app/math/online-bin-packing-lower-bound) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B check_fork.py
python -B check_series.py
```

Run each group in the directory indicated. Keep assertions enabled. Both checks use only the Python 3.10+ standard library. See the [check instructions](code/README.md) for dependencies, expected output and limits.

각 명령은 표시한 폴더에서 실행하세요. 검산할 때는 Python의 검증문을 켜 두세요. Python 3.10 이상에서 별도 패키지 없이 실행할 수 있습니다. [검산 안내](code/README.md)에서 실행 환경과 결과를 해석하는 방법을 확인할 수 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
