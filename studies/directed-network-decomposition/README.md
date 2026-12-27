# Directed network decomposition with k colours and the girth of digraphs

**일방통행 그래프의 k색 분해와 가장 짧은 순환**

HyeongJun Yeo, College of Pharmacy, Yonsei University

The vertices of a digraph on N vertices can be coloured with k colours so that two vertices which reach each other inside one colour are at distance at most a constant times N^(1/k) in the whole digraph. It follows that a digraph which cannot be coloured with k colours without a one-coloured directed cycle has a directed cycle of length at most a constant times N^(1/k). For a fixed number of colours both bounds are sharp up to the constant.

점 N개를 화살표로 이은 그래프가 있습니다. 점을 k가지 색으로 잘 칠하면, 같은 색 점만 밟고 서로 오갈 수 있는 두 점은 전체 그래프에서 항상 가깝습니다. 그 거리는 N의 k제곱근에 상수를 곱한 값을 넘지 않습니다. 이 상수는 k에만 달려 있습니다. 여기서 순환에 관한 사실도 나옵니다. k가지 색을 어떻게 칠해도 한 가지 색으로만 된 순환이 남는 그래프에는, 길이가 N의 k제곱근에 상수를 곱한 값 이하인 순환이 꼭 있습니다. 상수를 빼면 두 결과 모두 더 줄일 수 없습니다.

![Figure](figure.svg)

The figure shows nine players in three teams. In each team they beat each other in a circle, and every player of a team beats every player of the next team. However the nine are split into two groups, one group contains a cycle.

그림은 세 명씩 세 팀으로 나뉜 아홉 명입니다. 팀 안에서는 서로 물고 물리고, 한 팀의 모두가 다음 팀의 모두를 이깁니다. 아홉 명을 두 무리로 어떻게 나눠도 한 무리 안에 순환이 남습니다.

## Status

| | |
|---|---|
| Result type | Graph theorem, sharp up to a constant factor, with a full Lean proof |
| Found by | Claude Opus 5.6 (Anthropic), run in Claude Code |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal, ran the AI and publishes the result. The AI found the proof. Yeo does not claim credit for it. |
| Computer checks | Yes. All four statements are proved in Lean 4. The Lean kernel and the separate checker nanoda accept them. A short Python program also tries every colouring of six small examples of the lower bound. The text of the paper itself is not machine-checked. |
| Second AI review | Yes, by the same model. Another Claude Opus 5.6 session checked that the four Lean statements mean what the paper claims and read the paper’s proof against the Lean files. It found no wrong step. It found one missing hypothesis in the text, which was added. It did not read every line of the Lean proofs. A shared blind spot is possible. |
| Lean proof | The whole result. Lean 4 proves both theorems and shows that both are sharp up to the constant, with the standard axioms only. A variant of the short argument for undirected graphs in Section 1 is proved as well. Whether the Lean statements match the paper still has to be read by a person. |
| Human expert review | None yet. |
| Prior work | Keevash, Li, Mohar and Reed proved the lower bound and an upper bound with logarithmic factors in 2013, and mention a conjecture of Mohar that there is no logarithm for two colours. For undirected graphs the decomposition follows from Linial and Saks (1993) and the method of Papasoglu. An AI search found no version without logarithms for digraphs. Some sources were not searched, so this does not establish priority. |

**Scope and limits** The constant depends on k and is very large. The result is not meant for graphs of practical size, and no fast algorithm is claimed.

## 상태

| | |
|---|---|
| 결과의 종류 | 상수배까지 정확한 그래프 정리와 전체 Lean 증명 |
| 증명을 찾은 AI | Claude Opus 5.6(Anthropic), Claude Code에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했으며 결과를 공개합니다. 증명은 AI가 찾았습니다. 여형준은 증명을 자기 공로로 내세우지 않습니다. |
| 컴퓨터 검산 | 있음. 네 정리를 모두 Lean 4로 증명했습니다. Lean과, 따로 만든 검사기 nanoda가 모두 오류 없이 통과시켰습니다. 하한을 보이는 작은 예 여섯 개는 짧은 Python 프로그램으로 색칠을 전부 시험했습니다. 논문에 글로 쓴 설명은 기계가 확인하지 않았습니다. |
| 다른 AI의 검토 | 있음, 다만 같은 모델입니다. 따로 연 Claude Opus 5.6 세션이 Lean 문장 네 개가 논문의 정리와 같은 뜻인지 확인했고, 논문의 증명을 Lean 파일과 맞춰 읽었습니다. 틀린 단계는 찾지 못했습니다. 빠진 가정 하나를 찾아 논문에 넣었습니다. Lean 증명을 한 줄씩 다 읽지는 않았습니다. 같은 모델이라 똑같은 실수를 놓쳤을 수도 있습니다. |
| Lean 증명 | 결과 전체를 증명했습니다. 두 정리와, 상수를 빼면 더 줄일 수 없다는 것까지 Lean 4로 증명했고 표준 공리만 썼습니다. 1절에 있는 양방향 그래프의 짧은 증명도 조금 바꾼 형태로 Lean에 옮겼습니다. Lean에 적은 문장이 논문과 같은 뜻인지는 사람이 읽어 봐야 합니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | Keevash, Li, Mohar, Reed가 2013년에 순환 길이의 하한을 증명했고, 상한은 로그가 붙은 꼴로 증명했습니다. 그 논문은 색이 두 개면 로그를 뺄 수 있다는 Mohar의 추측을 소개합니다. 모든 길이 양방향인 그래프의 경우는 Linial과 Saks(1993)의 결과와 Papasoglu의 방법으로 이미 알 수 있습니다. AI가 문헌을 찾아봤지만 일방통행 그래프에서 로그가 없는 결과는 보지 못했습니다. 찾아보지 못한 문헌도 있어서, 전에 없던 결과라고 말할 수는 없습니다. |

**적용 범위와 한계** 상수는 k에 따라 다르고 매우 큽니다. 그래서 실제로 쓰는 크기의 그래프에는 도움이 되지 않습니다. 빠른 계산법을 찾았다는 뜻도 아닙니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Directed-Network-Decomposition-EN-HJ-Yeo.pdf), [Korean](paper/Directed-Network-Decomposition-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Directed-Network-Decomposition-EN-HJ-Yeo.md), [Korean text](paper/Directed-Network-Decomposition-KO-HJ-Yeo.md), [make.mjs](paper/make.mjs) |
| Lean proof / Lean 증명 | [lean](lean/README.md) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/directed-network-decomposition), [Korean](https://hyeongjunyeo.vercel.app/math/directed-network-decomposition) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in lean, after installing elan
lake exe cache get
lake build
lake env lean Check.lean

# in code
python -B check.py
```

The Lean files are the proof. `Check.lean` prints the main statements and the axioms. The Python program only tries small examples.

증명은 Lean 파일에 있습니다. `Check.lean`은 주요 정리와 거기에 쓴 공리를 보여 줍니다. Python 프로그램은 작은 예만 시험합니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
