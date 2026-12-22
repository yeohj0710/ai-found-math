# Four ways to place nine disks

**원 9개의 최적 배치 네 가지**

Nine disks maximize the product of radii in four positions in a fixed box. Each keeps just one diagonal mirror symmetry.

반지름 곱이 가장 큰 원 9개의 배치는 고정된 상자에서 네 가지입니다. 각각 대각선 하나를 기준으로만 거울 대칭입니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. The certificate covers 46,066 order classes with 242,606 end cases. Two implementations check it. |
| Second AI review | Yes. Claude Opus 5.5 read the original proof note and the checking code on 20 December 2026 and found no error that changes the result. It did not run the programs. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Ignore disk labels. Identifying rotations and reflections of the box leaves one solution.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. 순서 유형 46,066개, 끝 갈래 242,606개로 된 인증서를 두 프로그램이 검산합니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.5가 2026년 12월 20일에 처음 쓴 증명 글과 검산 코드를 읽었고, 결과가 바뀔 오류를 찾지 못했습니다. 프로그램을 직접 돌리지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 원에 붙인 번호는 무시합니다. 상자 전체의 회전과 반사까지 같은 것으로 보면 한 가지입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | No typeset paper. The full argument is in [code/proof.md](code/proof.md). |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/nine), [Korean](https://hyeongjunyeo.vercel.app/math/nine) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=61s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=60s) |

## Run the checks / 검산

```sh
# in code
python -B reconstruct.py
python -B flex.py
node independent.js
```

Slower or compiled checks:

```sh
# in code
python -B check.py
```

The certificate `forest.txt` is stored compressed. Unpack it once with `gzip -dk forest.txt.gz`, or run `python run_checks.py nine` from the repository root.

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
