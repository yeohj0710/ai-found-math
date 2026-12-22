# Two sizes for three disks, one for four

**세 원은 두 크기, 네 원은 한 크기**

In a unit square, three disks win with two large radii and one small one. Four must all have radius 1/4.

단위 정사각형에서 원 3개의 반지름 곱은 큰 원 2개와 작은 원 1개일 때 최대입니다. 4개일 때는 반지름이 모두 1/4이어야 합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof for three disks. The case of four disks is proved by hand. |
| Second AI review | Yes. Claude Opus 5.5 read the original proof note and the checking code on 20 December 2026 and found no error that changes the result. It did not run the programs. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** Tangency is allowed. The objective is the product of radii, distinct from total area.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 원 3개에서는 계산이 증명의 일부입니다. 원 4개는 손으로 증명했습니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.5가 2026년 12월 20일에 처음 쓴 증명 글과 검산 코드를 읽었고, 결과가 바뀔 오류를 찾지 못했습니다. 프로그램을 직접 돌리지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 서로 닿아도 되지만 내부는 겹치지 않습니다. 원이 덮은 넓이의 합은 다른 문제입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | No typeset paper. The full argument is in [code/proof.md](code/proof.md). |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/circles), [Korean](https://hyeongjunyeo.vercel.app/math/circles) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=E3Gigv1pCUI&t=40s), [English](https://www.youtube.com/watch?v=BeogouktTWo&t=39s) |

## Run the checks / 검산

```sh
# in code
python -B check3.py
python -B constants.py
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
