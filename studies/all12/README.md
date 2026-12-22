# Three sizes for twelve squares

**정사각형 12개의 세 가지 크기**

The best side product beats the reference table by 9.16%. Every winner needs three sizes in counts of six, four and two.

12개의 변 길이를 곱한 최고점은 당시 공개표보다 9.16% 높습니다. 최고점에 이르려면 세 크기의 조각이 각각 6개, 4개, 2개 필요합니다.

![Figure](figure.svg)

## Status

| | |
|---|---|
| Result type | Maximum proved |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the goals, ran the AI and publishes the result, without claiming credit for the proof. The AI picked most of the specific problems. |
| Computer checks | Part of the proof. A C++ program covers all 479,001,600 permutations. |
| Second AI review | Yes. Claude Opus 5.5 read the original proof note and the checking code on 20 December 2026 and found no error that changes the result. It did not run the programs. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | No claim of being first. |

**Scope and limits.** The maximum assumes parallel edges. With rotations this is a guaranteed lower bound.

## 상태

| | |
|---|---|
| 결과의 종류 | 최댓값 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 목표를 정하고 AI를 돌려 결과를 공개합니다. 증명 자체의 공로는 주장하지 않습니다. 구체적인 문제는 대부분 AI가 골랐습니다. |
| 컴퓨터 검산 | 계산이 증명의 일부입니다. C++ 프로그램이 순열 479,001,600개를 모두 다룹니다. |
| 다른 AI의 검토 | 있음. Claude Opus 5.5가 2026년 12월 20일에 처음 쓴 증명 글과 검산 코드를 읽었고, 결과가 바뀔 오류를 찾지 못했습니다. 프로그램을 직접 돌리지는 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 최초 여부 | 최초라고 주장하지 않습니다. |

**적용 범위와 한계.** 상자와 평행한 경우의 최댓값입니다. 기울여도 되는 문제에서는 이 점수 이상이 가능하다는 뜻입니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | No typeset paper. The full argument is in [code/proof.md](code/proof.md). |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/all12), [Korean](https://hyeongjunyeo.vercel.app/math/all12) |
| Videos / 영상 | [Korean](https://www.youtube.com/watch?v=PmDb07ZFyag), [English](https://www.youtube.com/watch?v=33rolxFb_mU) |

## Run the checks / 검산

```sh
# in code
python -B exact.py
python -B orders.py sharp.txt
```

Slower or compiled checks:

```sh
# in code
c++ -std=c++17 -O3 verify.cpp -o check && ./check
c++ -std=c++17 -O3 residual.cpp -o check && ./check
```

Do not use `python -O`. Some programs rely on assertions.

Papers, text and figures: CC BY 4.0. Code: MIT. Exceptions: [NOTICE](../../NOTICE.md). Found an error? [Open an issue](https://github.com/yeohj0710/ai-found-math/issues).
