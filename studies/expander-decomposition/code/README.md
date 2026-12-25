# Finite checks for the two papers

These are small tests. The proofs do not rely on their output. They do not implement the full fast algorithm or test its asymptotic running time.

## Commands

Use Python 3.10 or later in this directory with assertions enabled. The four verification scripts and the compression example use the standard library. Only the last command needs NumPy. No compilation is required. Each command took under one minute on the release machine.

```sh
python -B verify_routing.py
python -B verify_density.py
python -B verify_pipeline.py
python -B verify_compress.py
python -B compress.py
python -B review/check_rounding.py
python -B review/check_trimming_flow.py
python -B review/check_replacement.py
```

The first four commands print JSON. Compare the parsed objects with the corresponding files in [expected](expected/). The scripts use fixed seeds. Python versions can differ in the sequence of samples. The fifth command prints a worked example. It also accepts a JSON file with keys `n` and `edges`. Edges are lists of two vertex indices starting at zero and an optional nonnegative integer weight.

| Program | What it tests | Limit |
|---|---|---|
| `verify_routing.py` | Paths, hierarchy failures, prices, metric partitions and transfer of cuts | Uses direct scans, smaller constants for some runs and synthetic cut comparisons |
| `verify_density.py` | Degree classes, neighborhoods, quotients, intermediate partitions and numerical bounds | Small instances |
| `verify_pipeline.py` | Composition and transfer back to induced subgraphs | Enumerates cuts for the sparse and trimming steps |
| `verify_compress.py` | Three-edge replacement and quadratic forms, using `compress.py` and the finite oracles | Reduced cutoffs expose nontrivial recursion |
| `review/check_rounding.py` | Rational rounding and coloring constants | Up to 4,000 generated rational inputs |
| `review/check_trimming_flow.py` | A separate implementation of the bounded-height flow with exhaustive output cuts | Runs for 45 seconds. The number of cases varies with machine load. |
| `review/check_replacement.py` | A replacement step on 60 graphs and small grid spectra | Reports floating-point estimates. It does not prove a spectral bound. |

The 25 December 2026 review ran 9,507 admissible flow cases, including 3,562 with a removal. The release check ran 8,661, including 3,240 with a removal. Neither run exercised two successive removals. The proof covers that case analytically.

## Paper sources

Compile each TeX file in the paper directory with Tectonic or XeLaTeX. For the Korean editions, make the four static Pretendard files `Pretendard-Regular.otf`, `Pretendard-SemiBold.otf`, `Pretendard-Bold.otf` and `Pretendard-ExtraBold.otf` available to the TeX engine by file name. The [Pretendard distribution](https://github.com/orioncactus/pretendard) supplies these files. They are not bundled with the code.

## 한국어 실행 안내

이 폴더에서 Python 3.10 이상으로 위 명령을 실행합니다. 검산에 쓰는 단정문이 작동하도록 `-O` 옵션을 빼세요. 마지막 명령만 NumPy가 필요합니다. 별도 컴파일은 필요 없습니다. 처음 네 프로그램이 출력한 JSON을 [expected](expected/) 안의 값과 비교할 수 있습니다.

작은 입력에서 재귀가 일어나도록 일부 기준값을 낮추거나 컷을 모두 열거했습니다. 독립 검토에서 작성한 흐름 검사는 45초 동안 실행하므로 점검 건수가 달라집니다. 한 번에 두 집합 이상을 차례로 제거하는 경우는 두 실행에서 나오지 않았습니다. 이 검사는 증명이나 점근 시간 보장을 대신하지 않습니다.

논문 원본은 Tectonic 또는 XeLaTeX으로 조판합니다. 한국어판은 위에 적은 Pretendard 정적 글꼴 네 파일을 TeX에서 파일명으로 찾을 수 있게 두세요.
