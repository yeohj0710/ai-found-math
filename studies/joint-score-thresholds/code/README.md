# Reproduction guide

## Data license / 자료 이용 조건

[ForecastBench](https://www.forecastbench.org/datasets/index.html) data and adaptations, including `matched.csv` and `certificates.csv`, use [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Copyright © 2024–2025 Forecasting Research Institute. See the [file list and changes](../SOURCES.md) for all 20 data files. MIT covers programs and the synthetic examples `toy.json`, `grid.json` and `hundred.csv`.

ForecastBench를 가공한 자료 20개는 CC BY-SA 4.0을 따릅니다. 프로그램과 직접 만든 예시 세 개에는 MIT를 적용합니다. [파일별 적용 범위와 가공 내역](../SOURCES.md)을 확인하세요.

## Offline calculation

Make a fresh copy of the study folder and enter its `code` directory. Use Python 3.11 or newer, tested with CPython 3.13.14. Preserve the distributed line endings for the three hashed inputs listed below. These are sequential, single-process standard-library programs. No compiler, solver package, network or paid service is needed. Do not pass `-O` or `-OO` because the checks use assertions. No individual offline check took over a minute on the test machine.

Run the first two commands to check the supplied results without changing any file. Run the rest to regenerate them in the copy and verify them again.

```text
python -B verify.py
python -B check_panels.py
python -B solver.py
python -B evaluate.py
python -B sensitivity.py
python -B examples.py
python -B dimension.py
python -B hundred.py
python -B revision.py
python -B verify.py
python -B check_panels.py
```

Expected checks

- `verify.py` integrates the elementary losses independently in error coordinates. It verifies 1,585 primary questions, 540 primal and dual certificates (249 finite, 27 endpoint only and 264 impossible), all subsets in 36 designs and 186 primary fixed evaluations. These include 62 discovery evaluations and 124 later evaluations, counting both the threshold and strict examples.
- `check_panels.py` checks identities, dates, coverage, 324 fixed rows including the 186 primary rows and 1,660 fixed-score comparisons after event or source deletions or equal group weighting. It reads the published metadata. It cannot certify the truth of a source record, the quality of a family assignment or the time of an individual submission.
- `solver.py` computes discovery choices only. It checks the existing `lock.json` byte for byte. `evaluate.py` evaluates the frozen rules before refitting each round. `sensitivity.py` produces deletion tables and examples.
- `examples.py` checks 280 constructed subsets, all 2,809 ordered pairs of three-column rows with entries in {−2,−1,0,1,2} and negative row sums, and five ties or boundary cases. It uses rational enumeration of basic solutions for one and two rivals. The six-question example in Figure 1 is the entry with h = 1/4 in `toy.json`.
- `dimension.py` checks 200 subset cases and generates `grid.json` with exact multiplicities for grids of six and twenty bands. It never expands large counts. `hundred.py` makes a literal 100-row table. Its four scenario prefixes are equal, higher, endpoint and impossible. Each has the same outcome column and leader reports. The Brier means are 43/4000, 55/4000, 55/4000 and both individual thresholds are 1/3. The joint thresholds in the closed problem are 1/3, 2/3, 1 and infeasible. All calculations in these examples are rational.

## Data and interpretation

The local pre-analysis plan, in Korean, is preserved as originally written. The selection rule excluded December 6, required three developers, 30 questions and 15 event groups per stratum and round, considered offsets of 84 and 112 days and favored both strata, then more developers and earlier dates. The data gate was passed without relaxing the cutoffs. This was a local plan, with no external registration. The original handling instruction in the plan describes the analysis stage. [Data attribution and reuse](../SOURCES.md) apply to this distribution.

| File | SHA-256 | Line endings |
|---|---|---|
| plan.md | cf107c785f1bf3e4240786fed20975e41edb12406a2061b73e988680f49807a3 | LF |
| lock.json | 595b7623bb1be5083586f3e2b472c254a971d1fff507df27ad1f00f5b07fa138 | LF |
| matched.csv | dfa215cd8bd177d03f15f414e046764e4ec2f14be7c34d903fd4b7a089d1c83e | CRLF, UTF-8 BOM |

- `matched.csv` contains the historically confirmed pool, including flags for exclusions and sensitivity. Public titles and links have been blanked after event grouping. The 1,690 rows retain identifiers, directions, dates, outcomes, event labels, the probability vector and imputation flags. Use kept=True and all imputed flags zero. ADGOX denotes the ordered runs of Anthropic, DeepSeek, Google, OpenAI and xAI in Table 2. Distinct run settings are recorded separately in `eligible.csv`.
- `panels.csv` shows all 24 date triples. `selection.json` records the chosen files. `history.csv`, `exclusions.csv` and `sources.json` track historical confirmation. A post-lock spelling audit is marked in `events.py` and discussed in the paper. It removed two rows from each statistical validation set. The discovery scores and lock did not change. The script `revision.py` replays these changes in `revision.csv` from the archived identifiers.
- In case names, M denotes market questions and S statistical series. The number is the total number of raw bands. The suffix sym uses mirrored pairs and free allows asymmetric weights. Keep all forecasts and the rule common to all questions.
- `thresholds.csv` reports separately fitted rounds. `second_pct` is the second smallest individual threshold, `pct2` the least joint threshold across all pairs and `gap_pp` their difference in percentage points. Infinity minus infinity is undefined. `certificates.csv` lists all nonempty rival subsets for each design. The multipliers q follow the order in rivals. Use B_q and H_q for the lower bound. The column closed records an exact fraction, including one if available only at the excluded endpoint. Impossible cases have no closed value. Both endpoint-only and impossible cases have infinite admissible threshold.
- `weights` and `strict_weights` are actual added masses on one-based bands. Their sum is the replacement share. The remainder is Brier. In `lock.json` the field p instead gives normalized proportions and indexes columns from zero. All fitted leaders were unique. The solver for three or more rivals assumes positive initial gaps. The strict example moves an additional one percent of the remaining uniform component. It gives an explicit witness. The strict infimum is unattained.
- `fixed.csv` always compares with the discovery leader. Negative differences favor the rival. Primary and primary_strict use the main rows. Include adds flagged imputed entries. Fresh removes series present in discovery. New_vs_both additionally drops groups or series from the earlier validation round when evaluating the last round. Suffix _strict applies the larger share. `coverage.csv` counts the rows in each variant.
- `bands.csv` contains integrated losses. `cases.csv` gives row contributions at the chosen five-point bands. Under symmetry its group_weight covers both reflected bands. `leave_event.csv` and `leave_source.csv` distinguish refitted comparisons from fixed-rule differences. When no two-rival rule is admissible in discovery, the fixed columns report the single-rival test. The diagnostic tables are `leave_summary.csv` and `sensitivity.csv`.

## Optional rebuild from the original processed stream

**Potentially slow, over one minute with network access.** No compiled code is required. This step is unnecessary for the offline checks. Use a separate fresh copy with the manifests in place and no sibling scratch directory named `etc`. Provide the exact 25 December 2026 compressed processed file in the working directory. The live URL changes. A different version must not be substituted. The script checks the hash during one sequential pass and creates a reduced SQLite projection beside the code directory. The matching scripts fetch only the pinned public question and resolution files if not already cached. They compare SHA-256 values with `sources.json`. The first-publication timestamps are recorded metadata. Follow these commands with the offline calculation above.

```text
python -m pip install requests==2.34.2
python -B ingest.py processed_forecast_sets.tar.gz
python -B panels.py
python -B events.py
python -B audit.py
```

The archive generation, full digest, release license and historical links are in [SOURCES.md](../SOURCES.md). The distribution includes the reduced analytical input for reproducibility independently of live archive availability.

## Paper sources

Both PDFs are included. The numerical checks need no typesetting tools. For an optional rebuild use the Python package typst 0.15.2, which embeds the Typst 0.15.1 compiler. It uses a prebuilt native extension. With static Pretendard, Arial, Libertinus Serif and New Computer Modern Math available to Typst, run the following commands in the copied code directory. No local compilation of the extension was needed. Typesetting took less than a minute. Additional font directories may be supplied as arguments to typeset.py.

```text
python -m pip install typst==0.15.2
python -B typeset.py
```

## Independent checks / 별도 검토

Claude Opus 5.6 wrote `review/check_thresholds.py`. It reads `../matched.csv` from the `review` directory. From `code/` run the following commands.

~~~sh
python -m pip install numpy scipy
cd review
python -B check_thresholds.py
~~~

Compare the six rows with Table 1. Each band mean check should be true and the last line should report 400 constructions and zero failures. This floating-point linear program includes the closed endpoint. In the 7 December 2025 market row it prints 100.00% for two entries. The paper denotes these cases by infinity because a strictly positive Brier component is required. See `certificates.csv` for exact feasibility. The check does not reconstruct source data or event groups.

검토 프로그램은 `review` 폴더에서 바로 위 폴더의 `matched.csv`를 읽습니다. 여섯 행을 표 1과 대조하세요. 무작위 예시 400개에서 실패 건수는 0입니다. 2025년 12월 7일 시장 문항에서 두 칸에 찍히는 100.00%는 브라이어 비중을 전부 없앤 경우입니다. 논문은 브라이어 비중이 양수일 때만 허용하므로 해당 칸에 무한대를 표시합니다. 정확한 판정은 `certificates.csv`에서 확인할 수 있습니다. 이 검토는 원자료 수집과 사건 묶음을 다시 확인하지 않았습니다.
