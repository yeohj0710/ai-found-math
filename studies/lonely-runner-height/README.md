# Height bounds for the lonely runner conjecture

**외로운 달리기 선수 추측의 속도 상한**

HyeongJun Yeo, College of Pharmacy, Yonsei University

Let N include the stationary observer and let U be the largest speed after dividing by the common gcd. The lonely runner conclusion holds for U ≤ 2.0002N at every N ≥ 2. When ln N ≥ 100 the bound increases to 2.002N. Additional hypotheses on odd speeds or an absent prime permit U ≤ 9N/4.

정지한 한 사람까지 포함해 N명으로 세고, 나머지 속도를 최대공약수로 나눈 뒤 가장 큰 값을 U라고 합니다. 모든 N ≥ 2에서 U ≤ 2.0002N이면 외로운 달리기 선수 추측의 결론이 성립합니다. ln N ≥ 100에서는 2.002N까지 늘어납니다. 홀수 속도에 별도 상한을 두거나 정해진 구간의 소수가 속도에서 빠지는 조건을 더하면 9N/4까지 허용합니다.

![Speed bounds above twice the population](figure.svg)

## Status

| | |
|---|---|
| Result type | Computer-assisted bounds for integer speeds |
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal and ran the AI. The AI developed the proofs. Yeo does not claim credit for finding them. |
| Computer checks | The proofs depend on finite computations. The supplied programs check 19,995,001 populations in 2,440,353 blocks, 63 logical implications and 655 integer certificates. They also check a separate 96-step implication, 2,211,840 weight inequalities and rational error bounds. The all-population result additionally uses cited computations from Ren's Study H, which are outside this replay. Theorem 3 has a hand proof with a separate check of 65,536 assignments. |
| Second AI review | Claude Opus 5.5 (Anthropic) reran every supplied program from a clean copy: the 96-step trace (477 premises, 327 deductions), the 2,211,840 weight inequalities and the final ratio 360012800/362270733, the parity and free-prime margins, the two appendix traces, and the compiled scan of 19,995,001 populations in 2,440,353 blocks with 655 integer certificates. All passed with the stated counts. It did not independently re-derive the analytic reductions, the prime and sieve estimates, or the inputs taken from Ren's Study H. |
| Lean proof | None. |
| Human expert review | None yet. |
| Prior work | Ren's Study H gives U ≤ 2.00005N uniformly and U ≤ 2.00050N at ln N ≥ 850. The present proof extends the permitted excess above 2N using finite implications, weighted counts and a sieve in two stages. The literature search does not establish priority. |

**Scope and limits** N − 1 distinct positive integer speeds, all starting together, with distance at least 1/N from the observer at one common time. For ln N ≥ 27 the bound is (2.00065 − 0.00935/ln N)N. The 9N/4 results each require an additional hypothesis and a population threshold. For example, when ln N ≥ 24, one absent prime in [2N − 0.0015N/ln N, 2N) suffices for that height. The unrestricted conjecture and an unconditional 2.01N bound remain open here.

## 상태

| | |
|---|---|
| 결과의 종류 | 정수 속도의 범위에 관한 컴퓨터 보조 증명 |
| 증명을 찾은 AI | GPT-6.3 Astra (OpenAI), Codex에서 실행 |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했습니다. AI가 증명을 찾았으며 여형준은 증명 자체의 공로를 주장하지 않습니다. |
| 컴퓨터 검산 | 증명은 유한 계산에 의존합니다. 첨부 프로그램은 인원수 19,995,001개를 2,440,353구간으로 나누어 검사하고 논리식 63개와 정수 증명서 655개를 확인합니다. 이와 별도로 96배 조건, 가중치 부등식 2,211,840개와 오차 상한을 검산합니다. 전체 인원수에 대한 결과에는 Ren의 연구 H에서 인용한 계산도 필요합니다. 그 계산 전체를 다시 실행하지는 않았습니다. 정리 3은 손으로 증명한 뒤 65,536가지 배치를 따로 검산했습니다. |
| 다른 AI의 검토 | Claude Opus 5.5(Anthropic)가 첨부 프로그램을 새 사본에서 모두 다시 실행했습니다. 96배 논리식(전제 477개, 추론 327개), 가중치 부등식 2,211,840개와 최종 비율 360012800/362270733, 홀수 속도와 빠진 소수 조건의 여유, 부록의 논리식 두 개, 그리고 인원수 19,995,001개를 2,440,353구간으로 나눈 컴파일 검사와 정수 증명서 655개입니다. 모두 적힌 개수대로 통과했습니다. 해석적 환원, 소수와 체 추정, Ren의 연구 H에서 가져온 입력은 따로 다시 유도하지 않았습니다. |
| Lean 증명 | 없음. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구 | Ren의 연구 H는 모든 인원수에서 2.00005N, ln N ≥ 850에서 2.00050N까지 허용합니다. 여기서는 유한 논리식과 가중치 계산, 두 단계로 소인수를 거르는 방법을 써서 2N을 넘는 범위를 넓혔습니다. 문헌 조사만으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 서로 다른 양의 정수 속도 N − 1개를 다룹니다. 모두 같은 지점에서 출발해 어떤 한 시각에 정지한 사람과의 거리가 모두 1/N 이상이어야 합니다. ln N ≥ 27에서는 (2.00065 − 0.00935/ln N)N까지 보입니다. 9N/4에는 추가 조건과 인원수 조건이 모두 필요합니다. 예를 들어 ln N ≥ 24에서 [2N − 0.0015N/ln N, 2N) 안의 소수가 하나 이상 빠지면 9N/4까지 성립합니다. 속도 제한 없는 추측과 추가 조건 없는 2.01N은 해결하지 못했습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Lonely-Runner-Height-EN-HJ-Yeo.pdf), [Korean](paper/Lonely-Runner-Height-KO-HJ-Yeo.pdf) |
| Source / 원본 | [figure.svg](paper/figure.svg), [layout.typ](paper/layout.typ), [Lonely-Runner-Height-EN-HJ-Yeo.typ](paper/Lonely-Runner-Height-EN-HJ-Yeo.typ), [Lonely-Runner-Height-KO-HJ-Yeo.typ](paper/Lonely-Runner-Height-KO-HJ-Yeo.typ), [references.bib](paper/references.bib) |
| Code and data / 코드와 자료 | [code](code/) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/lonely-runner-height), [Korean](https://hyeongjunyeo.vercel.app/math/lonely-runner-height) |
| Videos / 영상 | None yet. |

## Run the checks / 검산

```sh
# in code
python -B audit_height.py
python -B free_check.py
python -B below_check.py
python -B check_boxes.py
cd finite
g++ -O3 -std=c++17 scan.cpp -o scan
python -B verify.py
```

Run each group in the directory indicated. Keep assertions enabled. Use Python 3.10 or later and a C++17 compiler. The example uses GCC. For MSVC, replace the g++ command with `cl /nologo /O2 /EHsc /std:c++17 /utf-8 scan.cpp /Fe:scan.exe` in an x64 Native Tools prompt. See the [check instructions](code/README.md) for dependencies, expected output and limits.

각 명령은 표시한 폴더에서 실행하세요. 검산할 때는 Python의 검증문을 켜 두세요. Python 3.10 이상과 C++17 컴파일러가 필요합니다. MSVC에서는 위의 cl 명령으로 컴파일하세요. [검산 안내](code/README.md)에서 실행 환경과 결과를 해석하는 방법을 확인할 수 있습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
