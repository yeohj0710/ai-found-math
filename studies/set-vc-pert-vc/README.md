# An unbounded gap between SET-VC and PERT-VC

**SET-VC와 PERT-VC 사이의 무한히 커지는 격차**

HyeongJun Yeo, College of Pharmacy, Yonsei University

For every integer d of at least two there is a countable class of binary rules with SET-VC equal to one and PERT-VC equal to d. Its ordinary VC dimension is also d. Editing each rule separately, within any fixed finite budget, cannot lower the dimension. This answers Open Question 1.4 of Ben-David, Hanneke, Mansouri and Shaeiri, which asks whether the two numbers can differ.

점마다 0이나 1을 붙이는 규칙의 모음을 다룹니다. 큰 무리를 통째로 구분하는 능력을 재는 SET-VC는 1이지만, 답을 고친 뒤에도 남는 구분 능력을 재는 PERT-VC는 원하는 정수 d와 같은 모음을 만들었습니다. d는 2 이상이면 됩니다. 규칙마다 고칠 수 있는 점의 수를 아무리 크게 정해도, 모든 규칙에 같은 한도를 적용하면 차원은 d보다 낮아지지 않습니다. 두 값이 다를 수 있는지 물은 Ben-David 등의 공개 질문 1.4에 대한 답입니다.

![Figure](figure.svg)

The rings mark two points. The four green lines give the four possible answers on them.

고리로 표시한 두 점에 직선 네 개가 네 가지 답을 하나씩 줍니다.

## Status

| | |
|---|---|
| Found by | GPT-6.3 Astra (OpenAI), run in Codex |
| Human role | HyeongJun Yeo, College of Pharmacy, Yonsei University, set the research goal, ran the AI and publishes the result. The AI found the construction and the proof. Yeo does not claim credit for them. |
| Computer checks | The proof is independent of computation. Python checks cover all 65,536 families on four points for the counting inequality at d=2,3 and all 625 assignments of up to one edit per line on the order-two plane. It also checks the diagram and finds shattered sets after seeded edits at (q,d,k)=(101,2,50) and (37,3,2). |
| Second AI review | Yes, two readers. GPT-6.2 Sol, seeing only the English proof, re-derived the counting bound, checked repeated samples, additions and deletions, coinciding representatives, the largest edit budgets and the step to the infinite domain, and found no gap. Claude Opus 5.6 then checked the English proof line by line, compared Open Question 1.4 and Definitions 2.6 to 2.8 with the original paper, and read the Korean text against the English one. It found no error. |
| Lean proof | None. |
| Human expert review | None yet. |
| Novelty | The 2026 preprint asks whether SET-VC and PERT-VC can differ. Searches through 29 December 2026 by terminology, author, identifier and incidence geometry found no matching solution. This does not establish priority. |

**Scope and limits** The construction uses a countable union of finite planes and d ≥ 2. On a single plane the least per-rule edit budget to drop below d is asymptotic to the graph size as the prime grows for fixed d. This separation does not determine the optimal sample complexity under deterministic labels.

## 상태

| | |
|---|---|
| 찾은 AI | Codex에서 실행한 GPT-6.3 Astra (OpenAI) |
| 사람이 한 일 | 여형준(연세대학교 약학대학)은 연구 목표를 정하고 AI를 실행했으며 결과를 공개합니다. 예와 증명은 AI가 찾았습니다. 여형준은 증명을 자기 공로로 내세우지 않습니다. |
| 컴퓨터 검산 | 증명은 계산에 의존하지 않습니다. 네 점 위의 집합족 65,536개에 대해 d가 2와 3일 때 확률 부등식을 확인했습니다. 작은 격자의 수정 625가지와 그림을 검산했습니다. 두 큰 격자에서는 고정한 난수로 답을 고친 뒤 모든 배정이 가능한 점들을 찾았습니다. |
| 다른 AI의 검토 | 있음. 두 AI가 읽었습니다. GPT-6.2 Sol은 영어 증명만 보고 확률 상한을 다시 유도하고 표본 중복, 점 추가와 삭제, 같은 대표, 수정 한도의 끝값, 무한한 정의역으로 넘어가는 단계를 확인했습니다. 빠진 단계를 찾지 못했습니다. 그다음 Claude Opus 5.6이 영어 증명을 한 줄씩 확인하고, 공개 질문 1.4와 정의 2.6부터 2.8을 원 논문과 대조하고, 한국어 원고를 영어 원고와 견주었습니다. 틀린 곳을 찾지 못했습니다. |
| Lean 증명 | 없습니다. |
| 사람 전문가의 검토 | 아직 없습니다. |
| 선행 연구와의 관계 | 2026년 논문이 두 차원이 다를 수 있는지 물었습니다. 2026년 12월 29일 용어와 저자, 논문 번호, 점과 직선의 관계로 검색해 같은 해답을 찾지 못했습니다. 이 검색으로 우선권을 판단할 수 없습니다. |

**적용 범위와 한계** 유한한 평면을 가산 개 합친 정의역과 2 이상의 정수 d를 다룹니다. 평면 하나에서 차원을 d 미만으로 낮추는 데 필요한 규칙당 최소 수정 한도를 그래프 크기로 나누면 d를 고정한 채 소수를 키울 때 1로 수렴합니다. 학습에 필요한 최적 예제 수는 구하지 않았습니다.

## Files / 자료

| | |
|---|---|
| Paper / 논문 | [English](paper/Unbounded-Gap-Between-SET-VC-and-PERT-VC-EN-HJ-Yeo.pdf), [Korean](paper/Unbounded-Gap-Between-SET-VC-and-PERT-VC-KO-HJ-Yeo.pdf) |
| Source / 원본 | [English text](paper/Unbounded-Gap-Between-SET-VC-and-PERT-VC-EN-HJ-Yeo.typ), [Korean text](paper/Unbounded-Gap-Between-SET-VC-and-PERT-VC-KO-HJ-Yeo.typ) |
| Code / 코드 | [code](code/README.md) |
| Study page / 해설 | [English](https://hyeongjunyeo.vercel.app/en/math/set-vc-pert-vc), [Korean](https://hyeongjunyeo.vercel.app/math/set-vc-pert-vc) |
| Videos / 영상 | None yet. |

## Check it / 검산

```sh
# in code
python -B check.py
```

The proof is in the paper and does not use the program.

증명은 논문에 있고 프로그램을 쓰지 않습니다.

[Prior work and files / 선행 연구와 파일](SOURCES.md)

CC BY 4.0 covers papers, text and figures. MIT covers code. See [NOTICE](../../NOTICE.md) for exceptions. [Report an error](https://github.com/yeohj0710/ai-found-math/issues).
