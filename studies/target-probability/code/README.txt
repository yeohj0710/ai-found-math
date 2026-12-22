Choosing Success Probabilities for Targets and Promises
HyeongJun Yeo, 21 December 2026
Working paper. No empirical data. All numerical illustrations are synthetic.

Run with Python 3.10 or later, standard library only, assertions enabled.
    python verify.py
    python fig.py

The first command prints the example, checks first-order solutions against
231 calendar grids, and constructs two laws attaining the moment bounds.
The second recreates the two supplied vector charts from the same model.

For the manuscripts, use Typst 0.15.2 with Noto Serif KR,
New Computer Modern and New Computer Modern Math installed.
    typst compile --input lang=ko paper.typ Targets-KO-HJ-Yeo.pdf
    typst compile --input lang=en paper.typ Targets-EN-HJ-Yeo.pdf
The Korean and English editions share one source and differ in typesetting.
The last section discloses the use of OpenAI Codex.

한국어판과 영어판은 paper.typ 원고를 함께 사용합니다.
python verify.py로 본문 수치와 두 극단 사례를 검산합니다.
python fig.py는 두 그림을 다시 그립니다. 실측 자료는 쓰지 않았습니다.
