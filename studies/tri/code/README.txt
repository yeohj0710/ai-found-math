정삼각형의 변 길이 곱 최대화

study.html을 열고 '26개 배치 전부 검증하기'를 누르면 오프라인으로 확인할 수 있습니다.
파이썬으로 따로 확인하려면 압축을 풀고 이 폴더에서 아래 명령을 한 줄씩 실행하세요.
검증에는 Python 3.10 이상이 필요합니다. 추가 패키지는 필요 없습니다.

python -B verify.py
python -B dual.py
python -B families.py
python -B test_negative.py

첫 명령은 정삼각형 455개와 4,485쌍을 검사합니다. 두 번째는 방향과 분리 조건을 고정한
경우의 상한을 증명합니다. 세 번째는 각 수식의 매개변수를 바꾼 경우를 확인합니다.
마지막 명령은 잘못된 입력 다섯 가지를 거부하는지 시험합니다.
전체 최댓값과 최초 발견 여부는 확인하지 못했습니다. 비교 대상은 아래 표의 표시값입니다.

Side products of equilateral triangles inside a unit square
Reference: Erich Friedman, Math Magic, December 2019, Triangles in Squares
https://erich-friedman.github.io/mathmagic/1219.html
Numbers printed for 5, 6 and 12 are 0.0542, 0.0211 and 0.0000128.
The note compares against those figures only. No claim of priority or global optimality.

paper.pdf gives the exact formulas, the weighted AM-GM proof and the lower bounds.
triangles.json contains integers [a,b] denoting (a+b sqrt(3))/D per coordinate.
Each positive number P is certified in [lower,upper). Vertex order is counterclockwise.
The small white strokes on the diagrams are for clarity. Rendering does not enter the proof.

weights.json lists integer multipliers. Keep all digits when parsing them.
Indices in this file start at 0. Add 1 for the diagram labels.
wall i k uses the right, top, left or bottom wall for k equal to 0, 1, 2 or 3.
sep i j h k projects i before j on the normal to side k of h.
Use the outward normal for h=i and its negative for h=j.
Side k runs from vertex k to vertex (k+1) mod 3 in triangles.json.
The bound applies to every configuration in the unit square with the same labelled
orientations and all the listed separations. The lines may translate. For n=6 one pair
has two required separating directions. Changing orientation or switching which side
of a line a triangle occupies may escape the bound.

Reconstruction is optional. Run python -B constructions.py in a disposable copy.
This rewrites triangles.json using explicit formulas for 5,6,7,8,12. For the other
21 counts, it uses supplied bN.tsv rows (center x, center y, circumradius, angle).
The radial vectors are reduced by a factor 1-1e-8 then rounded on a rational grid.
The other two vectors are exact 120 degree rotations. The output is verified before writing.
The exact checks do not depend on floating point, search convergence or saved TSV rows.
Optional fit_weights.py needs NumPy and SciPy. It overwrites weights.json in a working copy
using nonnegative least squares and a projection onto the translation null space.
Always run dual.py after fitting. Numerical choices may vary between environments.

Optional discovery only, C++17
c++ -std=c++17 -O3 search.cpp -o search
./search 12 20261232 18000 trial.tsv
Arguments are count, random seed, rounds and fresh output path. The program overwrites that path.
The search optimizes a penalized log product and perturbs promising configurations.
The reference runs used seed 20261220+n and 4200 rounds for n=5 to 20 except 18000 for 12.
For n=21 to 30 the runs used 2200 rounds. Floating point trajectories are platform dependent.
Never infer disjointness from those approximations. Use the integer certificates instead.
