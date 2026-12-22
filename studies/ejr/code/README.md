# 위원 교체와 확장 정당대표성

한영 원고는 같은 정리, 증명, 예제와 검산 범위를 담았다. 계수 (3+√5)/2는 대표성을 보장할 집단의 인원 기준에만 적용한다. 공통으로 지지해야 하는 후보 수는 그대로 둔다. 계수 2의 가능성과 구간형 선호에서의 정확한 연결 가능성은 이 결과의 범위 밖이다.

Python 3.10 이상에서 다음 명령으로 보조 검산을 실행한다. 외부 라이브러리는 필요 없다.

    python -B -O check.py

예상 결과는 3,273건, 출발점별 경로 10,762개, 연결 경로 7,489개, 후보 추가 총 18회, 한 차례에 최대 2회다. 후보 4명과 유권자 3명인 사례는 유권자 부분집합과 후보 부분집합을 각각 열거해 판정을 비교한다. 큰 예제에서는 공통 지지 후보 집합을 열거한다. 위반 집단을 찾는 시간이 다항 시간이라는 주장은 하지 않는다.

논문을 다시 조판하려면 XeLaTeX 또는 Tectonic을 사용한다. 한국어판에는 NotoSerifKR-Regular.otf와 NotoSerifKR-Bold.otf를 TeX 원본 옆에 둔다. 라틴 문자는 Latin Modern Roman을 쓴다.

# Reconfiguring EJR committees

Both papers contain the same theorem, proof, example and checks. The factor (3+sqrt(5))/2 applies only to the required group size. The number of candidates approved in common is unchanged. The factor-2 question and exact connectivity on interval domains are outside this result.

Run python -B -O check.py with Python 3.10 or later. No dependencies are needed. Expect 3,273 instances, 10,762 endpoint paths, 7,489 joined paths, 18 additions and at most 2 additions per round. The small cases cross-check voter subsets against candidate subsets. The larger examples use common candidate subsets. The swap bound does not imply polynomial-time witness detection.

Typeset the sources using XeLaTeX or Tectonic. The text face is Latin Modern Roman. For the Korean edition place NotoSerifKR-Regular.otf and NotoSerifKR-Bold.otf beside the TeX source.

Dong, Frank, Peters and Suksompong, Reconfiguring Proportional Committees, Theorem 3.9 and Section 6.
https://arxiv.org/pdf/2504.15157

