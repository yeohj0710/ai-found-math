# Prior work

- [Duan, Mao, Mao, Shu and Yin](https://arxiv.org/abs/2504.17033): O(m log^(2/3) n) time for directed graphs with nonnegative real lengths. The recursion with partial returns follows their pattern.
- [Duan, Mao, Shu and Yin](https://arxiv.org/abs/2602.07868): O(m √(log n) + √(m n log n log log n)).
- [Hu and Song](https://arxiv.org/abs/2611.36521) and [Grishin and Zabokritskiy](https://arxiv.org/abs/2611.26453): O(n + m √(log n) (log log n)^(1/4)). The second paper also lists a public draft, which it calls unverified, with O(n + m + m log(m/n) + m^(1/3) (n log n)^(2/3)).
- [Alstrup, Holm, de Lichtenberg and Thorup](https://arxiv.org/abs/cs/0310065), Theorem 16: the dynamic trees used here.
- M. Thorup, Journal of Computer and System Sciences 69 (2004), 330 to 353: integer lengths.
- [ordered-shortest-paths](../ordered-shortest-paths/README.md) in this repository: a lower bound for recursions that return vertices in order of distance. Its examples have many triangles, so they do not satisfy the condition used here.
- KaTeX (MIT) and Chromium were used to print the PDFs. They are not included.

# 선행 연구

Duan 등은 모든 방향 그래프에서 O(m log^(2/3) n) 시간, 그다음에는 약 O(m √(log n)) 시간의 방법을 냈고, 뒤의 논문들이 작은 항을 줄였습니다. 짧은 순환이 드문 방향 그래프에 대한 앞선 상한은 찾지 못했습니다. 찾아본 범위가 좁아서 새 결과라고 말할 수는 없습니다. 한 논문은 다른 꼴의 상한을 주장하는, 검증되지 않은 공개 초안도 소개합니다. 그 초안이 맞다면 우리 상한이 더 작은 것은 희소한 그래프에서뿐입니다. 이 저장소의 [ordered-shortest-paths](../ordered-shortest-paths/README.md)는 거리순으로 나누는 재귀의 하한을 다룹니다. 그 예에는 삼각형이 많아서 여기서 쓰는 조건을 만족하지 않습니다. 논문 제목은 위의 영문 목록에 있습니다.
