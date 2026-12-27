# Check of small examples

```sh
python -B check.py
```

Python 3.10 or later, no other packages, about 20 seconds. The program builds the digraphs of Section 8 for (r,k) = (2,1), (3,1), (5,1), (2,2), (3,2), (2,3), confirms the number of vertices and the length of a shortest cycle, tries every colouring with k colours and finds a one-coloured directed cycle in each. It also prints how many colours are enough. The last line is `OK`.

This is an illustration. The theorems are proved in Lean, see [lean](../lean/README.md).

# 작은 예의 검산

8절에 나오는 그래프 여섯 개를 만들어 정점 수와 가장 짧은 순환의 길이를 확인하고, k가지 색으로 칠하는 방법을 전부 시험합니다. 어떻게 칠해도 한 가지 색으로만 된 순환이 생깁니다. 마지막 줄에 `OK`가 나오면 통과입니다. 정리의 증명은 [lean](../lean/README.md) 폴더에 있습니다.
