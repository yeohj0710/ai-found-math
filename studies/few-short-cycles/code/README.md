# Tests with small parameters

```sh
python -B check.py
```

Python 3.10 or later, no other packages, about 10 seconds. The last line is `OK`.

- `simulate.py` follows the frame rules of the paper with small forced parameters. It compares every distance with Dijkstra's algorithm and counts the events that Appendix B bounds.
- `forest.py` and `forest_cut.py` run the forest rules of Appendix B with deaths in arbitrary order. They were written by the second reader from the statement alone.
- `bucket_queue.py` runs the queue of Appendix C with small capacities.
- `search.py SECONDS 0,1,2` changes inputs step by step to push a count towards its bound. Its output depends on the speed of the machine.

The tests do not measure running time and do not replace the proof.

# 작은 매개변수 시험

`check.py`를 돌리면 위의 프로그램 네 개를 정해진 입력으로 시험합니다. 거리를 데이크스트라 알고리즘과 견주고, 부록 B의 사건 수가 상한 안에 있는지, 부록 C의 큐가 옳은 기록을 꺼내는지 봅니다. 10초쯤 걸리고 마지막 줄에 `OK`가 나오면 통과입니다. 실행 시간을 재는 시험이 아니며 증명을 대신하지 않습니다.
