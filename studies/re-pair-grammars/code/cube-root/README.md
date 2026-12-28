# Check for paper 4

```sh
python -B check.py
```

The program tests Section 7 of the paper. It was written before the Lean proof of this section. It runs Re-Pair with overlapping counts and random ties on 1,500 random words of length 6 to 34. In every run it checks the monotone counts, the bound on the missed cuts and Lemma 5 for all pairs of equal windows. It needs only the Python 3.10+ standard library and takes less than a minute. Keep assertions enabled. A pass is a test on small words and not a proof.

`check.py` 뒤에 단어 수와 난수 씨앗을 적으면 더 많이 시험할 수 있습니다. 작은 단어를 시험하는 프로그램이고 증명을 대신하지 않습니다.
