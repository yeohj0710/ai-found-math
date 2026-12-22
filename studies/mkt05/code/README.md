MKT05, two vehicles. Minimum makespan 285.
Run python verify_mkt05.py in this directory. No extra packages.
The verifier recomputes the bound and validates the schedule.
The companion PDF proves the bound for continuous start times.
The .sol format uses job and operation numbers starting at 1.
op job operation machine start finish
tr job operation vehicle origin destination departure arrival
Location 0 is the loading station. Empty trips are implicit.

Source data by Homayouni and Fontes as distributed in the supplement of
Albrecht et al., https://arxiv.org/abs/2611.17682
https://github.com/andrealbrechtl/agent-heuristics-jobshop-supplement/tree/main/3_fjspt
The instance is byte-identical to instances/MKT05.json.
The authors' solutions/MKT05.sol has makespan 286 and informed the search.
The enclosed MKT05.sol has makespan 285. Check it with their script using
python check_fjspt.py MKT05.json MKT05.sol
The authors' checker is not required by the enclosed independent verifier.


## Inputs not included

The benchmark inputs belong to the authors of arXiv:2611.17682. Run `python fetch_inputs.py` first. It downloads them from the authors' repository at a fixed commit and checks SHA-256.
