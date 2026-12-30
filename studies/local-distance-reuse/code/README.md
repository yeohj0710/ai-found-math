# Finite checks for the two lower bounds

Run each command in this directory, in a fresh process. The checks use only the Python standard library. Python 3.13.14 was used for the reported results. Keep assertions enabled. No compilation, external files or network access are needed. The scripts use fixed pseudorandom seeds. They neither read nor modify a graph supplied by the user.

| Command | What it checks |
| --- | --- |
| python -B probe_check.py | Positive lengths, prescribed tree, directed triangles, individual geodesics on the smaller graphs, isolation and allowed first heads in the path region |
| python -B packing_check.py | Early drops, empty pieces, narrow and wide lists, disjoint selections, displaced indices and possible bin counts |
| python -B hierarchy_check.py | The upper construction on the main spine against an independent activity test, using the graph generator and entry-walk dynamic program from probe_check.py |
| python -B tag_check.py | The unique optimum by dynamic programming on small grids, identification by any two tags and a collision without the divisibility restriction |
| python -B region_check.py | A separate construction with binary branching and rejoining, pruning, reverse arcs, triangles, competing entries and the optimal tags recovered by Dijkstra |

See expected.txt for the output of these commands in order. The scripts are illustrative. They perform no asymptotic extrapolation. No individual script took a minute on the test machine. The first check can take longer on a slower machine.

## Scale and limits

The path examples use powers of two from 32 through 256 for the main spine, short padding and small powers of two for the number of scales. They include nominal integer-scaled and slightly perturbed instances. The first test considers floors at spine keys, tolerates only admissible prefixes in one dynamic program and uses unrestricted entry walks in another. All activated port indices need not occur at these sizes. Its shortest-arc test is limited to main spines of size at most 128.

The packing checker includes very uneven splits on small inputs. The upper construction checker does not time any shortest-path implementation. The grid tests check the local mechanisms separately from the large-parameter inequalities. Terminal trees in the explicit grid tests have four leaves. Small parameters are chosen for checking the mechanisms and need not satisfy the asymptotic size choices. No computer check is a premise of either proof.
