#import "layout.typ": *
#import "tables.typ": *
#let title = "One scoring rule for several rivals"
#show: body => style(false, title, body)
#head(false, [One scoring rule for several rivals])
#text(font: sans, fill: sea, size: 14pt, weight: 600)[How much of the Brier score must change for a joint tie?]
#v(7pt)
A competition ranks binary forecasts by mean squared error. Each rival may benefit from a different emphasis on decision thresholds. How much of the uniform weighting must we replace before at least two rivals can match the leader under *the same strictly proper rule*?

#note[*Main result.* Even if every nonempty proper subset of $k$ rivals has the same known threshold $r$, the joint threshold can be any rational number from $r$ up to but excluding one. A tie may also require the excluded endpoint, or be impossible even there. We realize these cases with rational binary forecasts and symmetric losses. A larger attainable threshold requires at least $k+1$ pairs. Even fixing every Brier score and restricting reports to band endpoints permits this range.]

== Evidence on matched questions
In the discovery round of a five-developer ForecastBench panel, the second smallest individual threshold on statistical questions was 52.02%. Two rivals needed 62.18% jointly. Neither later round reproduced the joint tie under the frozen rule. For market questions, no admissible symmetric rule let two rivals match the discovery leader.

#overview(false)
#small[Table 1. Each row is optimized separately under symmetry with five-percentage-point bands. S denotes statistical series and M prediction platforms. One and Joint show the best rival sets. Second is the second smallest individual threshold. Infinity means no admissible tie. Only the first date in each stratum was used to fix rules for subsequent tests.]

== Scope and attribution
The calculation compares identical questions within each round. It estimates neither the official leaderboard nor trading performance. All thresholds refer to these finite panels. No population ranking is inferred.

#small[HyeongJun Yeo set the research goal and ran the AI. GPT-6.3 Astra in Codex derived the proof and carried out the analysis. Yeo does not claim credit for the proof. Human expert review: None yet. No claim of priority is made.]
#pagebreak()
#section("01", [From binary decisions to an exact threshold], [], false)
== A strictly proper family
Act when the forecast $p$ exceeds $t$. A false action costs $2t$ and a missed event costs $2(1-t)$. The other cases cost zero. Under belief $x$, acting costs $2(t-x)$ more in expectation than declining, so reporting $x$ is optimal at every threshold. Integrating uniformly gives $B(p,y)=(p-y)^2$. For a band $[a,b]$, write $c = min(b,max(a,p))$. The average loss is
$ S_(a,b)(p,0) = (c^2-a^2)/(b-a), quad S_(a,b)(p,1) = ((1-c)^2-(1-b)^2)/(b-a). $
This is the elementary-score representation of Ehm et al. [1], with the factor two placed in the loss. Divide the unit interval into $m$ equal bands. Under symmetry, each column is the average of a band and its reflection. Simultaneously reversing the event and the reported probability leaves the integral unchanged. Otherwise each band is a column. Denote their number by $d$.
$ S = (1-lambda)B + sum_j w_j S_j, quad w_j >= 0, quad sum_j w_j = lambda < 1. $
The expected excess loss from reporting $p$ instead of $x$ is at least $(1-lambda)(p-x)^2$. Truth is uniquely optimal for each fixed rule. This does not make retrospective rule selection incentive compatible. For final column masses $z$, the least replacement share is $1-d min_j z_j$, since $z_j=(1-lambda)/d+w_j$.

== A certificate for each rival set
Let $L$ be the Brier leader. Average losses over the same questions. Write $u_i=B_i-B_L$ and $a_(i j)=S_(L j)-S_(i j)$. Each row of $a$ has mean $-u_i$. For a set $I$, minimize $lambda$ subject to the mass constraints and
$ sum_j w_j a_(i j) >= (1-lambda)u_i quad (i in I). $
Temporarily admit $lambda=1$. For any nonzero $q>=0$, put $b=sum_i q_i u_i$ and $H=max_j sum_i q_i a_(i j)$. Summing the constraints shows $(1-lambda)b <= lambda H$. When every $u_i>0$, the finite minimax theorem gives
$ v = max_(pi in Delta_d) min_(i in I) sum_j pi_j a_(i j)/u_i
 = min_(q>=0, q dot u=1) max_j sum_i q_i a_(i j). $
Here $Delta_d$ is the probability simplex. For $v>0$ the minimum is $1/(1+v)$. At $v=0$ only the endpoint works. At $v<0$ no rule works. Taking the least over all size-$k$ sets solves the at-least-$k$ problem. Every set costs at least its largest individual threshold. The $k$th smallest individual threshold is therefore a lower bound. At an admissible minimum some constraint binds. Increasing the share at the same proportions makes every target strictly better, giving the same infimum but no strict minimum.

For two rivals, normalize $q_1+q_2=1$. On each linear piece of $H$, the ratio $b/(b+H)$ is monotone or constant wherever defined. Checking endpoints and intersections suffices. For larger sets we solve the shifted matrix game by rational simplex. Each observed Brier leader was unique. With a Brier tie the original constraints still apply, but the normalization by $u_i$ need not.
#pagebreak()
#section("02", [What smaller rival sets cannot tell us], [], false)
== Theorem 1. A sharp range at fixed lower-order thresholds
Let $k>=2$ and let $d>=k+1$ mirrored band pairs be available. For rational $0<r<1$, every nonempty proper subset of the $k$ rivals can have threshold $r$ while the full set has any prescribed rational threshold $beta in [r,1]$ in the closed problem. Full infeasibility is also possible. All probabilities can be rational, with both binary outcomes represented.

*Proof.* Put $delta=r/(1-r)$ and $h=delta(1-beta)/beta$. Use $h=-delta/2$ for infeasibility. Construct a $k$ by $d$ advantage matrix. In the first $k$ columns put $k h-(k-1)$ on the diagonal and one elsewhere. Fill the remaining columns with
$ c = -(d delta + k h)/(d-k). $
Every row has mean $-delta$, all entries are at most one, and $c<h$. A proper subset can choose the column of an absent rival, giving each member one unit of advantage. Its minimum is $delta/(1+delta)=r$. Across all rivals the mean of each of the first $k$ columns is $h$, so no mixture gives everyone more than $h$. Equal mass on those columns attains $h$ for all. The closed threshold is $delta/(delta+h)$ for $h>=0$. Negative $h$ precludes even a boundary tie. For $0<=h<1$, attaining $h$ uses no later column and requires all $k$ leading columns equally, since a mass greater than $1/k$ hurts the corresponding rival.

*Realization.* For any rational matrix $A$ just constructed let $m=2d$. Make one question per entry $(i,j)$. At the center $z=(j-1/2)/m$ of the left band, set $s=epsilon A_(i j)/(2m z)$ with common rational $epsilon>0$ small enough that $abs(s)<1/(2m)$. For outcome zero let everyone report $z+s$ except rival $i$, who reports $z-s$. The only changed advantage is $m((z+s)^2-(z-s)^2)/2=epsilon A_(i j)$. Reverse both reports and outcome on alternating rows. Averaging scales the entire matrix by $epsilon/(k d)$, preserving every threshold. $square$

#toy(false)
#small[Figure 1. For $r=1/3$, $h=1/4$, the band columns are A = (−1/2, 1), B = (1, −1/2), C = (−2, −2). From their average (−1/2, −1/2), the segment to Q = (1/4, 1/4) reaches the origin at 2/3. Either rival alone needs only 1/3.]
#pagebreak()
#include "dimension-EN.typ"
#pagebreak()
#section("04", [Selection without looking at scores], [], false)
== A retrospective temporal split
We wrote a local selection plan before computing candidate scores, after a separate December 6 pilot. We excluded that date. We streamed the processed ForecastBench release of 25 December 2026 once [2]. The analysis used the official team’s eligible single-model LLM files from 2025 onward. The two later rounds had to fall 84 and 112 days after discovery. Each final round needed 56 days of follow-up. Models, run identifiers where present, settings and archived filenames had to agree across rounds.

For each developer we chose the run maximizing the smallest valid response count across the three rounds. We used the same rule to select up to five developers, resolving ties by identifier. For each stratum we required at least three developers, 30 common questions and 15 event groups per round. We preferred two qualifying strata, then more developers, then the earliest discovery date. Of 24 date triples, six passed the preliminary counts for both strata. The first triple lost at least 12 of its 32 early validation markets to overlapping families. The second qualified.
#roster(false)
#small[Table 2. Discovery Brier losses. All five recorded settings were “zero shot with freeze values.” Historical filenames identified settings where run keys were absent. Backend revisions cannot be excluded.]

== Matched and historically confirmed targets
We required identical source, atomic ID, due date, resolution reference date, direction and binary outcome, with a valid probability, confirmed resolution and no imputation. Only reference dates 1 to 56 days after the deadline qualified. We checked each outcome against a repository snapshot at or before day 70. Discovery targets ended by 27 January 2026 and were confirmed in the 13 February snapshot, before the validation question freezes on 19 February and 19 March. Individual submission timestamps were unavailable.

We grouped related markets across platforms, including elections, awards, sports seasons and overlapping conflict or price conditions. Validation excludes discovery market groups and persistent Wikipedia states. Other series have separate observation windows across rounds. We grouped horizons within rounds by station, issuer or series, region, person or condition. We also tested stricter exclusion of repeated series. Validation rounds may overlap each other.

#small[The official procedure [3] estimates question effects for uneven participation. Within a matched panel, subtracting a common question term cancels from pairwise differences. Coverage across all three rounds and early resolution still select the sample.]
#pagebreak()
#section("05", [A joint tie and its lower bound], [], false)
== Statistical questions
In discovery, A alone needed 7.86992% and O needed 52.02114% to match X. At the second value, O needs the outer pair of bands that disadvantages A. The interior pair favors A and disadvantages O. The following differences are averaged losses in each mirrored pair. Each added mass applies to each of its two constituent bands.

#costs(false)
#small[Table 3. Add these masses to 37.819829% of the Brier rule. Full-precision weights are in certificates.csv. Values displayed here are rounded.]
The exact minimum is $1188454992443 / 1911308660568$. Each outer band gets $16400975814967 / 67957641264640$, and each inner band gets $1467035050213 / 21090302461440$. These additions give A, O and X the same loss, 0.1209683007 to ten decimal places. With unchanged proportions, increasing the replacement share to 62.558369% puts A and O ahead by 0.00000521 and 0.00003830.

#certs(false)
#small[Table 4. All six statistical pairs. The order in each pair gives the order of the multipliers. With G, even the best band is strictly unfavorable to G.]
For AO the certificate gives $b=1188454992443 / 296250000$ and $H=1156565869 / 474000$. Hence $b/(b+H)$ equals the displayed minimum. The other five certificates exclude any cheaper pair. The extra cost is 10.15904 percentage points. A third rival requires 95.77726%, and no feasible fourth rival exists.

*One influential observation.* On the Somalia civilian-violence count comparison for 14 December 2025, the recorded outcome was one. X, A and O reported 2%, 95% and 35%. The interior pair alone reduced A’s and O’s losses relative to X by 1 and 0.675 on this row. Removing both Somalia horizons raises the joint threshold to 94.52% and changes the best pair to DO.

== Market questions
Only X can match A under an admissible symmetric rule. G and O require the excluded endpoint and D cannot match A even there. Without symmetry, shifting 65.25967% to 80–85% lets O tie and X win. Just three market questions distinguish O from A in that band. A market asking if Russia would capture Rodynske in 2025 recorded zero against forecasts of 83%, 78% and 82% by A, O and X. The band favors O by 0.978 and X by 0.330 on that row. Omitting the Ukraine group raises the threshold to 85.07%.

*Market lower bound.* Without symmetry D is impossible and G alone needs 85.11%. O’s Brier gap is $1788331 / 152000000$ and its best band advantage is $119 / 19000$. Thus the second smallest individual threshold is $1788331 / 2740331$. Assigning this share to band 17 also puts X ahead, attaining the pairwise lower bound. Increasing it to $163441 / 249121$ gives two strict wins.
#pagebreak()
#section("06", [Frozen rules in two later rounds], [], false)
We saved all discovery leaders, targets, proportions and thresholds before computing validation scores. Selection among equal thresholds used identifier order. For each pair, the solver preferred fewer bands and then earlier indices. A strict witness moves another 1% of the remaining uniform mass. These tests use the discovery leader even if another model leads the later round.

#hold(false)
#small[Table 5. Rival minus discovery-leader loss in March 2026, in the order indicated. Both numbers must be nonpositive. S uses symmetry. M allows asymmetric weights because discovery had no admissible symmetric two-rival rule.]
#note[The joint statistical tie did not repeat. Neither rival matched X in the first validation round. Only A did so in the second. The asymmetric market pair won twice, but both rivals were already ahead under Brier in both rounds.]

== Sensitivity to the width of a band
#gridwidth(false)
#small[Table 6. Discovery percentages. Each cell runs from the second individual threshold to the joint one. Finer nested grids preserve every coarser rule by splitting its mass. Only the minimum itself is monotone under refinement, not the gap.]
None of the six statistical designs reproduced a simultaneous tie or win in either full validation sample. Without previously seen statistical series, the two tests retained 301 and 308 rows. In the latter, both rivals won under both rules. Further excluding series also present in the first validation left 238 rows and only A ahead. In the single-rival market test X beat A twice under both Brier and the frozen symmetric rule. After excluding market groups from both earlier rounds, O and X still beat A under Brier and the asymmetric rule on 36 March 29 markets.

== Dependence on the questions
Deleting each discovery statistical group in turn left a positive joint premium in 229 of 235 fits. The frozen pair matched or beat X in 108 of those deletions. The refitted threshold ranged from 24.25% to 94.52%. Equal group weights gave 70.82%. Dropping any one of the five entire statistical sources removed the positive premium. In all 48 discovery market deletions the symmetric pair remained infeasible below one.

The asymmetric market result held in 30 of 31 and 38 of 40 validation deletions. Including flagged imputations shifted the statistical discovery threshold to 62.04%. In the first validation market, adding just one flagged row made the refitted symmetric pair impossible, compared with 99.10% before. These are deletion diagnostics, not independent replications.
#pagebreak()
#section("07", [Reproducibility and limits], [], false)
== Selection and audit trail
The recorded archive contained 95,185,048 bytes. The normalized projection kept only the data needed for evaluation. The historically confirmed pool contained 12 flagged entries, all imputed at 0.5. We retained 309 unflagged reports of 0.5 in the primary panel. No repeated within-run keys or conflicting outcomes survived the projection checks. Duplicates discarded upstream cannot be inspected in these files.

#tab((1fr,auto,auto,auto,auto),
 [Deadline], [Common], [Confirmed], [Final], [Positive],
 [2025-12-07], [481 / 81], [474 / 76], [474 / 76], [156 / 10],
 [2026-03-01], [478 / 78], [477 / 71], [455 / 47], [170 / 16],
 [2026-03-29], [490 / 95], [487 / 93], [465 / 68], [210 / 27])
#small[Table 7. Statistical / market rows after matching, historical confirmation and event exclusion. Positive counts refer to the final panel.]

*Post-lock corrections.* A second name audit merged Gukesh D with Gukesh Dommaraju, two spellings of Dhekelia, and two forms of toxocariasis. Two statistical rows left each validation set. Discovery groups fell from 236 to 235 without changing any discovery forecasts, outcomes or frozen rules. The refitted March 1 joint threshold moved from 91.38% to 71.83%. The frozen failure persisted. Tables use the corrected groups.

== Computational evidence
Each of 36 designs has four singletons, six pairs, four triples and one quadruple. An independent arithmetic implementation integrated in error coordinates and checked 540 primal and dual certificates. There were 249 finite cases, 27 endpoint-only cases and 264 impossible cases. The 186 primary fixed evaluations include 62 discovery and 124 later evaluations. With sensitivity variants we checked 324 fixed rows and 1,660 fixed comparisons after deletions or reweighting. We enumerated the basic solutions in rational arithmetic for 2,809 small matrix pairs. We checked 280 constructed subsets, 200 dimension cases and four 100-question examples. The theorem needs no numerical assumptions or computer proof. Empirical results depend on the data and calculations.

== Limits of transfer
The samples emphasize early resolution and sustained participation. The local plan was not externally registered. Coverage information from future rounds entered panel selection. The validation is retrospective, and publication timestamps cannot certify each individual forecast time. Broad event families may omit unrelated items or miss a dependency. Sensitivity to entire sources, the small market samples and the failed frozen joint test argue against treating the discovery percentages as transportable rankings.
#pagebreak()
#section("08", [Relation to earlier work], [], false)
Ehm et al. [1] represent binary scores by elementary losses. Their pointwise comparisons describe when rankings hold across all such weights. Jordan [4, §4.3.2] already asks for a minimal change in scoring. His Definition 4.3 minimizes relative entropy over densities producing a tie of some pair. The two-forecast solution is an exponential tilt. Our objective is the share of uniform mass replaced, with simultaneous inequalities against a specified leader.

Merkle and Steyvers [5, equations 5, 14 and 15] vary beta-family weights, correlate rankings and count losses to a baseline under one score. Multiple comparisons under one rule therefore have precedent. Sun [6] fits mixtures of human and machine forecasts across question folds in a single round. Here we leave all reports fixed and vary the evaluation measure. Related weighted-ranking optimization is also studied by Chen et al. [7].

The distinction in Theorem 1 is constructive. It holds inside symmetric, strictly proper binary forecast evaluation, even after *all* smaller nonempty subsets have fixed thresholds. Linear programming, Helly’s theorem and the elementary-score representation are established tools. The literature search cannot establish priority.

== References and data
#include "references.typ"
#small[Archive and per-file identifiers, historical commits and data attribution are in the accompanying code and SOURCES.md. The source data are credited to the Forecasting Research Institute under CC BY-SA 4.0. No external endorsement is implied.]
