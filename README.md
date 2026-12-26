# A constant revenue guarantee for dominant strategies with subadditive bidders

Bo Cowgill is the author and personally reviewed the formalization package.

For subadditive bidders whose item signals are mutually independent and have finite support, the best dominant-strategy revenue satisfies the following bound.

$$
\mathrm{OPT}_{\mathrm{DSIC}}\ge \frac{1}{50}\,\mathrm{OPT}_{\mathrm{BIC}}.
$$

Each item has one unit. A bidder’s bundle value is monotone, subadditive, zero at the empty bundle, and depends only on the signals for items in that bundle. Bidders and item priors may be heterogeneous. Both benchmarks allow lotteries and signed expected payments. The dominant-strategy benchmark requires participation at each profile of rivals’ reports. The Bayesian benchmark requires interim participation. The factor is uniform in the number of bidders and items and the size of each support.

## Formal statements

- **`DSICRevenueGap.deterministic_guarantee`** gives a deterministic, feasible dominant-strategy mechanism with ex-post participation and revenue at least $1/50$ of the Bayesian optimum. A deterministic allocation is represented as a point mass.
- **`DSICRevenueGap.one_fiftieth`** states the resulting inequality between the two revenue suprema for positive bidder and item counts. The qualitative existence of a positive universal constant follows as a corollary.

The Challenge imports Mathlib alone. It contains the finite-market definitions used in Formal Conjectures PR #10689 and the shared lottery-utility definition. The Solution reproduces those definitions independently from the Challenge and proves both statements. [Original question](https://github.com/google-deepmind/formal-conjectures/pull/10689).

## Proof outline

The seller compares VCG, VCG with median participation fees, and two posted-price auctions. The choice among the four uses knowledge of the prior. The construction permits exact welfare maximization and exhaustive search over finite offer masks.

1. Choose, for each bidder at fixed rival reports, two low-VCG-surplus witness types. A finite product-space inequality bounds the expected number of signals that match neither witness by one. The probabilities that VCG allocates such coordinates determine which signals count as high. The sum of the high probabilities in any bidder row or item column is at most $1/4$.
2. Sparse posted offers bound the threshold and tail revenues. In each of two bidder orders, reserve an item for its earliest active offer. Each bidder chooses at most one available offer. Averaging over the forward and reverse orders and offer masks gives a $5/8$ bound on the offer revenue. A fixed order and mask achieve at least the average.
3. Couple the market to one where every signal is low. Preserve the original VCG allocations on high signals. On items with no high signal, add the low-market optimum’s allocations to bidders with no high signals. Independence and a fair half-sample argument bound the all-low optimum by $8/3$ of the expected low part of VCG welfare.
4. Use the Bayesian menu projected onto the largest high singleton, with scaled payments at one fifth. Scalar incentive inequalities bound the positive charges even with signed transfers. A union bound controls the remaining high items. Combining the bounds gives a ratio of $299/6<50$ against the best of the four deterministic auctions.

Talagrand’s product-space projection argument is background for the two-witness estimate. Cai and Zhao and Dütting, Kesselheim and Lucier study simple dominant-strategy approximations. Cai, Chen and Wu prove a constant approximation based on Bayes–Nash equilibria of simultaneous auctions. The result here concerns unrestricted dominant-strategy revenue within the stated finite model. [Talagrand](https://arxiv.org/abs/math/9406212) · [Cai and Zhao](https://arxiv.org/abs/1611.06910) · [Dütting, Kesselheim and Lucier](https://arxiv.org/pdf/2004.09784#page=4) · [Cai, Chen and Wu](https://arxiv.org/html/2310.07977).

## Reproduce the checks

Build with Elan and Git.

~~~sh
lake exe cache get
lake --wfail build Challenge Solution
~~~

On Linux with Bubblewrap and Python 3, run the bundled Comparator and both independent checkers.

~~~sh
sh scripts/verify-comparator.sh
~~~

Codex was used to formalize the proof in Lean. The repository uses the [Apache-2.0 license](LICENSE).
