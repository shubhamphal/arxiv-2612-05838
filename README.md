# Lowest-Leaf Anchoring and Leaf-Constrained Intrinsic Distances for Merge Trees

Complete, self-contained Lean 4 negative resolution and sharp quantitative theory for the lowest-leaf anchoring problem posed by Santiago Pineda Montoya, Edisson Gallego Gonzalez, Jaiberth Porras Barrera, and Johan Heriberto Rua Munoz in Section 8.1 (following Corollary 8.3) and Section 16 of *Sharp Leaf Bounds and Intrinsic Distances for Merge Trees* ([arXiv:2612.05838](https://arxiv.org/abs/2612.05838), December 3, 2026), paired with a self-contained AMS article in [`paper/arxiv_2612_05838.pdf`](paper/arxiv_2612_05838.pdf) ([`paper/arxiv_2612_05838.tex`](paper/arxiv_2612_05838.tex)).

- **Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
- **Toolchain:** `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (sole import `Mathlib.Topology.Instances.Real.Lemmas`)
- **Classification:** arXiv `math.CO`, `math.AT`, `math.MG`; MSC 2020 `55N31` (Primary), `51F99`, `05C05`, `68U05` (Secondary)
- **License:** Apache-2.0 (`sorry_count: 0`, `axiom_count: 0`, kernel axioms `propext`, `Classical.choice`, `Quot.sound` only, `comparator` verified with `enable_nanoda: true`)

## Main Results

For finite merge trees $T = \mathcal{T}(M)$ and $S = \mathcal{T}(N)$ with $n, m \ge 1$ leaves and capacity $k \ge \max(n, m)$, let $d_k(T, S) = \min_{\sigma, \tau} \Lambda_k(\sigma, \tau)$ denote the intrinsic leaf-constrained interleaving distance on $\mathcal{MT}_k$, and let $d_k^{\mathrm{anch}}(M, N, i_0) = \min_{\tau(\sigma(i_0)) = i_0} \Lambda_k(\sigma, \tau)$, $d_k^{\mathrm{img}}(M, N, i_0) = \min_{i_0 \in \tau([m])} \Lambda_k(\sigma, \tau)$, and $d_k^{\mathrm{both}}(M, N, i_0, j_0)$ denote its one-sided anchored, image-anchored, and two-sided anchored counterparts at globally lowest leaves $i_0, j_0$.

1. **Self-contained intrinsic foundation and direct unpruned factor `2` (Theorem 1, after `arXiv:2612.05838`):** Full ray-quotient construction of finite merge trees, leaf counts via strict antichains, continuous interleavings and $d_I = \min E(\sigma, \tau)$ with lowest-leaf anchoring, closed-form witness formula for $\Lambda_k(\sigma, \tau)$, rectifiable-path normal form $d_k(T, S) = \min \Lambda_k(\sigma, \tau)$ with constant-speed $d_k$-geodesics, candidate set $D(M, N)$ of cardinality at most $2 n^2 m^2$ with half-integrality, and the direct unpruned bound $\Lambda_k(\sigma, \tau) \le 2 E(\sigma, \tau)$.
2. **Refutation and complete one-sided classification (Theorem 2):** Lowest-leaf anchoring fails already at $(n, m, k) = (3, 2, 3)$, both on the single-digit pair $M_* = [[2, 6, 6], [6, 2, 5], [6, 5, 2]]$, $N_* = [[0, 3], [3, 0]]$ ($d_I = d_3 = 2 < 3 = d_3^{\mathrm{img}} = d_3^{\mathrm{anch}}$) and on a generic strict-lowest-leaf family $(M_q, N_q)$ ($q \ge 3$) with $d_I = 2q < d_3 = 2q + 1 < d_3^{\mathrm{img}} = d_3^{\mathrm{anch}} = 3q - 3 / 2$. Across all $n, m \ge 1$ and $k \ge \max(n, m)$, one-sided anchoring (and image anchoring, even for strictly unique lowest leaves) preserves $d_k$ if and only if $k \ge n + m - 1$ or $n \le 2$.
3. **Sharp universal `3 / 2` anchoring distortion versus surgery factor `2` (Theorem 3):** An adaptive half-radius surgery $(\sigma_\sharp, \tau_\sharp)$ gives $\Lambda_k(\sigma_\sharp, \tau_\sharp) \le (3 / 2) \Lambda_k(\sigma, \tau)$ and hence $d_k(T, S) \le d_k^{\mathrm{img}} \le d_k^{\mathrm{anch}} \le (3 / 2) d_k(T, S)$ universally. The supremum $\sup (d_k^{\mathrm{anch}} / d_k)$ equals $3 / 2$ in every non-exact regime $n \ge 3$, $m \ge 2$, $\max(n, m) \le k \le n + m - 2$ (attained whenever $k \ge m + 1$), whereas full-radius surgery has sharp constant $2$ (attained already at $(2, 2, 2)$).
4. **Simultaneous two-sided anchoring and either-side failure (Theorem 4):** A three-step surgery realizes $d_I(T, S)$ on the $m^{n - 1} n^{m - 1} + (m - 1)(n - 1) m^{n - 2} n^{m - 2}$ simultaneously anchored pairs (while direct mutual pairing fails for $d_I$ at $(3, 3)$); two-sided preservation at capacity $k$ holds if and only if $k \ge n + m - 1$ or $\max(n, m) \le 2$; and a reduced $(6, 6, 7)$ pair with strictly unique lowest leaves satisfies $d_I = 8 < d_7 = 9 < 10 = d_7^{\mathrm{img}}(M, N, 0) = d_7^{\mathrm{img}}(N, M, 0) = d_7^{\mathrm{both}}(M, N, 0, 0)$.
5. **Exact anchoring regimes at every capacity (Theorem 5):** Lowest-leaf anchoring preserves $d_k(T, S)$ for all $k \ge \max(n, m)$ whenever $\min_{i \ne i_0} M_{i_0, i} > M_{i_0, i_0} + 2 d_k(T, S)$, and whenever $M$ is a canonical comb with trunk lowest leaf $i_0$ and $N$ is any cophenetic matrix (with trunk sharpness witnessed by $M_*$ at leaves $1, 2$ versus $0$).

## Exported Theorems in `Arxiv261205838.lean`

| Paper ref | Lean theorem | Line |
| :--- | :--- | :--- |
| Theorem 1(1) | `Arxiv261205838.leafCount_eq_maxAntichain` | `L795` |
| Theorem 1(1) | `Arxiv261205838.interleavingDist_eq_min_endpointCost` | `L1230` |
| Theorem 1(2) | `Arxiv261205838.capacityThreshold_eq_witnessThreshold` | `L1937` |
| Theorem 1(3) | `Arxiv261205838.normal_form_and_intrinsicDist_formula` | `L3418` |
| Theorem 1(3) | `Arxiv261205838.intrinsicDist_mem_candidateSet` | `L3888` |
| Theorem 1(4) | `Arxiv261205838.capacityThreshold_le_two_mul_endpointCost` | `L3953` |
| Theorem 5(2) | `Arxiv261205838.anchoredDist_eq_of_canonicalComb` | `L4602` |
| Theorem 2(3) | `Arxiv261205838.anchoredDist_eq_of_two_leaves` | `L4624` |
| Theorem 5(1) | `Arxiv261205838.anchoredDist_eq_of_isolated_lowestLeaf` | `L4642` |
| Theorem 3(1) | `Arxiv261205838.adaptive_surgery_three_halves_bound` | `L4671` |
| Theorem 3(1) | `Arxiv261205838.anchoredDist_le_three_halves_intrinsicDist` | `L5323` |
| Theorems 2(1), 5(2) | `Arxiv261205838.minimal_counterexample_three_two_three` | `L5456` |
| Theorem 2(2) | `Arxiv261205838.strict_lowest_leaf_family_three_two_three` | `L5608` |
| Proposition 5.1 | `Arxiv261205838.universal_counterexample_all_regimes` | `L6985` |
| Theorem 2(3) | `Arxiv261205838.anchoring_preserves_capacity_iff` | `L7129` |
| Theorem 2 | `Arxiv261205838.lowest_leaf_anchoring_not_preserved` | `L7172` |
| Theorem 3(2) | `Arxiv261205838.sharp_anchoring_distortion_supremum` | `L7262` |
| Theorem 3(3) | `Arxiv261205838.remark_surgery_sharp_factor_two` | `L7325` |
| Theorem 4(1) | `Arxiv261205838.twoSided_anchoring_interleavingDist` | `L7601` |
| Theorem 4(2) | `Arxiv261205838.twoSided_anchoring_preserves_capacity_iff` | `L7870` |
| Theorem 4(3) | `Arxiv261205838.eitherSide_anchoring_strict_counterexample` | `L8760` |

## Building and Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

Metadata adheres to `formalization.yaml` schema `v0.4`; all code and paper files are released under the Apache License 2.0 (see [`LICENSE`](LICENSE)).
