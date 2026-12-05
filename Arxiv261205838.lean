module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Lowest-Leaf Anchoring and Leaf-Constrained Intrinsic Distances for Merge Trees

We resolve the open problem of Santiago Pineda Montoya, Edisson Gallego González, Jaiberth Porras
Barrera, and Johan Heriberto Rúa Muñoz (Section 8.1 following Corollary 8.3 and Section 16 of
*Sharp Leaf Bounds and Intrinsic Distances for Merge Trees*, arXiv:2612.05838) asking whether
restricting the exact leaf-map minimization `d_k(T, S) = min_{σ, τ} Λ_k(σ, τ)` to pairs anchored
at a globally lowest leaf (`τ(σ(i₀)) = i₀`) preserves the intrinsic leaf-constrained interleaving
distance `d_k(T, S)` at capacities smaller than `n + m - 1`.

1. **Intrinsic metric and normal-form foundation**: Following the ray-quotient cophenetic framework
   of Pineda Montoya, Gallego González, Porras Barrera, and Rúa Muñoz, we give a self-contained
   formalization of finite merge trees `T(H)`, leaf counts via strict antichains, continuous
   ancestor-preserving `ε`-interleavings and `d_I(T, S) = min_{σ, τ} E(σ, τ)`, the exact witness
   formula for `Λ_k(σ, τ)`, the rectifiable-path normal form `d_k(T, S) = min_{σ, τ} Λ_k(σ, τ)`
   with `d_k`-geodesic realization, the candidate set `D(M, N)` of size at most `2 n^2 m^2` with
   half-integrality, and a direct unpruned max-path bound `Λ_k(σ, τ) ≤ 2 E(σ, τ)`.
2. **Refutation and complete one-sided anchoring classification**: Lowest-leaf anchoring fails
   already at `(n, m, k) = (3, 2, 3)` on a single-digit pair `(M_*, N_*)` with `d_I = d_3 = 2` and
   `d_3^anch = d_3^img = 3`, as well as on a strict-lowest-leaf all-distinct-heights family
   `(M_q, N_q)` with `d_I < d_3 < d_3^anch` and `d_3^anch / d_3 → 3 / 2`. Conversely, anchoring
   always succeeds when `n ≤ 2` via a dichotomy between subtree redirection and lowest-leaf
   surgery, giving the exact characterization `n + m - 1 ≤ k ∨ n ≤ 2` for all `n, m ≥ 1` and
   `k ≥ max(n, m)`.
3. **Sharp universal `3 / 2` anchoring distortion versus surgery factor `2`**: An adaptive
   half-radius surgery `(σ_♯, τ_♯)` proves `Λ_k(σ_♯, τ_♯) ≤ (3 / 2) Λ_k(σ, τ)` and hence
   `d_k(T, S) ≤ d_k^anch(T, S, x_{i₀}) ≤ (3 / 2) d_k(T, S)` for all finite merge trees and all
   `k ≥ max(n, m)`. The supremum of `d_k^anch / d_k` equals `3 / 2` in every non-exact regime
   `n ≥ 3, m ≥ 2, max(n, m) ≤ k ≤ n + m - 2` (even for strictly unique lowest leaves, and attained
   whenever `k ≥ m + 1`), whereas the full-radius lowest-leaf surgery has sharp factor `2`,
   already attained at `(n, m, k) = (2, 2, 2)`.
4. **Two-sided simultaneous anchoring and either-side failure**: A three-step surgery sharpens the
   anchored formula for `d_I = d_{n + m - 1}` to simultaneous anchoring on both trees over exactly
   `m^(n - 1) n^(m - 1) + (m - 1) (n - 1) m^(n - 2) n^(m - 2)` pairs (while direct mutual pairing
   of lowest leaves fails even for `d_I`); exact two-sided preservation at capacity `k` holds if
   and only if `n + m - 1 ≤ k ∨ (n ≤ 2 ∧ m ≤ 2)`; and symmetrized either-side anchoring fails on a
   `(6, 6, 7)` pair with strictly unique lowest leaves and `d_I = 8 < d_7 = 9 < 10 = d_7^either`.
5. **Exact anchoring regimes at all capacities**: Lowest-leaf anchoring preserves `d_k(T, S)` at
   every `k ≥ max(n, m)` whenever `min_{i ≠ i₀} M_{i₀, i} > M_{i₀, i₀} + 2 d_k(T, S)` or whenever
   `T` is a canonical comb with essential trunk lowest leaf `i₀` and `S` is arbitrary, with trunk
   sharpness witnessed by `M_*` itself.
-/

namespace Arxiv261205838

/-- A symmetric real matrix `H` on a label type `ι` is cophenetic if every off-diagonal entry is
at least the maximum of its two diagonal entries and satisfies the ultrametric inequality. -/
def IsCophenetic {ι : Type} (H : ι → ι → ℝ) : Prop :=
  (∀ u v : ι, H u v = H v u) ∧
    (∀ u v : ι, max (H u u) (H v v) ≤ H u v) ∧ ∀ u v w : ι, H u v ≤ max (H u w) (H w v)

/-- A cophenetic matrix `M` on `Fin n` is reduced (a leaf cophenetic matrix) if every pair of
distinct labels joins strictly above both of their diagonal birth heights. -/
def IsReducedCophenetic {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  IsCophenetic M ∧ ∀ i i' : Fin n, i ≠ i' → max (M i i) (M i' i') < M i i'

/-- A leaf index `i₀` is a globally lowest leaf of `M` if its birth height is minimal. -/
def IsLowestLeaf {n : ℕ} (M : Fin n → Fin n → ℝ) (i₀ : Fin n) : Prop :=
  ∀ i : Fin n, M i₀ i₀ ≤ M i i

/-- A leaf index `i₀` is a strictly unique globally lowest leaf of `M` if every other leaf has
strictly larger birth height. -/
def IsStrictLowestLeaf {n : ℕ} (M : Fin n → Fin n → ℝ) (i₀ : Fin n) : Prop :=
  ∀ i : Fin n, i ≠ i₀ → M i₀ i₀ < M i i

/-- A cophenetic matrix `M` on `Fin n` is a canonical comb with essential trunk lowest leaf `i₀`
if `i₀` has minimal birth height and every two distinct non-trunk leaves merge at the larger of
their attachment heights to the trunk ray of `i₀`. -/
def IsCanonicalCombAt {n : ℕ} (M : Fin n → Fin n → ℝ) (i₀ : Fin n) : Prop :=
  IsCophenetic M ∧ IsLowestLeaf M i₀ ∧
    ∀ i i' : Fin n, i ≠ i₀ → i' ≠ i₀ → i ≠ i' → M i i' = max (M i₀ i) (M i₀ i')

/-- A finite set `Q` of labels is a strict antichain of `H` if every two distinct elements of `Q`
are incomparable, meaning `H u v > max (H u u) (H v v)`. -/
def IsStrictAntichain {ι : Type} (H : ι → ι → ℝ) (Q : Finset ι) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → max (H u u) (H v v) < H u v

/-- The disjoint union of upward rays `{(u, t) : t ≥ H u u}` presenting a cophenetic matrix `H`. -/
def RayPoint {ι : Type} (H : ι → ι → ℝ) : Type :=
  {p : ι × ℝ // H p.1 p.1 ≤ p.2}

/-- The ray-identification setoid identifying `(u, t)` and `(v, t')` when `t = t' ≥ H u v`. -/
def raySetoid {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) : Setoid (RayPoint H) where
  r p q := p.1.2 = q.1.2 ∧ H p.1.1 q.1.1 ≤ p.1.2
  iseqv :=
    { refl := fun p => ⟨rfl, p.2⟩
      symm := fun {p q} h => ⟨h.1.symm, h.1 ▸ (hH.1 p.1.1 q.1.1 ▸ h.2)⟩
      trans := fun {p q r} hpq hqr => ⟨hpq.1.trans hqr.1,
          le_trans (hH.2.2 p.1.1 r.1.1 q.1.1) (max_le hpq.2 (hpq.1.symm ▸ hqr.2))⟩ }

/-- The topological space on `RayPoint H` giving each label the discrete topology and `ℝ` its
standard order topology. -/
abbrev rayPointTopology {ι : Type} (H : ι → ι → ℝ) : TopologicalSpace (RayPoint H) :=
  @instTopologicalSpaceSubtype (ι × ℝ) _
    (@instTopologicalSpaceProd ι ℝ ⊥ inferInstance)

/-- The finite merge tree `T(H)` presented by a cophenetic matrix `H`, realized as the quotient of
the disjoint union of rays by `raySetoid H hH`. -/
def RayTree {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) : Type :=
  Quotient (raySetoid H hH)

/-- The quotient topology on the finite merge tree `RayTree H hH`. -/
abbrev rayTreeTopology {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) :
    TopologicalSpace (RayTree H hH) :=
  @instTopologicalSpaceQuotient (RayPoint H) (raySetoid H hH) (rayPointTopology H)

/-- The height function `h : T(H) → ℝ` on the finite merge tree presented by `H`. -/
def treeHeight {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} : RayTree H hH → ℝ :=
  Quotient.lift (fun p => p.1.2) (fun _ _ h => h.1)

/-- The ancestor partial order `u ≼ v` on `T(H)`, meaning `v` lies on the upward ray of `u`. -/
def treeAnc {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} :
    RayTree H hH → RayTree H hH → Prop :=
  Quotient.lift₂ (fun p q => p.1.2 ≤ q.1.2 ∧ H p.1.1 q.1.1 ≤ q.1.2)
    (fun a₁ b₁ a₂ b₂ ha hb => propext
        ⟨fun h => ⟨le_trans (le_of_eq ha.1.symm) (le_trans h.1 (le_of_eq hb.1)),
            le_trans (hH.2.2 a₂.1.1 b₂.1.1 a₁.1.1)
              (max_le
                (le_trans (hH.1 a₂.1.1 a₁.1.1 ▸ ha.2) (le_trans h.1 (le_of_eq hb.1)))
                (le_trans (hH.2.2 a₁.1.1 b₂.1.1 b₁.1.1)
                  (max_le (le_trans h.2 (le_of_eq hb.1)) (le_trans hb.2 (le_of_eq hb.1)))))⟩,
         fun h =>
          ⟨le_trans (le_of_eq ha.1) (le_trans h.1 (le_of_eq hb.1.symm)),
            le_trans (hH.2.2 a₁.1.1 b₁.1.1 a₂.1.1)
              (max_le
                (le_trans (le_trans ha.2 (le_of_eq ha.1))
                  (le_trans h.1 (le_of_eq hb.1.symm)))
                (le_trans (hH.2.2 a₂.1.1 b₁.1.1 b₂.1.1)
                  (max_le (le_trans h.2 (le_of_eq hb.1.symm))
                    (hH.1 b₂.1.1 b₁.1.1 ▸ hb.2))))⟩⟩)

/-- The upward shift map `sh_θ : T(H) → T(H)` sending each point to its ancestor `θ` higher. -/
def treeShift {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} (θ : ℝ) (hθ : 0 ≤ θ) :
    RayTree H hH → RayTree H hH :=
  Quotient.map (fun p => ⟨(p.1.1, p.1.2 + θ), le_add_of_le_of_nonneg p.2 hθ⟩)
    (fun _ _ h => ⟨congrArg (· + θ) h.1, le_add_of_le_of_nonneg h.2 hθ⟩)

/-- A point `x` of `T(H)` is a leaf if it has no strict descendant under `treeAnc`. -/
def IsTreeLeaf {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} (x : RayTree H hH) : Prop :=
  ∀ y : RayTree H hH, treeAnc y x → y = x

/-- A finite merge tree packaged via a nonempty finite cophenetic presentation. -/
structure FiniteMergeTree where
  /-- Number of presenting labels. -/
  numLabels : ℕ
  /-- The label set is nonempty. -/
  pos : 1 ≤ numLabels
  /-- Presenting cophenetic matrix. -/
  mat : Fin numLabels → Fin numLabels → ℝ
  /-- Cophenetic property of `mat`. -/
  coph : IsCophenetic mat

/-- Construct the `FiniteMergeTree` presented by a cophenetic matrix `M` on `Fin n` (`n ≥ 1`). -/
def treeOfMatrix {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin n → ℝ) (hM : IsCophenetic M) :
    FiniteMergeTree :=
  ⟨n, hn, M, hM⟩

/-- A finite merge tree `U` lies in `MT_k` if it has at most `k` leaves. -/
def HasAtMostLeaves (U : FiniteMergeTree) (k : ℕ) : Prop :=
  ∀ S : Finset (RayTree U.mat U.coph), (∀ x ∈ S, IsTreeLeaf x) → S.card ≤ k

/-- Height-preserving topological and order isomorphism of finite merge trees. -/
def IsMergeTreeIso (T S : FiniteMergeTree) : Prop :=
  ∃ (φ : RayTree T.mat T.coph → RayTree S.mat S.coph)
    (ψ : RayTree S.mat S.coph → RayTree T.mat T.coph),
    @Continuous _ _ (rayTreeTopology T.mat T.coph) (rayTreeTopology S.mat S.coph) φ ∧
      @Continuous _ _ (rayTreeTopology S.mat S.coph) (rayTreeTopology T.mat T.coph) ψ ∧
      (∀ u u', treeAnc u u' ↔ treeAnc (φ u) (φ u')) ∧
      (∀ u, treeHeight (φ u) = treeHeight u) ∧
      (∀ u, ψ (φ u) = u) ∧
      ∀ v, φ (ψ v) = v

/-- An `ε`-interleaving between finite merge trees `T` and `S`: continuous ancestor-preserving maps
`φ : T → S` and `ψ : S → T` raising heights by `ε` whose two composites are `sh_{2ε}`. -/
def IsInterleaving (T S : FiniteMergeTree) (ε : ℝ) : Prop :=
  ∃ hε : 0 ≤ ε,
    ∃ (φ : RayTree T.mat T.coph → RayTree S.mat S.coph)
      (ψ : RayTree S.mat S.coph → RayTree T.mat T.coph),
      @Continuous _ _ (rayTreeTopology T.mat T.coph) (rayTreeTopology S.mat S.coph) φ ∧
        @Continuous _ _ (rayTreeTopology S.mat S.coph) (rayTreeTopology T.mat T.coph) ψ ∧
        (∀ u u', treeAnc u u' → treeAnc (φ u) (φ u')) ∧
        (∀ v v', treeAnc v v' → treeAnc (ψ v) (ψ v')) ∧
        (∀ u, treeHeight (φ u) = treeHeight u + ε) ∧
        (∀ v, treeHeight (ψ v) = treeHeight v + ε) ∧
        (∀ u, ψ (φ u) = treeShift (2 * ε) (mul_nonneg zero_le_two hε) u) ∧
        ∀ v, φ (ψ v) = treeShift (2 * ε) (mul_nonneg zero_le_two hε) v

/-- The interleaving distance `d_I(T, S)` between finite merge trees `T` and `S`. -/
noncomputable def interleavingDist (T S : FiniteMergeTree) : ℝ :=
  sInf {ε : ℝ | IsInterleaving T S ε}

/-- A finite partition `0 = s_0 ≤ s_1 ≤ ... ≤ s_r = 1` of the unit interval `[0, 1]`. -/
def IsUnitPartition (r : ℕ) (pts : Fin (r + 1) → ℝ) : Prop :=
  pts 0 = 0 ∧ pts (Fin.last r) = 1 ∧ Monotone pts

/-- The set of `d_I`-variation sums of a path `γ : ℝ → FiniteMergeTree` on `[0, 1]`. -/
def variationSums (γ : ℝ → FiniteMergeTree) : Set ℝ :=
  {v : ℝ | ∃ (r : ℕ) (pts : Fin (r + 1) → ℝ), IsUnitPartition r pts ∧
    v = Finset.univ.sum (fun ν : Fin r => interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ)))}

/-- A `d_I`-continuous rectifiable path from `T` to `S` on `[0, 1]` staying inside `MT_k`. -/
def IsRectifiableCapPath (T S : FiniteMergeTree) (k : ℕ) (γ : ℝ → FiniteMergeTree) : Prop :=
  γ 0 = T ∧ γ 1 = S ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasAtMostLeaves (γ s) k) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Set.Icc (0 : ℝ) 1, |s' - s| < δ →
        interleavingDist (γ s') (γ s) < ε) ∧
    BddAbove (variationSums γ)

/-- The `d_I`-length `L_{d_I}(γ)` of a path `γ` on `[0, 1]`. -/
noncomputable def pathLength (γ : ℝ → FiniteMergeTree) : ℝ :=
  sSup (variationSums γ)

/-- The intrinsic leaf-constrained interleaving distance `d_k(T, S)` on `MT_k`: the infimum of
`d_I`-lengths of rectifiable `d_I`-continuous paths from `T` to `S` through trees with at most `k`
leaves. -/
noncomputable def intrinsicDist (T S : FiniteMergeTree) (k : ℕ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → FiniteMergeTree, IsRectifiableCapPath T S k γ ∧ L = pathLength γ}

/-- A parameter `L` bounds the endpoint interleaving cost `E(σ, τ)` of leaf maps `σ` and `τ`. -/
def EndpointCostLe {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ i i' : Fin n, N (σ i) (σ i') - M i i' ≤ L) ∧
    (∀ j j' : Fin m, M (τ j) (τ j') - N j j' ≤ L) ∧
    (∀ i : Fin n, M i (τ (σ i)) - M i i ≤ 2 * L) ∧
    ∀ j : Fin m, N j (σ (τ j)) - N j j ≤ 2 * L

/-- The exact endpoint interleaving cost `E(σ, τ)` of leaf maps `σ : Fin n → Fin m` and
`τ : Fin m → Fin n`. -/
noncomputable def endpointCost {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) : ℝ :=
  sInf {L : ℝ | EndpointCostLe M N σ τ L}

/-- The paired source-coordinate cophenetic matrix `A^{σ,τ,L}` on `Fin n ⊕ Fin m`. -/
def pairedLeft {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (τ : Fin m → Fin n) (L : ℝ) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ
  | Sum.inl i, Sum.inl i' => M i i'
  | Sum.inr j, Sum.inr j' => max (M (τ j) (τ j')) (max (N j j + L) (N j' j' + L))
  | Sum.inl i, Sum.inr j => max (M i (τ j)) (N j j + L)
  | Sum.inr j, Sum.inl i => max (M i (τ j)) (N j j + L)

/-- The paired target-coordinate cophenetic matrix `B^{σ,τ,L}` on `Fin n ⊕ Fin m`. -/
def pairedRight {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (L : ℝ) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ
  | Sum.inl i, Sum.inl i' => max (N (σ i) (σ i')) (max (M i i + L) (M i' i' + L))
  | Sum.inr j, Sum.inr j' => N j j'
  | Sum.inl i, Sum.inr j => max (N (σ i) j) (M i i + L)
  | Sum.inr j, Sum.inl i => max (N (σ i) j) (M i i + L)

/-- The entrywise max path matrix `C^{σ,τ,L}(t) = max(A - t, B - L + t)` on `Fin n ⊕ Fin m`. -/
def maxPathMat {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L t : ℝ) (u v : Fin n ⊕ Fin m) : ℝ :=
  max (pairedLeft M N τ L u v - t) (pairedRight M N σ L u v - L + t)

/-- The capacity threshold `Λ_k(σ, τ)`: the infimum of parameters `L ≥ E(σ, τ)` for which every
tree `T(C^{σ,τ,L}(t))` along the max path (`0 ≤ t ≤ L`) has at most `k` leaves. -/
noncomputable def capacityThreshold {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (σ : Fin n → Fin m) (τ : Fin m → Fin n) : ℝ :=
  sInf {L : ℝ | EndpointCostLe M N σ τ L ∧
    ∀ t ∈ Set.Icc (0 : ℝ) L, ∃ hC : IsCophenetic (maxPathMat M N σ τ L t),
      ∀ S : Finset (RayTree (maxPathMat M N σ τ L t) hC), (∀ x ∈ S, IsTreeLeaf x) → S.card ≤ k}

/-- Witness inequality at `(L, t)` for a pair of labels `(u, v)` and witness choice `w : Bool`
(`false` for an `M`-witness, `true` for an `N`-witness), expressed directly via the linear upper
bounds on `t`, `L - t`, and `L`. -/
def WitnessHolds {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (w : Bool) (u v : Fin n ⊕ Fin m) (L t : ℝ) : Prop :=
  match w, u, v with
  | false, Sum.inl i, Sum.inl i' => max (M i i) (M i' i') + 2 * t < M i i'
  | true, Sum.inl i, Sum.inl i' => max (M i i) (M i' i') + L < N (σ i) (σ i')
  | false, Sum.inr j, Sum.inr j' => max (N j j) (N j' j') + L < M (τ j) (τ j')
  | true, Sum.inr j, Sum.inr j' => max (N j j) (N j' j') + 2 * (L - t) < N j j'
  | false, Sum.inl i, Sum.inr j => M i i + 2 * t < M i (τ j) ∧ N j j + L < M i (τ j)
  | true, Sum.inl i, Sum.inr j => N j j + 2 * (L - t) < N (σ i) j ∧ M i i + L < N (σ i) j
  | false, Sum.inr j, Sum.inl i => M i i + 2 * t < M i (τ j) ∧ N j j + L < M i (τ j)
  | true, Sum.inr j, Sum.inl i => N j j + 2 * (L - t) < N (σ i) j ∧ M i i + L < N (σ i) j

/-- The optional `α`-bound (strict upper bound on `t`) for pair `(u, v)` and witness `w`, where
`none` represents `+∞`. -/
noncomputable def witnessAlpha {n m : ℕ} (M : Fin n → Fin n → ℝ) (τ : Fin m → Fin n)
    (w : Bool) (u v : Fin n ⊕ Fin m) : Option ℝ :=
  match w, u, v with
  | false, Sum.inl i, Sum.inl i' => some ((M i i' - max (M i i) (M i' i')) / 2)
  | false, Sum.inl i, Sum.inr j => some ((M i (τ j) - M i i) / 2)
  | false, Sum.inr j, Sum.inl i => some ((M i (τ j) - M i i) / 2)
  | _, _, _ => none

/-- The optional `β`-bound (strict upper bound on `L - t`) for pair `(u, v)` and witness `w`,
where `none` represents `+∞`. -/
noncomputable def witnessBeta {n m : ℕ} (N : Fin m → Fin m → ℝ) (σ : Fin n → Fin m)
    (w : Bool) (u v : Fin n ⊕ Fin m) : Option ℝ :=
  match w, u, v with
  | true, Sum.inr j, Sum.inr j' => some ((N j j' - max (N j j) (N j' j')) / 2)
  | true, Sum.inl i, Sum.inr j => some ((N (σ i) j - N j j) / 2)
  | true, Sum.inr j, Sum.inl i => some ((N (σ i) j - N j j) / 2)
  | _, _, _ => none

/-- The optional `κ`-bound (strict upper bound on `L`) for pair `(u, v)` and witness `w`, where
`none` represents `+∞`. -/
noncomputable def witnessKappa {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (w : Bool) (u v : Fin n ⊕ Fin m) : Option ℝ :=
  match w, u, v with
  | true, Sum.inl i, Sum.inl i' => some (N (σ i) (σ i') - max (M i i) (M i' i'))
  | false, Sum.inr j, Sum.inr j' => some (M (τ j) (τ j') - max (N j j) (N j' j'))
  | false, Sum.inl i, Sum.inr j => some (M i (τ j) - N j j)
  | true, Sum.inl i, Sum.inr j => some (N (σ i) j - M i i)
  | false, Sum.inr j, Sum.inl i => some (M i (τ j) - N j j)
  | true, Sum.inr j, Sum.inl i => some (N (σ i) j - M i i)
  | _, _, _ => none

/-- Minimum of two optional real upper bounds, with `none` acting as `+∞`. -/
noncomputable def optMin : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

/-- Sum of two optional real upper bounds, with `none` acting as `+∞`. -/
noncomputable def optAdd : Option ℝ → Option ℝ → Option ℝ
  | some x, some y => some (x + y)
  | _, _ => none

/-- Minimum of a family of optional real upper bounds over a finite set, with `none` as `+∞`. -/
noncomputable def finsetOptMin {α : Type} (s : Finset α) (f : α → Option ℝ) : Option ℝ :=
  let vals := @Finset.biUnion α ℝ (Classical.decEq ℝ) s
    (fun x => match f x with | some r => {r} | none => ∅)
  if h : vals.Nonempty then some (vals.min' h) else none

/-- Finite evaluation of a combined witness obstruction `λ(Q, w)` from optional bounds
`α(Q, w), β(Q, w), κ(Q, w)`. -/
noncomputable def evalWitnessBounds (a b c : Option ℝ) : ℝ :=
  @ite ℝ
    ((match a with | some x => x ≤ 0 | none => False) ∨
      (match b with | some x => x ≤ 0 | none => False) ∨
      (match c with | some x => x ≤ 0 | none => False))
    (Classical.propDecidable _) 0
    (match optMin c (optAdd a b) with
    | some v => v
    | none => 0)

/-- The explicit finite threshold `λ(Q, w)` associated to a label subset `Q` and a pair-witness
assignment `w : (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → Bool`. -/
noncomputable def pairWitnessValue {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (Q : Finset (Fin n ⊕ Fin m))
    (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool) : ℝ :=
  let pairs := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)
  evalWitnessBounds
    (finsetOptMin pairs (fun p => witnessAlpha M τ (w p.1 p.2) p.1 p.2))
    (finsetOptMin pairs (fun p => witnessBeta N σ (w p.1 p.2) p.1 p.2))
    (finsetOptMin pairs (fun p => witnessKappa M N σ τ (w p.1 p.2) p.1 p.2))

/-- The closed-form combinatorial capacity threshold `max(E(σ, τ), max_{|Q| = k + 1, w} λ(Q, w))`
built from explicit halves, sums, minima, and maxima of differences of entries of `M` and `N`. -/
noncomputable def witnessThreshold {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (σ : Fin n → Fin m) (τ : Fin m → Fin n) : ℝ :=
  sSup (insert (endpointCost M N σ τ)
    {v : ℝ | ∃ (Q : Finset (Fin n ⊕ Fin m)) (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool),
      Q.card = k + 1 ∧ (∀ u u', w u u' = w u' u) ∧ v = pairWitnessValue M N σ τ Q w})

/-- The explicit finite arithmetic candidate set `D(M, N)` of cardinality at most `2 n^2 m^2`. -/
noncomputable def candidateFinset {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) :
    Finset ℝ :=
  let diffs :=
    @Finset.image _ ℝ (Classical.decEq ℝ)
      (fun p : (Fin n × Fin n) × (Fin m × Fin m) => |M p.1.1 p.1.2 - N p.2.1 p.2.2|) Finset.univ
  let sums :=
    @Finset.image _ ℝ (Classical.decEq ℝ)
      (fun p : (Fin n × Fin n) × (Fin m × Fin m) =>
        (M p.1.1 p.1.2 - M p.1.1 p.1.1) / 2 + (N p.2.1 p.2.2 - N p.2.1 p.2.1) / 2) Finset.univ
  @Union.union (Finset ℝ) (@Finset.instUnion ℝ (Classical.decEq ℝ)) diffs sums

/-- The lowest-leaf anchored threshold minimum `min {Λ_k(σ, τ) : τ(σ(i₀)) = i₀}` over the
`m^n * n^(m - 1)` pairs of leaf maps fixing a globally lowest leaf `i₀` of `M`. -/
noncomputable def anchoredDist {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (i₀ : Fin n) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    τ (σ i₀) = i₀ ∧ L = capacityThreshold M N k σ τ}

/-- The weak image-anchored threshold minimum `min {Λ_k(σ, τ) : i₀ ∈ range τ}` requiring only that
the reverse leaf map hits `i₀`. -/
noncomputable def imageAnchoredDist {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (i₀ : Fin n) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    (∃ j : Fin m, τ j = i₀) ∧ L = capacityThreshold M N k σ τ}

/-- The two-sided simultaneously anchored threshold minimum
`min {Λ_k(σ, τ) : τ(σ(i₀)) = i₀ ∧ σ(τ(j₀)) = j₀}`. -/
noncomputable def twoSidedAnchoredDist {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (i₀ : Fin n) (j₀ : Fin m) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧ L = capacityThreshold M N k σ τ}

/-- The direct mutual-lowest-leaf endpoint-cost minimum
`min {E(σ, τ) : σ(i₀) = j₀ ∧ τ(j₀) = i₀}`. -/
noncomputable def directAnchoredInterleavingDist {n m : ℕ} (M : Fin n → Fin n → ℝ)
    (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    σ i₀ = j₀ ∧ τ j₀ = i₀ ∧ L = endpointCost M N σ τ}

/-- The full-radius lowest-leaf target surgery `τ'` keeping `σ` and sending `j` to `i₀` whenever
`N j (σ i₀) ≤ M i₀ i₀ + L`. -/
noncomputable def fullRadiusSurgery {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) (i₀ : Fin n) (j : Fin m) : Fin n :=
  @ite _ (N j (σ i₀) ≤ M i₀ i₀ + L) (Classical.propDecidable _) i₀ (τ j)

/-- Source subtree redirection updating `σ` at `i₀` to a chosen target index `j₁`. -/
def redirectSource {n m : ℕ} (σ : Fin n → Fin m) (i₀ : Fin n) (j₁ : Fin m) (i : Fin n) : Fin m :=
  if i = i₀ then j₁ else σ i

/-- The adaptive half-radius target surgery `τ_♯` centered at `j₁`, sending `j` to `i₀` when
`j = j₁` or when both `N j j₁ ≤ M i₀ i₀ + L / 2` and `M i₀ (τ j) = M i₀ (τ j₁)`. -/
noncomputable def adaptiveHalfRadiusTarget {n m : ℕ} (M : Fin n → Fin n → ℝ)
    (N : Fin m → Fin m → ℝ) (τ : Fin m → Fin n) (L : ℝ) (i₀ : Fin n) (j₁ j : Fin m) : Fin n :=
  @ite _ (j = j₁ ∨ (N j j₁ ≤ M i₀ i₀ + L / 2 ∧ M i₀ (τ j) = M i₀ (τ j₁)))
    (Classical.propDecidable _) i₀ (τ j)

/-- The set of multiplicative lowest-leaf anchoring distortion ratios `d_k^anch / d_k` across all
non-isomorphic reduced `n`-leaf and `m`-leaf merge trees at capacity `k`. -/
def anchoringDistortionSet (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Set ℝ :=
  {r : ℝ | ∃ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
    IsLowestLeaf M i₀ ∧ 0 < intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k ∧
      r = anchoredDist M N k i₀ /
        intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k}

/-- The set of multiplicative lowest-leaf anchoring distortion ratios `d_k^anch / d_k` restricted
to reduced merge trees whose lowest leaves are strictly unique. -/
def strictAnchoringDistortionSet (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Set ℝ :=
  {r : ℝ | ∃ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
    (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
    IsStrictLowestLeaf M i₀ ∧ IsStrictLowestLeaf N j₀ ∧
      0 < intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k ∧
      r = anchoredDist M N k i₀ /
        intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k}

/-- The minimal single-digit `3`-leaf source matrix `M_* = [[2, 6, 6], [6, 2, 5], [6, 5, 2]]`
achieving the sharp `3 / 2` anchoring distortion at capacity `k = 3`. -/
def minCounterexampleM (i i' : Fin 3) : ℝ :=
  if i = i' then 2 else if i.1 = 0 ∨ i'.1 = 0 then 6 else 5

/-- The minimal single-digit `2`-leaf target matrix `N_* = [[0, 3], [3, 0]]` paired with `M_*`. -/
def minCounterexampleN (j j' : Fin 2) : ℝ :=
  if j = j' then 0 else 3

/-- The one-parameter `3`-leaf family `M_q = [[2q, 6q, 6q], [6q, 2q + 1, 5q], [6q, 5q, 2q + 2]]`
with strictly unique lowest leaf `0` and all leaf and branching heights distinct (`q ≥ 3`). -/
def strictFamilyM (q : ℕ) (i i' : Fin 3) : ℝ :=
  if i = i' then
    if i.1 = 0 then 2 * (q : ℝ) else if i.1 = 1 then 2 * (q : ℝ) + 1 else 2 * (q : ℝ) + 2
  else if i.1 = 0 ∨ i'.1 = 0 then 6 * (q : ℝ) else 5 * (q : ℝ)

/-- The one-parameter `2`-leaf family `N_q = [[0, 3q], [3q, 1]]` with strictly unique lowest leaf
`0` and distinct leaf and branching heights (`q ≥ 3`). -/
def strictFamilyN (q : ℕ) (j j' : Fin 2) : ℝ :=
  if j = j' then (if j.1 = 0 then 0 else 1) else 3 * (q : ℝ)

/-- The `2`-leaf source matrix `[[2, 6], [6, 2]]` achieving the sharp factor `2` for
`fullRadiusSurgery` at `(n, m, k) = (2, 2, 2)`. -/
def surgerySharpM (i i' : Fin 2) : ℝ :=
  if i = i' then 2 else 6

/-- The `2`-leaf target matrix `[[0, 4], [4, 0]]` paired with `surgerySharpM`. -/
def surgerySharpN (j j' : Fin 2) : ℝ :=
  if j = j' then 0 else 4

/-- The `6`-leaf source matrix with strictly unique lowest leaf `0` (height `0`) on which
symmetrized either-side anchoring fails at capacity `k = 7`. -/
def eitherSideM (i i' : Fin 6) : ℝ :=
  if i = i' then
    if i.1 = 0 then 0 else if i.1 = 3 then 10 else 2
  else if i.1 < 4 ∧ i'.1 < 4 then
    if i.1 = 3 ∨ i'.1 = 3 then 40 else if i.1 = 0 ∨ i'.1 = 0 then 18 else 16
  else if 4 ≤ i.1 ∧ 4 ≤ i'.1 then 8
  else 100

/-- The `6`-leaf target matrix with strictly unique lowest leaf `0` (height `0`) paired with
`eitherSideM` at capacity `k = 7`. -/
def eitherSideN (j j' : Fin 6) : ℝ :=
  if j = j' then
    if j.1 = 0 then 0 else if j.1 = 5 then 10 else 2
  else if j.1 < 3 ∧ j'.1 < 3 then
    if j.1 = 0 ∨ j'.1 = 0 then 18 else 16
  else if 3 ≤ j.1 ∧ 3 ≤ j'.1 then
    if j.1 = 5 ∨ j'.1 = 5 then 40 else 8
  else 100

private def labelPt {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) (u : ι) : RayTree H hH :=
  Quotient.mk (raySetoid H hH) ⟨(u, H u u), le_rfl⟩

private def rayMk {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) (u : ι) (t : ℝ)
    (ht : H u u ≤ t) : RayTree H hH :=
  Quotient.mk (raySetoid H hH) ⟨(u, t), ht⟩

private lemma coph_diag_le_left {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H) (u v : ι) :
    H u u ≤ H u v :=
  le_trans (le_max_left _ _) (hH.2.1 u v)

private lemma coph_diag_le_right {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H) (u v : ι) :
    H v v ≤ H u v :=
  le_trans (le_max_right _ _) (hH.2.1 u v)

private lemma coph_add_const {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H) (c : ℝ) :
    IsCophenetic (fun u v => H u v + c) := by
  refine ⟨fun u v => by dsimp; rw [hH.1 u v], fun u v => ?_, fun u v w => ?_⟩
  · have h := hH.2.1 u v
    rcases le_total (H u u) (H v v) with huv | huv
    · rw [max_eq_right (by linarith)]
      have : H v v ≤ H u v := le_trans (le_max_right _ _) h; linarith
    · rw [max_eq_left (by linarith)]
      have : H u u ≤ H u v := le_trans (le_max_left _ _) h; linarith
  · have h := hH.2.2 u v w
    rcases le_max_iff.mp h with h1 | h2
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

private lemma coph_max {ι : Type} {H₁ H₂ : ι → ι → ℝ}
    (h₁ : IsCophenetic H₁) (h₂ : IsCophenetic H₂) :
    IsCophenetic (fun u v => max (H₁ u v) (H₂ u v)) := by
  refine ⟨fun u v => by dsimp; rw [h₁.1 u v, h₂.1 u v], fun u v => ?_, fun u v w => ?_⟩
  · exact max_le
      (max_le_max (coph_diag_le_left h₁ u v) (coph_diag_le_left h₂ u v))
      (max_le_max (coph_diag_le_right h₁ u v) (coph_diag_le_right h₂ u v))
  · refine max_le ?_ ?_
    · rcases le_max_iff.mp (h₁.2.2 u v w) with h | h
      · exact le_max_of_le_left (le_trans h (le_max_left _ _))
      · exact le_max_of_le_right (le_trans h (le_max_left _ _))
    · rcases le_max_iff.mp (h₂.2.2 u v w) with h | h
      · exact le_max_of_le_left (le_trans h (le_max_right _ _))
      · exact le_max_of_le_right (le_trans h (le_max_right _ _))

private lemma coph_ultra_eq {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H)
    {u v w : ι} (h : H u w < H v w) : H u v = H v w := by
  apply le_antisymm
  · exact le_trans (hH.2.2 u v w) (max_le (le_of_lt h) (le_of_eq (hH.1 w v)))
  · have h2 := hH.2.2 v w u
    rw [hH.1 v u] at h2
    rcases le_max_iff.mp h2 with hvu | huw
    · exact hvu
    · linarith

private lemma coph_chain4 {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H) (a b c d : ι) :
    H a d ≤ max (H a b) (max (H b c) (H c d)) :=
  le_trans (hH.2.2 a d b) (max_le_max le_rfl (hH.2.2 b d c))

private lemma coph_reindex {ι₁ ι₂ : Type} {H : ι₂ → ι₂ → ℝ} (hH : IsCophenetic H)
    (e : ι₁ → ι₂) : IsCophenetic (fun u v => H (e u) (e v)) :=
  ⟨fun u v => hH.1 (e u) (e v), fun u v => hH.2.1 (e u) (e v),
   fun u v w => hH.2.2 (e u) (e v) (e w)⟩

private lemma rayMk_eq_iff {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {u v : ι} {s t : ℝ} (hu : H u u ≤ s) (hv : H v v ≤ t) :
    rayMk H hH u s hu = rayMk H hH v t hv ↔ s = t ∧ H u v ≤ s :=
  Quotient.eq

private lemma treeAnc_refl {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (x : RayTree H hH) : treeAnc x x := by
  refine Quotient.inductionOn x (fun p => ?_)
  exact ⟨le_rfl, p.2⟩

private lemma treeAnc_trans {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x y z : RayTree H hH} (hxy : treeAnc x y) (hyz : treeAnc y z) : treeAnc x z := by
  revert hxy hyz
  refine Quotient.inductionOn₃ x y z (fun p q r hxy hyz => ?_)
  exact ⟨le_trans hxy.1 hyz.1,
    le_trans (hH.2.2 p.1.1 r.1.1 q.1.1) (max_le (le_trans hxy.2 hyz.1) hyz.2)⟩

private lemma treeAnc_antisymm {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x y : RayTree H hH} (hxy : treeAnc x y) (hyx : treeAnc y x) : x = y := by
  revert hxy hyx
  refine Quotient.inductionOn₂ x y (fun p q hxy hyx => ?_)
  apply Quotient.sound
  have heq : p.1.2 = q.1.2 := le_antisymm hxy.1 hyx.1
  exact ⟨heq, heq.symm ▸ hxy.2⟩

private lemma treeAnc_height_le {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x y : RayTree H hH} (hxy : treeAnc x y) : treeHeight x ≤ treeHeight y := by
  revert hxy
  exact Quotient.inductionOn₂ x y (fun _ _ h => h.1)

private lemma treeAnc_eq_of_height_eq {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x y : RayTree H hH} (hxy : treeAnc x y) (hh : treeHeight x = treeHeight y) : x = y := by
  revert hxy hh
  refine Quotient.inductionOn₂ x y (fun p q hxy hh => ?_)
  have he : p.1.2 = q.1.2 := hh
  exact Quotient.sound ⟨he, he.symm ▸ hxy.2⟩

private lemma treeAnc_up_comparable {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x y z : RayTree H hH} (hxy : treeAnc x y) (hxz : treeAnc x z) :
    treeAnc y z ∨ treeAnc z y := by
  revert hxy hxz
  refine Quotient.inductionOn₃ x y z (fun p q r hxy hxz => ?_)
  rcases le_total q.1.2 r.1.2 with hqr | hrq
  · left
    refine ⟨hqr, le_trans (hH.2.2 q.1.1 r.1.1 p.1.1) (max_le ?_ hxz.2)⟩
    rw [hH.1 q.1.1 p.1.1]; exact le_trans hxy.2 hqr
  · right
    refine ⟨hrq, le_trans (hH.2.2 r.1.1 q.1.1 p.1.1) (max_le ?_ hxy.2)⟩
    rw [hH.1 r.1.1 p.1.1]; exact le_trans hxz.2 hrq

private lemma treeAnc_shift {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (θ : ℝ) (hθ : 0 ≤ θ) (x : RayTree H hH) : treeAnc x (treeShift θ hθ x) := by
  refine Quotient.inductionOn x (fun p => ?_)
  exact ⟨by linarith, le_add_of_le_of_nonneg p.2 hθ⟩

private lemma treeHeight_shift {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (θ : ℝ) (hθ : 0 ≤ θ) (x : RayTree H hH) :
    treeHeight (treeShift θ hθ x) = treeHeight x + θ :=
  Quotient.inductionOn x (fun _ => rfl)

private lemma treeAnc_shift_of_height {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x y : RayTree H hH} {θ : ℝ} (hθ : 0 ≤ θ) (hxy : treeAnc x y)
    (hh : treeHeight y = treeHeight x + θ) : y = treeShift θ hθ x := by
  rcases treeAnc_up_comparable hxy (treeAnc_shift θ hθ x) with h | h
  · exact treeAnc_eq_of_height_eq h (by rw [treeHeight_shift, hh])
  · exact (treeAnc_eq_of_height_eq h (by rw [treeHeight_shift, hh])).symm

private lemma treeShift_add {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : RayTree H hH) :
    treeShift b hb (treeShift a ha x) = treeShift (a + b) (add_nonneg ha hb) x := by
  refine Quotient.inductionOn x (fun p => ?_)
  apply Quotient.sound
  exact ⟨by dsimp; ring, by dsimp; linarith [p.2]⟩

private lemma treeShift_zero {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (x : RayTree H hH) : treeShift 0 le_rfl x = x := by
  refine Quotient.inductionOn x (fun p => ?_)
  apply Quotient.sound
  exact ⟨add_zero p.1.2, by simpa using p.2⟩

private lemma treeShift_mono {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (θ : ℝ) (hθ : 0 ≤ θ) {x y : RayTree H hH} (hxy : treeAnc x y) :
    treeAnc (treeShift θ hθ x) (treeShift θ hθ y) := by
  revert hxy
  refine Quotient.inductionOn₂ x y (fun p q hxy => ?_)
  exact ⟨by dsimp; linarith [hxy.1], by dsimp; linarith [hxy.2]⟩

private lemma continuous_rayMap {ι₁ ι₂ : Type} {H₁ : ι₁ → ι₁ → ℝ} {H₂ : ι₂ → ι₂ → ℝ}
    (h₁ : IsCophenetic H₁) (h₂ : IsCophenetic H₂) (f : ι₁ → ι₂) (c : ℝ)
    (hdom : ∀ u, H₂ (f u) (f u) ≤ H₁ u u + c)
    (hrel : ∀ u v t, H₁ u u ≤ t → H₁ v v ≤ t → H₁ u v ≤ t → H₂ (f u) (f v) ≤ t + c) :
    @Continuous _ _ (rayTreeTopology H₁ h₁) (rayTreeTopology H₂ h₂)
      (Quotient.map
        (fun p : RayPoint H₁ =>
          ⟨(f p.1.1, p.1.2 + c), le_trans (hdom p.1.1) (add_le_add_left p.2 c)⟩)
        (fun p q h =>
          ⟨congrArg (· + c) h.1, hrel p.1.1 q.1.1 p.1.2 p.2 (h.1.symm ▸ q.2) h.2⟩)) := by
  let _ : TopologicalSpace ι₁ := ⊥
  let _ : DiscreteTopology ι₁ := ⟨rfl⟩
  let _ : TopologicalSpace ι₂ := ⊥
  let _ : DiscreteTopology ι₂ := ⟨rfl⟩
  let _ : TopologicalSpace (RayPoint H₁) := rayPointTopology H₁
  let _ : TopologicalSpace (RayPoint H₂) := rayPointTopology H₂
  let _ : TopologicalSpace (Quotient (raySetoid H₁ h₁)) := rayTreeTopology H₁ h₁
  let _ : TopologicalSpace (Quotient (raySetoid H₂ h₂)) := rayTreeTopology H₂ h₂
  refine continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _))
  exact Continuous.prodMk
    (continuous_of_discreteTopology.comp (continuous_fst.comp continuous_subtype_val))
    ((continuous_snd.comp continuous_subtype_val).add continuous_const)

private lemma continuous_treeShift {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    @Continuous _ _ (rayTreeTopology H hH) (rayTreeTopology H hH) (treeShift θ hθ) :=
  continuous_rayMap hH hH id θ (fun _ => le_add_of_le_of_nonneg le_rfl hθ)
    (fun _ _ _ _ _ h => le_add_of_le_of_nonneg h hθ)

private lemma leaf_eq_labelPt {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H}
    {x : RayTree H hH} (hx : IsTreeLeaf x) : ∃ u : ι, x = labelPt H hH u := by
  refine Quotient.inductionOn x (fun p hxp => ?_) hx
  refine ⟨p.1.1, (hxp (labelPt H hH p.1.1) ⟨p.2, p.2⟩).symm⟩

private lemma exists_leaf_below {ι : Type} [Finite ι] {H : ι → ι → ℝ} {hH : IsCophenetic H}
    (x : RayTree H hH) : ∃ y : RayTree H hH, IsTreeLeaf y ∧ treeAnc y x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let dp := Classical.decPred (fun u : ι => treeAnc (labelPt H hH u) x)
  let S : Finset ι := @Finset.filter ι (fun u => treeAnc (labelPt H hH u) x) dp Finset.univ
  have hmemS : ∀ u : ι, u ∈ S ↔ treeAnc (labelPt H hH u) x := fun u =>
    (@Finset.mem_filter ι _ dp Finset.univ u).trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ u, h⟩⟩
  have hne : S.Nonempty := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep x
    exact ⟨p.1.1, (hmemS p.1.1).mpr (hp ▸ show treeAnc (labelPt H hH p.1.1)
      (Quotient.mk (raySetoid H hH) p) from ⟨p.2, p.2⟩)⟩
  obtain ⟨u₀, hu₀, hmin⟩ := S.exists_min_image (fun u => H u u) hne
  have hu₀x : treeAnc (labelPt H hH u₀) x := (hmemS u₀).mp hu₀
  refine ⟨labelPt H hH u₀, ?_, hu₀x⟩
  intro y hy
  refine Quotient.inductionOn y (fun p hp => ?_) hy
  have hlp : treeAnc (labelPt H hH p.1.1) (Quotient.mk (raySetoid H hH) p) := ⟨p.2, p.2⟩
  have hpx : treeAnc (labelPt H hH p.1.1) x := treeAnc_trans (treeAnc_trans hlp hp) hu₀x
  have hle : H u₀ u₀ ≤ H p.1.1 p.1.1 := hmin p.1.1 ((hmemS p.1.1).mpr hpx)
  have heq : p.1.2 = H u₀ u₀ := le_antisymm hp.1 (le_trans hle p.2)
  exact Quotient.sound ⟨heq, heq.symm ▸ hp.2⟩

private lemma labelPt_isLeaf_iff {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H) (u : ι) :
    IsTreeLeaf (labelPt H hH u) ↔ ∀ v : ι, H v u = H u u → H u u ≤ H v v := by
  constructor
  · intro hl v hvu
    have hanc : treeAnc (labelPt H hH v) (labelPt H hH u) :=
      ⟨by linarith [coph_diag_le_left hH v u], le_of_eq hvu⟩
    have heq : labelPt H hH v = labelPt H hH u := hl _ hanc
    have hs : H v v = H u u := ((rayMk_eq_iff le_rfl le_rfl).mp heq).1; linarith
  · intro h y hy
    refine Quotient.inductionOn y (fun p hp => ?_) hy
    have hvu : H p.1.1 u = H u u := le_antisymm hp.2 (coph_diag_le_right hH p.1.1 u)
    have huv : H u u ≤ H p.1.1 p.1.1 := h p.1.1 hvu
    have heq : p.1.2 = H u u := le_antisymm hp.1 (le_trans huv p.2)
    exact Quotient.sound ⟨heq, heq.symm ▸ hp.2⟩

private lemma labelPt_incomparable_iff {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H)
    (u v : ι) :
    (¬ treeAnc (labelPt H hH u) (labelPt H hH v) ∧ ¬ treeAnc (labelPt H hH v) (labelPt H hH u)) ↔
      max (H u u) (H v v) < H u v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne (hH.2.1 u v) (fun heq => ?_)
    rcases le_total (H u u) (H v v) with huv | hvu
    · rw [max_eq_right huv] at heq; exact h1 ⟨huv, le_of_eq heq.symm⟩
    · rw [max_eq_left hvu] at heq; exact h2 ⟨hvu, by rw [hH.1 v u]; exact le_of_eq heq.symm⟩
  · intro hlt; rw [max_lt_iff] at hlt
    refine ⟨fun h => ?_, fun h => ?_⟩
    · linarith [h.2, hlt.2]
    · have : H u v ≤ H u u := by rw [hH.1 u v]; exact h.2
      linarith [hlt.1]

private lemma antichain_card_le_leaves {ι : Type} [Finite ι] {H : ι → ι → ℝ}
    {hH : IsCophenetic H} {Q : Finset ι} (hQ : IsStrictAntichain H Q) :
    ∃ S : Finset (RayTree H hH), (∀ x ∈ S, IsTreeLeaf x) ∧ Q.card = S.card := by
  have hex : ∀ u : ι, ∃ y : RayTree H hH, IsTreeLeaf y ∧ treeAnc y (labelPt H hH u) :=
    fun u => exists_leaf_below (labelPt H hH u)
  choose f hf using hex
  refine ⟨@Finset.image ι (RayTree H hH) (Classical.decEq _) f Q, ?_, ?_⟩
  · intro x hx
    rcases (@Finset.mem_image ι (RayTree H hH) (Classical.decEq _) f Q x).mp hx with ⟨u, _, rfl⟩
    exact (hf u).1
  · symm
    refine @Finset.card_image_of_injOn ι (RayTree H hH) Q f (Classical.decEq _)
      (fun u hu v hv hfu => ?_)
    by_contra huv
    have hlt := hQ u hu v hv huv
    have hinc := (labelPt_incomparable_iff hH u v).mpr hlt
    have h1 : treeAnc (f u) (labelPt H hH u) := (hf u).2
    have h2 : treeAnc (f u) (labelPt H hH v) := hfu ▸ (hf v).2
    rcases treeAnc_up_comparable h1 h2 with h | h
    · exact hinc.1 h
    · exact hinc.2 h

private lemma leaves_card_le_antichain {ι : Type} {H : ι → ι → ℝ} (hH : IsCophenetic H)
    {S : Finset (RayTree H hH)} (hS : ∀ x ∈ S, IsTreeLeaf x) :
    ∃ Q : Finset ι, IsStrictAntichain H Q ∧ S.card = Q.card := by
  have hex : ∀ x : S, ∃ u : ι, x.1 = labelPt H hH u := fun x => leaf_eq_labelPt (hS x.1 x.2)
  choose g hg using hex
  let Q : Finset ι := @Finset.image S ι (Classical.decEq _) g (Finset.attach S)
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext; rw [hg a, hg b, hab]
  have hcard : S.card = Q.card := by
    have hc : Q.card = S.attach.card := by
      let _ : DecidableEq ι := Classical.decEq ι
      exact Finset.card_image_of_injective S.attach hinj
    rw [hc, Finset.card_attach]
  refine ⟨Q, ?_, hcard⟩
  intro u hu v hv huv
  rcases (@Finset.mem_image S ι (Classical.decEq _) g S.attach u).mp hu with ⟨a, _, rfl⟩
  rcases (@Finset.mem_image S ι (Classical.decEq _) g S.attach v).mp hv with ⟨b, _, rfl⟩
  refine (labelPt_incomparable_iff hH (g a) (g b)).mp ⟨fun h => ?_, fun h => ?_⟩
  · have h' : treeAnc a.1 b.1 := by rwa [hg a, hg b]
    exact huv (congrArg g (Subtype.ext (hS b.1 b.2 a.1 h')))
  · have h' : treeAnc b.1 a.1 := by rwa [hg b, hg a]
    exact huv (congrArg g (Subtype.ext (hS a.1 a.2 b.1 h'))).symm

private lemma hasAtMostLeaves_iff_antichain (U : FiniteMergeTree) (k : ℕ) :
    HasAtMostLeaves U k ↔
      ∀ Q : Finset (Fin U.numLabels), IsStrictAntichain U.mat Q → Q.card ≤ k := by
  constructor
  · intro h Q hQ
    obtain ⟨S, hS, hc⟩ := antichain_card_le_leaves hQ; rw [hc]; exact h S hS
  · intro h S hS
    obtain ⟨Q, hQ, hc⟩ := leaves_card_le_antichain U.coph hS; rw [hc]; exact h Q hQ

private lemma antichain_mono_of_diag_eq {ι : Type} {H H' : ι → ι → ℝ}
    (hdiag : ∀ u, H u u = H' u u) (hle : ∀ u v, H u v ≤ H' u v)
    {Q : Finset ι} (hQ : IsStrictAntichain H Q) : IsStrictAntichain H' Q := by
  intro u hu v hv huv; rw [← hdiag u, ← hdiag v]
  exact lt_of_lt_of_le (hQ u hu v hv huv) (hle u v)

/-- Leaf count equals the largest cardinality of a strict antichain of a finite cophenetic
presentation: `T(H)` has at most `k` leaves if and only if every strict antichain has size at most
`k`, enlarging off-diagonal entries cannot decrease the leaf count, and every reduced `n`-leaf
matrix presents a tree with exactly `n` leaves. -/
theorem leafCount_eq_maxAntichain {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin n → ℝ)
    (hM : IsCophenetic M) :
    (∀ k : ℕ, HasAtMostLeaves (treeOfMatrix hn M hM) k ↔
      ∀ Q : Finset (Fin n), IsStrictAntichain M Q → Q.card ≤ k) ∧
    HasAtMostLeaves (treeOfMatrix hn M hM) n ∧
    (∀ (M' : Fin n → Fin n → ℝ) (hM' : IsCophenetic M') (k : ℕ),
      (∀ i, M i i = M' i i) → (∀ i i', M i i' ≤ M' i i') →
      HasAtMostLeaves (treeOfMatrix hn M' hM') k →
      HasAtMostLeaves (treeOfMatrix hn M hM) k) ∧
    (IsReducedCophenetic M → ∀ k : ℕ, HasAtMostLeaves (treeOfMatrix hn M hM) k ↔ n ≤ k) := by
  refine ⟨fun k => hasAtMostLeaves_iff_antichain (treeOfMatrix hn M hM) k, ?_, ?_, ?_⟩
  · rw [hasAtMostLeaves_iff_antichain]
    intro Q _; exact le_trans (Finset.card_le_univ Q) (le_of_eq (Fintype.card_fin n))
  · intro M' hM' k hdiag hle hk; rw [hasAtMostLeaves_iff_antichain] at hk ⊢
    exact fun Q hQ => hk Q (antichain_mono_of_diag_eq hdiag hle hQ)
  · intro hred k; rw [hasAtMostLeaves_iff_antichain]; constructor
    · intro hk
      have huniv : IsStrictAntichain M Finset.univ := fun i _ i' _ hne => hred.2 i i' hne
      have hku : (Finset.univ : Finset (Fin n)).card ≤ k := hk Finset.univ huniv
      rwa [Finset.card_univ, Fintype.card_fin] at hku
    · intro hnk Q _
      exact le_trans (le_trans (Finset.card_le_univ Q) (le_of_eq (Fintype.card_fin n))) hnk

private lemma shift_comm_of_height_add {ι₁ ι₂ : Type} {H₁ : ι₁ → ι₁ → ℝ} {H₂ : ι₂ → ι₂ → ℝ}
    {h₁ : IsCophenetic H₁} {h₂ : IsCophenetic H₂}
    {f : RayTree H₁ h₁ → RayTree H₂ h₂} {c : ℝ}
    (hanc : ∀ u u', treeAnc u u' → treeAnc (f u) (f u'))
    (hh : ∀ u, treeHeight (f u) = treeHeight u + c)
    (θ : ℝ) (hθ : 0 ≤ θ) (u : RayTree H₁ h₁) :
    f (treeShift θ hθ u) = treeShift θ hθ (f u) :=
  treeAnc_shift_of_height hθ (hanc u _ (treeAnc_shift θ hθ u))
    (by rw [hh, treeHeight_shift, hh]; ring)

private lemma isInterleaving_refl (T : FiniteMergeTree) : IsInterleaving T T 0 := by
  refine ⟨le_rfl, id, id, @continuous_id _ (rayTreeTopology T.mat T.coph),
    @continuous_id _ (rayTreeTopology T.mat T.coph), fun _ _ h => h, fun _ _ h => h,
    fun u => (add_zero _).symm, fun v => (add_zero _).symm, ?_, ?_⟩
  · intro u
    simpa [mul_zero] using (treeShift_zero u).symm
  · intro v
    simpa [mul_zero] using (treeShift_zero v).symm

private lemma isInterleaving_symm {T S : FiniteMergeTree} {ε : ℝ} (h : IsInterleaving T S ε) :
    IsInterleaving S T ε := by
  rcases h with ⟨hε, φ, ψ, hcφ, hcψ, haφ, haψ, hhφ, hhψ, hψφ, hφψ⟩
  exact ⟨hε, ψ, φ, hcψ, hcφ, haψ, haφ, hhψ, hhφ, hφψ, hψφ⟩

private lemma isInterleaving_comp {T U S : FiniteMergeTree} {ε₁ ε₂ : ℝ}
    (h₁ : IsInterleaving T U ε₁) (h₂ : IsInterleaving U S ε₂) :
    IsInterleaving T S (ε₁ + ε₂) := by
  rcases h₁ with ⟨hε₁, φ₁, ψ₁, hcφ₁, hcψ₁, haφ₁, haψ₁, hhφ₁, hhψ₁, hψφ₁, hφψ₁⟩
  rcases h₂ with ⟨hε₂, φ₂, ψ₂, hcφ₂, hcψ₂, haφ₂, haψ₂, hhφ₂, hhψ₂, hψφ₂, hφψ₂⟩
  refine ⟨add_nonneg hε₁ hε₂, φ₂ ∘ φ₁, ψ₁ ∘ ψ₂,
    @Continuous.comp _ _ _ (rayTreeTopology T.mat T.coph) (rayTreeTopology U.mat U.coph)
      (rayTreeTopology S.mat S.coph) _ _ hcφ₂ hcφ₁,
    @Continuous.comp _ _ _ (rayTreeTopology S.mat S.coph) (rayTreeTopology U.mat U.coph)
      (rayTreeTopology T.mat T.coph) _ _ hcψ₁ hcψ₂,
    fun u u' h => haφ₂ _ _ (haφ₁ _ _ h), fun v v' h => haψ₁ _ _ (haψ₂ _ _ h),
    fun u => by simp only [Function.comp_apply, hhφ₂, hhφ₁]; ring,
    fun v => by simp only [Function.comp_apply, hhψ₁, hhψ₂]; ring, ?_, ?_⟩
  · intro u; simp only [Function.comp_apply, hψφ₂]
    rw [shift_comm_of_height_add haψ₁ hhψ₁ (2 * ε₂) (mul_nonneg zero_le_two hε₂), hψφ₁,
      treeShift_add]
    congr 1
    ring
  · intro v; simp only [Function.comp_apply, hφψ₁]
    rw [shift_comm_of_height_add haφ₂ hhφ₂ (2 * ε₁) (mul_nonneg zero_le_two hε₁), hφψ₂,
      treeShift_add]
    congr 1
    ring

private lemma isInterleaving_mono {T S : FiniteMergeTree} {ε ε' : ℝ}
    (h : IsInterleaving T S ε) (hle : ε ≤ ε') : IsInterleaving T S ε' := by
  rcases h with ⟨hε, φ, ψ, hcφ, hcψ, haφ, haψ, hhφ, hhψ, hψφ, hφψ⟩
  have hd : 0 ≤ ε' - ε := sub_nonneg.mpr hle
  have hε' : 0 ≤ ε' := le_trans hε hle
  refine ⟨hε', treeShift (ε' - ε) hd ∘ φ, treeShift (ε' - ε) hd ∘ ψ,
    @Continuous.comp _ _ _ (rayTreeTopology T.mat T.coph) (rayTreeTopology S.mat S.coph)
      (rayTreeTopology S.mat S.coph) _ _ (continuous_treeShift S.coph _ hd) hcφ,
    @Continuous.comp _ _ _ (rayTreeTopology S.mat S.coph) (rayTreeTopology T.mat T.coph)
      (rayTreeTopology T.mat T.coph) _ _ (continuous_treeShift T.coph _ hd) hcψ,
    fun u u' h => treeShift_mono _ hd (haφ _ _ h),
    fun v v' h => treeShift_mono _ hd (haψ _ _ h),
    fun u => by simp only [Function.comp_apply, treeHeight_shift, hhφ]; ring,
    fun v => by simp only [Function.comp_apply, treeHeight_shift, hhψ]; ring, ?_, ?_⟩
  · intro u; simp only [Function.comp_apply]
    rw [shift_comm_of_height_add haψ hhψ (ε' - ε) hd, hψφ, treeShift_add, treeShift_add]; congr 1
    ring
  · intro v; simp only [Function.comp_apply]
    rw [shift_comm_of_height_add haφ hhφ (ε' - ε) hd, hφψ, treeShift_add, treeShift_add]; congr 1
    ring

private lemma isInterleaving_of_leafMaps {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) {L : ℝ} (hL : EndpointCostLe M N σ τ L) :
    IsInterleaving (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) L := by
  have hdomφ : ∀ i, N (σ i) (σ i) ≤ M i i + L := fun i => by linarith [hL.2.1 i i]
  have hdomψ : ∀ j, M (τ j) (τ j) ≤ N j j + L := fun j => by linarith [hL.2.2.1 j j]
  have hrelφ : ∀ i i' t, M i i ≤ t → M i' i' ≤ t → M i i' ≤ t → N (σ i) (σ i') ≤ t + L :=
    fun i i' t _ _ h => by linarith [hL.2.1 i i']
  have hrelψ : ∀ j j' t, N j j ≤ t → N j' j' ≤ t → N j j' ≤ t → M (τ j) (τ j') ≤ t + L :=
    fun j j' t _ _ h => by linarith [hL.2.2.1 j j']
  let φ : RayTree M hM → RayTree N hN :=
    Quotient.map (fun p => ⟨(σ p.1.1, p.1.2 + L), le_trans (hdomφ p.1.1) (by linarith [p.2])⟩)
      (fun p q h => ⟨congrArg (· + L) h.1, hrelφ p.1.1 q.1.1 p.1.2 p.2 (h.1.symm ▸ q.2) h.2⟩)
  let ψ : RayTree N hN → RayTree M hM :=
    Quotient.map (fun p => ⟨(τ p.1.1, p.1.2 + L), le_trans (hdomψ p.1.1) (by linarith [p.2])⟩)
      (fun p q h => ⟨congrArg (· + L) h.1, hrelψ p.1.1 q.1.1 p.1.2 p.2 (h.1.symm ▸ q.2) h.2⟩)
  refine ⟨hL.1, φ, ψ, continuous_rayMap hM hN σ L hdomφ hrelφ,
    continuous_rayMap hN hM τ L hdomψ hrelψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u u'
    refine Quotient.inductionOn₂ u u' (fun p q h => ?_)
    have hpq : p.1.2 ≤ q.1.2 ∧ M p.1.1 q.1.1 ≤ q.1.2 := h
    change p.1.2 + L ≤ q.1.2 + L ∧ N (σ p.1.1) (σ q.1.1) ≤ q.1.2 + L
    exact ⟨by linarith [hpq.1], by linarith [hpq.2, hL.2.1 p.1.1 q.1.1]⟩
  · intro v v'
    refine Quotient.inductionOn₂ v v' (fun p q h => ?_)
    have hpq : p.1.2 ≤ q.1.2 ∧ N p.1.1 q.1.1 ≤ q.1.2 := h
    change p.1.2 + L ≤ q.1.2 + L ∧ M (τ p.1.1) (τ q.1.1) ≤ q.1.2 + L
    exact ⟨by linarith [hpq.1], by linarith [hpq.2, hL.2.2.1 p.1.1 q.1.1]⟩
  · exact fun u => Quotient.inductionOn u (fun _ => rfl)
  · exact fun v => Quotient.inductionOn v (fun _ => rfl)
  · intro u
    refine Quotient.inductionOn u (fun p => Quotient.sound ?_)
    refine ⟨by dsimp; ring, ?_⟩
    change M (τ (σ p.1.1)) p.1.1 ≤ p.1.2 + L + L
    have hm1 : M p.1.1 (τ (σ p.1.1)) ≤ M p.1.1 p.1.1 + 2 * L := by linarith [hL.2.2.2.1 p.1.1]
    have hp2 : M p.1.1 p.1.1 ≤ p.1.2 := p.2; rw [hM.1 (τ (σ p.1.1)) p.1.1]; linarith
  · intro v
    refine Quotient.inductionOn v (fun p => Quotient.sound ?_)
    refine ⟨by dsimp; ring, ?_⟩
    change N (σ (τ p.1.1)) p.1.1 ≤ p.1.2 + L + L
    have hn1 : N p.1.1 (σ (τ p.1.1)) ≤ N p.1.1 p.1.1 + 2 * L := by linarith [hL.2.2.2.2 p.1.1]
    have hp2 : N p.1.1 p.1.1 ≤ p.1.2 := p.2; rw [hN.1 (σ (τ p.1.1)) p.1.1]; linarith

private lemma exists_leafMaps_of_isInterleaving {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {L : ℝ}
    (h : IsInterleaving (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) L) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n), EndpointCostLe M N σ τ L := by
  rcases h with ⟨hL, φ, ψ, _, _, haφ, haψ, hhφ, hhψ, hψφ, hφψ⟩
  have hσ : ∀ i : Fin n, ∃ j : Fin m, treeAnc (labelPt N hN j) (φ (labelPt M hM i)) := by
    intro i
    obtain ⟨y, hy, hya⟩ := exists_leaf_below (φ (labelPt M hM i))
    obtain ⟨j, rfl⟩ := leaf_eq_labelPt hy; exact ⟨j, hya⟩
  have hτ : ∀ j : Fin m, ∃ i : Fin n, treeAnc (labelPt M hM i) (ψ (labelPt N hN j)) := by
    intro j
    obtain ⟨x, hx, hxa⟩ := exists_leaf_below (ψ (labelPt N hN j))
    obtain ⟨i, rfl⟩ := leaf_eq_labelPt hx; exact ⟨i, hxa⟩
  choose σ hσa using hσ
  choose τ hτa using hτ
  have hφeq : ∀ (i : Fin n) (t : ℝ) (ht : M i i ≤ t),
      ∃ hjt : N (σ i) (σ i) ≤ t + L, φ (rayMk M hM i t ht) = rayMk N hN (σ i) (t + L) hjt := by
    intro i t ht
    have hb : N (σ i) (σ i) ≤ M i i + L :=
      (treeAnc_height_le (hσa i)).trans (le_of_eq (hhφ (labelPt M hM i)))
    have hjt : N (σ i) (σ i) ≤ t + L := by linarith
    refine ⟨hjt, ?_⟩
    have hanc : treeAnc (labelPt N hN (σ i)) (φ (rayMk M hM i t ht)) :=
      treeAnc_trans (hσa i) (haφ _ _ ⟨ht, ht⟩)
    have hsh := treeAnc_shift_of_height (by linarith : 0 ≤ t + L - N (σ i) (σ i)) hanc
      ((hhφ (rayMk M hM i t ht)).trans (by change t + L = N (σ i) (σ i) + _; ring))
    rw [hsh]; exact Quotient.sound ⟨by dsimp; ring, by dsimp; linarith⟩
  have hψeq : ∀ (j : Fin m) (t : ℝ) (ht : N j j ≤ t),
      ∃ hit : M (τ j) (τ j) ≤ t + L, ψ (rayMk N hN j t ht) = rayMk M hM (τ j) (t + L) hit := by
    intro j t ht
    have hb : M (τ j) (τ j) ≤ N j j + L :=
      (treeAnc_height_le (hτa j)).trans (le_of_eq (hhψ (labelPt N hN j)))
    have hit : M (τ j) (τ j) ≤ t + L := by linarith
    refine ⟨hit, ?_⟩
    have hanc : treeAnc (labelPt M hM (τ j)) (ψ (rayMk N hN j t ht)) :=
      treeAnc_trans (hτa j) (haψ _ _ ⟨ht, ht⟩)
    have hsh := treeAnc_shift_of_height (by linarith : 0 ≤ t + L - M (τ j) (τ j)) hanc
      ((hhψ (rayMk N hN j t ht)).trans (by change t + L = M (τ j) (τ j) + _; ring))
    rw [hsh]; exact Quotient.sound ⟨by dsimp; ring, by dsimp; linarith⟩
  refine ⟨σ, τ, hL, ?_, ?_, ?_, ?_⟩
  · intro i i'
    have hi : M i i ≤ M i i' := coph_diag_le_left hM i i'
    have hi' : M i' i' ≤ M i i' := coph_diag_le_right hM i i'
    have hmk : rayMk M hM i (M i i') hi = rayMk M hM i' (M i i') hi' :=
      Quotient.sound ⟨rfl, le_rfl⟩
    obtain ⟨h1, e1⟩ := hφeq i (M i i') hi
    obtain ⟨h2, e2⟩ := hφeq i' (M i i') hi'
    have he : rayMk N hN (σ i) (M i i' + L) h1 = rayMk N hN (σ i') (M i i' + L) h2 := by
      rw [← e1, ← e2, hmk]
    linarith [((rayMk_eq_iff h1 h2).mp he).2]
  · intro j j'
    have hj : N j j ≤ N j j' := coph_diag_le_left hN j j'
    have hj' : N j' j' ≤ N j j' := coph_diag_le_right hN j j'
    have hmk : rayMk N hN j (N j j') hj = rayMk N hN j' (N j j') hj' :=
      Quotient.sound ⟨rfl, le_rfl⟩
    obtain ⟨h1, e1⟩ := hψeq j (N j j') hj
    obtain ⟨h2, e2⟩ := hψeq j' (N j j') hj'
    have he : rayMk M hM (τ j) (N j j' + L) h1 = rayMk M hM (τ j') (N j j' + L) h2 := by
      rw [← e1, ← e2, hmk]
    linarith [((rayMk_eq_iff h1 h2).mp he).2]
  · intro i
    obtain ⟨h1, e1⟩ := hφeq i (M i i) le_rfl
    obtain ⟨h2, e2⟩ := hψeq (σ i) (M i i + L) h1
    have h3 : M i i ≤ M i i + 2 * L := by linarith
    have he : rayMk M hM (τ (σ i)) (M i i + L + L) h2 = rayMk M hM i (M i i + 2 * L) h3 := by
      rw [← e2, ← e1]; exact hψφ (labelPt M hM i)
    have hle := ((rayMk_eq_iff h2 h3).mp he).2; rw [hM.1 (τ (σ i)) i] at hle; linarith
  · intro j
    obtain ⟨h1, e1⟩ := hψeq j (N j j) le_rfl
    obtain ⟨h2, e2⟩ := hφeq (τ j) (N j j + L) h1
    have h3 : N j j ≤ N j j + 2 * L := by linarith
    have he : rayMk N hN (σ (τ j)) (N j j + L + L) h2 = rayMk N hN j (N j j + 2 * L) h3 := by
      rw [← e2, ← e1]; exact hφψ (labelPt N hN j)
    have hle := ((rayMk_eq_iff h2 h3).mp he).2; rw [hN.1 (σ (τ j)) j] at hle; linarith

private lemma endpointCost_attained {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    EndpointCostLe M N σ τ (endpointCost M N σ τ) ∧
      (∀ L, EndpointCostLe M N σ τ L ↔ endpointCost M N σ τ ≤ L) := by
  let uR : Finset ℝ → Finset ℝ → Finset ℝ :=
    @Union.union (Finset ℝ) (@Finset.instUnion ℝ (Classical.decEq ℝ))
  let imR : ∀ {α : Type}, (α → ℝ) → Finset α → Finset ℝ :=
    fun f s => @Finset.image _ ℝ (Classical.decEq ℝ) f s
  have hmu : ∀ a b : Finset ℝ, ∀ x : ℝ, x ∈ uR a b ↔ x ∈ a ∨ x ∈ b :=
    fun a b x => @Finset.mem_union ℝ (Classical.decEq ℝ) a b x
  have hmi : ∀ {α : Type} (f : α → ℝ) (s : Finset α) (x : ℝ),
      x ∈ imR f s ↔ ∃ y ∈ s, f y = x :=
    fun f s x => @Finset.mem_image _ ℝ (Classical.decEq ℝ) f s x
  let S : Finset ℝ :=
    uR {0} (uR (imR (fun p : Fin n × Fin n => N (σ p.1) (σ p.2) - M p.1 p.2) Finset.univ)
      (uR (imR (fun p : Fin m × Fin m => M (τ p.1) (τ p.2) - N p.1 p.2) Finset.univ)
        (uR (imR (fun i : Fin n => (M i (τ (σ i)) - M i i) / 2) Finset.univ)
          (imR (fun j : Fin m => (N j (σ (τ j)) - N j j) / 2) Finset.univ))))
  have hne : S.Nonempty := ⟨0, by simp only [S, hmu, Finset.mem_singleton, true_or]⟩
  let E := S.max' hne
  have hmem : ∀ L, EndpointCostLe M N σ τ L ↔ E ≤ L := by
    intro L; constructor
    · intro hL
      refine Finset.max'_le S hne L (fun x hx => ?_)
      simp only [S, hmu, Finset.mem_singleton, hmi, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨⟨i, i'⟩, rfl⟩ | ⟨⟨j, j'⟩, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hL.1
      · exact hL.2.1 i i'
      · exact hL.2.2.1 j j'
      · linarith [hL.2.2.2.1 i]
      · linarith [hL.2.2.2.2 j]
    · intro hEL
      have hle : ∀ x ∈ S, x ≤ L := fun x hx => le_trans (Finset.le_max' S x hx) hEL
      refine ⟨hle 0 (by simp only [S, hmu, Finset.mem_singleton, true_or]),
        fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
      · exact hle _ (by
          simp only [S, hmu, hmi, Finset.mem_univ, true_and]
          exact Or.inr (Or.inl ⟨(i, i'), rfl⟩))
      · exact hle _ (by
          simp only [S, hmu, hmi, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inl ⟨(j, j'), rfl⟩)))
      · have := hle ((M i (τ (σ i)) - M i i) / 2) (by
          simp only [S, hmu, hmi, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
        linarith
      · have := hle ((N j (σ (τ j)) - N j j) / 2) (by
          simp only [S, hmu, hmi, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))
        linarith
  have heq : endpointCost M N σ τ = E := by
    unfold endpointCost
    apply le_antisymm
    · exact csInf_le ⟨0, fun L hL => hL.1⟩ ((hmem E).mpr le_rfl)
    · exact le_csInf ⟨E, (hmem E).mpr le_rfl⟩ (fun L hL => (hmem L).mp hL)
  rw [heq]; exact ⟨(hmem E).mpr le_rfl, hmem⟩

private lemma endpointCost_le_iff {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ} :
    endpointCost M N σ τ ≤ L ↔ EndpointCostLe M N σ τ L :=
  ((endpointCost_attained M N σ τ).2 L).symm

private lemma endpointCost_self {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    EndpointCostLe M N σ τ (endpointCost M N σ τ) :=
  (endpointCost_attained M N σ τ).1

private lemma endpointCost_nonneg {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) : 0 ≤ endpointCost M N σ τ :=
  (endpointCost_self M N σ τ).1

private lemma nonempty_leafMaps {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty ((Fin n → Fin m) × (Fin m → Fin n)) :=
  ⟨(fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)⟩

private lemma interleaving_nonempty (T S : FiniteMergeTree) :
    {ε : ℝ | IsInterleaving T S ε}.Nonempty := by
  obtain ⟨⟨σ, τ⟩⟩ := nonempty_leafMaps T.pos S.pos
  exact ⟨endpointCost T.mat S.mat σ τ,
    isInterleaving_of_leafMaps T.pos S.pos T.coph S.coph σ τ
      (endpointCost_self T.mat S.mat σ τ)⟩

private lemma interleaving_bddBelow (T S : FiniteMergeTree) :
    BddBelow {ε : ℝ | IsInterleaving T S ε} :=
  ⟨0, fun _ h => h.1⟩

private lemma interleavingDist_attained (T S : FiniteMergeTree) :
    ∃ (σ : Fin T.numLabels → Fin S.numLabels) (τ : Fin S.numLabels → Fin T.numLabels),
      interleavingDist T S = endpointCost T.mat S.mat σ τ ∧
        IsInterleaving T S (interleavingDist T S) ∧
        ∀ σ' τ', interleavingDist T S ≤ endpointCost T.mat S.mat σ' τ' := by
  have hne : Nonempty ((Fin T.numLabels → Fin S.numLabels) × (Fin S.numLabels → Fin T.numLabels)) :=
    nonempty_leafMaps T.pos S.pos
  obtain ⟨⟨σ, τ⟩, _, hmin⟩ :=
    (Finset.univ : Finset ((Fin T.numLabels → Fin S.numLabels) ×
      (Fin S.numLabels → Fin T.numLabels))).exists_min_image
      (fun p => endpointCost T.mat S.mat p.1 p.2) (@Finset.univ_nonempty _ _ hne)
  have hI : IsInterleaving T S (endpointCost T.mat S.mat σ τ) :=
    isInterleaving_of_leafMaps T.pos S.pos T.coph S.coph σ τ (endpointCost_self _ _ σ τ)
  have heq : interleavingDist T S = endpointCost T.mat S.mat σ τ := by
    apply le_antisymm
    · exact csInf_le (interleaving_bddBelow T S) hI
    · refine le_csInf (interleaving_nonempty T S) (fun ε hε => ?_)
      obtain ⟨σ', τ', hL⟩ := exists_leafMaps_of_isInterleaving T.pos S.pos T.coph S.coph hε
      exact le_trans (hmin (σ', τ') (Finset.mem_univ _)) (endpointCost_le_iff.mpr hL)
  refine ⟨σ, τ, heq, heq ▸ hI, fun σ' τ' => ?_⟩
  rw [heq]; exact hmin (σ', τ') (Finset.mem_univ _)

private lemma interleavingDist_le_iff (T S : FiniteMergeTree) (L : ℝ) :
    interleavingDist T S ≤ L ↔ IsInterleaving T S L := by
  obtain ⟨_, _, _, hI, _⟩ := interleavingDist_attained T S
  exact ⟨fun h => isInterleaving_mono hI h, fun h => csInf_le (interleaving_bddBelow T S) h⟩

private lemma interleavingDist_nonneg (T S : FiniteMergeTree) : 0 ≤ interleavingDist T S :=
  ((interleavingDist_attained T S).choose_spec.choose_spec.2.1).1

private lemma interleavingDist_self (T : FiniteMergeTree) : interleavingDist T T = 0 :=
  le_antisymm (csInf_le (interleaving_bddBelow T T) (isInterleaving_refl T))
    (interleavingDist_nonneg T T)

private lemma interleavingDist_symm (T S : FiniteMergeTree) :
    interleavingDist T S = interleavingDist S T := by
  apply le_antisymm
  · rw [interleavingDist_le_iff]
    exact isInterleaving_symm ((interleavingDist_le_iff S T _).mp le_rfl)
  · rw [interleavingDist_le_iff]
    exact isInterleaving_symm ((interleavingDist_le_iff T S _).mp le_rfl)

private lemma interleavingDist_triangle (T U S : FiniteMergeTree) :
    interleavingDist T S ≤ interleavingDist T U + interleavingDist U S := by
  rw [interleavingDist_le_iff]
  exact isInterleaving_comp ((interleavingDist_le_iff T U _).mp le_rfl)
    ((interleavingDist_le_iff U S _).mp le_rfl)

private lemma labelled_stability {n : ℕ} (hn : 1 ≤ n) {H H' : Fin n → Fin n → ℝ}
    (hH : IsCophenetic H) (hH' : IsCophenetic H') {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ u v : Fin n, |H u v - H' u v| ≤ ε) :
    interleavingDist (treeOfMatrix hn H hH) (treeOfMatrix hn H' hH') ≤ ε := by
  rw [interleavingDist_le_iff]
  refine isInterleaving_of_leafMaps hn hn hH hH' id id ⟨hε, ?_, ?_, ?_, ?_⟩
  · intro u v; dsimp only [id]; linarith [(abs_le.mp (hdiff u v)).1]
  · intro u v; dsimp only [id]; linarith [(abs_le.mp (hdiff u v)).2]
  · intro u; dsimp only [id]; linarith
  · intro u; dsimp only [id]; linarith

private lemma fullRadiusSurgery_anchored {n m : ℕ} {M : Fin n → Fin n → ℝ}
    {N : Fin m → Fin m → ℝ} {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L) (i₀ : Fin n) :
    fullRadiusSurgery M N σ τ L i₀ (σ i₀) = i₀ := by
  unfold fullRadiusSurgery
  have h : N (σ i₀) (σ i₀) ≤ M i₀ i₀ + L := by linarith [hL.2.1 i₀ i₀]
  exact if_pos h

private lemma fullRadiusSurgery_cost {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    {L : ℝ} (hL : EndpointCostLe M N σ τ L) {i₀ : Fin n} (hi₀ : IsLowestLeaf M i₀) :
    EndpointCostLe M N σ (fullRadiusSurgery M N σ τ L i₀) L := by
  let τ' := fullRadiusSurgery M N σ τ L i₀
  have hτ' : ∀ j, τ' j = @ite _ (N j (σ i₀) ≤ M i₀ i₀ + L) (Classical.propDecidable _) i₀ (τ j) :=
    fun _ => rfl
  change EndpointCostLe M N σ τ' L
  refine ⟨hL.1, hL.2.1, ?_, ?_, ?_⟩
  · intro j j'
    by_cases hj : N j (σ i₀) ≤ M i₀ i₀ + L
    · have htj : τ' j = i₀ := by rw [hτ' _]; exact if_pos hj
      by_cases hj' : N j' (σ i₀) ≤ M i₀ i₀ + L
      · have htj' : τ' j' = i₀ := by rw [hτ' _]; exact if_pos hj'
        rw [htj, htj']
        have h1 : M i₀ i₀ ≤ M (τ j) (τ j) := hi₀ (τ j)
        have h2 : M (τ j) (τ j) - N j j ≤ L := hL.2.2.1 j j
        have h3 : N j j ≤ N j j' := coph_diag_le_left hN j j'; linarith
      · have htj' : τ' j' = τ j' := by rw [hτ' _]; exact if_neg hj'
        rw [htj, htj']
        have hlt : N j (σ i₀) < N j' (σ i₀) := lt_of_le_of_lt hj (lt_of_not_ge hj')
        have hnj : N j j' = N j' (σ i₀) := by
          have := coph_ultra_eq hN hlt; exact this
        have hgt : M i₀ i₀ + L < N j j' := by linarith
        have hcl : M i₀ (τ j') ≤ max (M i₀ (τ (σ i₀))) (M (τ (σ i₀)) (τ j')) :=
          hM.2.2 i₀ (τ j') (τ (σ i₀))
        rcases le_max_iff.mp hcl with hc1 | hc2
        · linarith [hL.2.2.2.1 i₀]
        · have hrev := hL.2.2.1 (σ i₀) j'; rw [hN.1 (σ i₀) j', hN.1 j' (σ i₀)] at hrev
          have hnj2 : N (σ i₀) j' = N j j' := by rw [hN.1 (σ i₀) j', hnj]
          linarith
    · have htj : τ' j = τ j := by rw [hτ' _]; exact if_neg hj
      by_cases hj' : N j' (σ i₀) ≤ M i₀ i₀ + L
      · have htj' : τ' j' = i₀ := by rw [hτ' _]; exact if_pos hj'
        rw [htj, htj', hM.1 (τ j) i₀, hN.1 j j']
        have hlt : N j' (σ i₀) < N j (σ i₀) := lt_of_le_of_lt hj' (lt_of_not_ge hj)
        have hnj : N j' j = N j (σ i₀) := coph_ultra_eq hN hlt
        have hgt : M i₀ i₀ + L < N j' j := by linarith
        rcases le_max_iff.mp (hM.2.2 i₀ (τ j) (τ (σ i₀))) with hc1 | hc2
        · linarith [hL.2.2.2.1 i₀]
        · have hrev := hL.2.2.1 (σ i₀) j; rw [hN.1 (σ i₀) j, ← hnj] at hrev; linarith
      · have htj' : τ' j' = τ j' := by rw [hτ' _]; exact if_neg hj'
        rw [htj, htj']; exact hL.2.2.1 j j'
  · intro i
    by_cases hs : N (σ i) (σ i₀) ≤ M i₀ i₀ + L
    · have hts : τ' (σ i) = i₀ := by rw [hτ' _]; exact if_pos hs
      rw [hts]
      have hch := coph_chain4 hM i (τ (σ i)) (τ (σ i₀)) i₀
      have h1 : M i (τ (σ i)) ≤ M i i + 2 * L := by linarith [hL.2.2.2.1 i]
      have h2 : M (τ (σ i)) (τ (σ i₀)) ≤ M i₀ i₀ + 2 * L := by linarith [hL.2.2.1 (σ i) (σ i₀)]
      have h3 : M (τ (σ i₀)) i₀ ≤ M i₀ i₀ + 2 * L := by
        rw [hM.1 (τ (σ i₀)) i₀]; linarith [hL.2.2.2.1 i₀]
      have h0 : M i₀ i₀ ≤ M i i := hi₀ i
      have hub : M i i₀ ≤ M i i + 2 * L :=
        le_trans hch (max_le h1 (max_le (by linarith) (by linarith)))
      linarith
    · have hts : τ' (σ i) = τ (σ i) := by rw [hτ' _]; exact if_neg hs
      rw [hts]; exact hL.2.2.2.1 i
  · intro j
    by_cases hj : N j (σ i₀) ≤ M i₀ i₀ + L
    · have htj : τ' j = i₀ := by rw [hτ' _]; exact if_pos hj
      rw [htj]
      have h1 : M i₀ i₀ ≤ M (τ j) (τ j) := hi₀ (τ j)
      have h2 : M (τ j) (τ j) - N j j ≤ L := hL.2.2.1 j j; linarith
    · have htj : τ' j = τ j := by rw [hτ' _]; exact if_neg hj
      rw [htj]; exact hL.2.2.2.2 j

/-- The interleaving distance `d_I` is a finite pseudometric on finite merge trees that vanishes
precisely on isomorphic trees, coincides with the attained minimum `min_{σ, τ} E(σ, τ)` over all
`m^n n^m` leaf-map pairs, and equals the anchored minimum `min {E(σ, τ) : τ(σ(i₀)) = i₀}` for any
globally lowest leaf `i₀` of `M`. -/
theorem interleavingDist_eq_min_endpointCost {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N) :
    let T := treeOfMatrix hn M hM
    let S := treeOfMatrix hm N hN
    (0 ≤ interleavingDist T S ∧ interleavingDist T S = interleavingDist S T ∧
      ∀ U : FiniteMergeTree,
        interleavingDist T S ≤ interleavingDist T U + interleavingDist U S) ∧
    (interleavingDist T S = 0 ↔ IsMergeTreeIso T S) ∧
    (∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      interleavingDist T S = endpointCost M N σ τ ∧
      ∀ σ' τ', interleavingDist T S ≤ endpointCost M N σ' τ') ∧
    (∀ i₀ : Fin n, IsLowestLeaf M i₀ → ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
        τ (σ i₀) = i₀ ∧ interleavingDist T S = endpointCost M N σ τ) := by
  intro T S
  refine ⟨⟨interleavingDist_nonneg T S, interleavingDist_symm T S,
    fun U => interleavingDist_triangle T U S⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h0
      have hI : IsInterleaving T S 0 := (interleavingDist_le_iff T S 0).mp (le_of_eq h0)
      rcases hI with ⟨_, φ, ψ, hcφ, hcψ, haφ, haψ, hhφ, hhψ, hψφ, hφψ⟩
      have hli : ∀ u, ψ (φ u) = u := fun u => by
        rw [hψφ]
        simpa [mul_zero] using treeShift_zero u
      have hri : ∀ v, φ (ψ v) = v := fun v => by
        rw [hφψ]
        simpa [mul_zero] using treeShift_zero v
      refine ⟨φ, ψ, hcφ, hcψ, fun u u' => ⟨haφ u u', fun h => ?_⟩,
        fun u => by simpa using hhφ u, hli, hri⟩
      have := haψ _ _ h; rwa [hli u, hli u'] at this
    · rintro ⟨φ, ψ, hcφ, hcψ, haφ, hhφ, hli, hri⟩
      apply le_antisymm _ (interleavingDist_nonneg T S)
      rw [interleavingDist_le_iff]
      refine ⟨le_rfl, φ, ψ, hcφ, hcψ, fun u u' => (haφ u u').mp, ?_,
        fun u => (hhφ u).trans (add_zero _).symm, ?_, ?_, ?_⟩
      · intro v v' h
        apply (haφ (ψ v) (ψ v')).mpr
        rwa [hri v, hri v']
      · intro v
        have := hhφ (ψ v); rw [hri v] at this; linarith
      · intro u
        simpa [mul_zero, hli u] using (treeShift_zero u).symm
      · intro v
        simpa [mul_zero, hri v] using (treeShift_zero v).symm
  · obtain ⟨σ, τ, heq, _, hmin⟩ := interleavingDist_attained T S
    exact ⟨σ, τ, heq, hmin⟩
  · intro i₀ hi₀
    obtain ⟨σ, τ, heq, _, hmin⟩ := interleavingDist_attained T S
    have hL : EndpointCostLe M N σ τ (interleavingDist T S) := heq ▸ endpointCost_self M N σ τ
    let τ' := fullRadiusSurgery M N σ τ (interleavingDist T S) i₀
    refine ⟨σ, τ', fullRadiusSurgery_anchored hL i₀, le_antisymm (hmin σ τ') ?_⟩
    exact endpointCost_le_iff.mpr (fullRadiusSurgery_cost hM hN hL hi₀)

private def projLeft {n m : ℕ} (τ : Fin m → Fin n) : Fin n ⊕ Fin m → Fin n
  | Sum.inl i => i
  | Sum.inr j => τ j

private def projRight {n m : ℕ} (σ : Fin n → Fin m) : Fin n ⊕ Fin m → Fin m
  | Sum.inl i => σ i
  | Sum.inr j => j

private def diagLeft {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (L : ℝ) :
    Fin n ⊕ Fin m → ℝ
  | Sum.inl i => M i i
  | Sum.inr j => N j j + L

private def diagRight {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (L : ℝ) :
    Fin n ⊕ Fin m → ℝ
  | Sum.inl i => M i i + L
  | Sum.inr j => N j j

private def diagMaxPath {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (L t : ℝ) :
    Fin n ⊕ Fin m → ℝ
  | Sum.inl i => M i i + t
  | Sum.inr j => N j j + (L - t)

private lemma pairedLeft_eq {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (τ : Fin m → Fin n) (L : ℝ) (u v : Fin n ⊕ Fin m) :
    pairedLeft M N τ L u v =
      max (M (projLeft τ u) (projLeft τ v)) (max (diagLeft M N L u) (diagLeft M N L v)) := by
  cases u <;> cases v <;> simp only [pairedLeft, projLeft, diagLeft]
  · exact (max_eq_left (hM.2.1 _ _)).symm
  · rename_i i j
    have h1 : M i i ≤ M i (τ j) := coph_diag_le_left hM i (τ j)
    rcases le_total (M i (τ j)) (N j j + L) with h | h
    · rw [max_eq_right h, max_eq_right (le_trans h1 h), max_eq_right h]
    · rw [max_eq_left h, max_eq_left (max_le h1 h)]
  · rename_i j i
    rw [hM.1 (τ j) i]
    have h1 : M i i ≤ M i (τ j) := coph_diag_le_left hM i (τ j)
    rcases le_total (M i (τ j)) (N j j + L) with h | h
    · rw [max_eq_right h, max_eq_left (le_trans h1 h), max_eq_right h]
    · rw [max_eq_left h, max_eq_left (max_le h h1)]

private lemma pairedRight_eq {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hN : IsCophenetic N) (σ : Fin n → Fin m) (L : ℝ) (u v : Fin n ⊕ Fin m) :
    pairedRight M N σ L u v =
      max (N (projRight σ u) (projRight σ v)) (max (diagRight M N L u) (diagRight M N L v)) := by
  cases u <;> cases v <;> simp only [pairedRight, projRight, diagRight]
  · rename_i i j
    have h1 : N j j ≤ N (σ i) j := coph_diag_le_right hN (σ i) j
    rcases le_total (N (σ i) j) (M i i + L) with h | h
    · rw [max_eq_right h, max_eq_left (le_trans h1 h), max_eq_right h]
    · rw [max_eq_left h, max_eq_left (max_le h h1)]
  · rename_i j i
    rw [hN.1 j (σ i)]
    have h1 : N j j ≤ N (σ i) j := coph_diag_le_right hN (σ i) j
    rcases le_total (N (σ i) j) (M i i + L) with h | h
    · rw [max_eq_right h, max_eq_right (le_trans h1 h), max_eq_right h]
    · rw [max_eq_left h, max_eq_left (max_le h1 h)]
  · exact (max_eq_left (hN.2.1 _ _)).symm

private lemma pairedLeft_diag {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ} (hL : EndpointCostLe M N σ τ L)
    (u : Fin n ⊕ Fin m) : pairedLeft M N τ L u u = diagLeft M N L u := by
  cases u with
  | inl i => rfl
  | inr j =>
    simp only [pairedLeft, diagLeft, max_self]; exact max_eq_right (by linarith [hL.2.2.1 j j])

private lemma pairedRight_diag {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ} (hL : EndpointCostLe M N σ τ L)
    (u : Fin n ⊕ Fin m) : pairedRight M N σ L u u = diagRight M N L u := by
  cases u with
  | inl i =>
    simp only [pairedRight, diagRight, max_self]; exact max_eq_right (by linarith [hL.2.1 i i])
  | inr j => rfl

private lemma pairedLeft_coph {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L) : IsCophenetic (pairedLeft M N τ L) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v w => ?_⟩
  · rw [pairedLeft_eq hM, pairedLeft_eq hM, hM.1 (projLeft τ u) (projLeft τ v),
      max_comm (diagLeft M N L u)]
  · rw [pairedLeft_diag hL u, pairedLeft_diag hL v, pairedLeft_eq hM]; exact le_max_right _ _
  · simp only [pairedLeft_eq hM]
    refine max_le ?_ (max_le ?_ ?_)
    · rcases le_max_iff.mp (hM.2.2 (projLeft τ u) (projLeft τ v) (projLeft τ w)) with h | h
      · exact le_max_of_le_left (le_trans h (le_max_left _ _))
      · exact le_max_of_le_right (le_trans h (le_max_left _ _))
    · exact le_max_of_le_left (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_max_of_le_right (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma pairedRight_coph {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L) : IsCophenetic (pairedRight M N σ L) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v w => ?_⟩
  · rw [pairedRight_eq hN, pairedRight_eq hN, hN.1 (projRight σ u) (projRight σ v),
      max_comm (diagRight M N L u)]
  · rw [pairedRight_diag hL u, pairedRight_diag hL v, pairedRight_eq hN]; exact le_max_right _ _
  · simp only [pairedRight_eq hN]
    refine max_le ?_ (max_le ?_ ?_)
    · rcases le_max_iff.mp (hN.2.2 (projRight σ u) (projRight σ v) (projRight σ w)) with h | h
      · exact le_max_of_le_left (le_trans h (le_max_left _ _))
      · exact le_max_of_le_right (le_trans h (le_max_left _ _))
    · exact le_max_of_le_left (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_max_of_le_right (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma maxPathMat_coph {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    {L : ℝ} (hL : EndpointCostLe M N σ τ L) (t : ℝ) :
    IsCophenetic (maxPathMat M N σ τ L t) := by
  have h1 : IsCophenetic (fun u v => pairedLeft M N τ L u v + (-t)) :=
    coph_add_const (pairedLeft_coph hM hL) (-t)
  have h2 : IsCophenetic (fun u v => pairedRight M N σ L u v + (-L + t)) :=
    coph_add_const (pairedRight_coph hN hL) (-L + t)
  have h3 := coph_max h1 h2
  have heq : maxPathMat M N σ τ L t =
      fun u v => max (pairedLeft M N τ L u v + (-t)) (pairedRight M N σ L u v + (-L + t)) := by
    funext u v; unfold maxPathMat; congr 1; ring
  rwa [heq]

private lemma maxPathMat_diag {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L t : ℝ} (hL : EndpointCostLe M N σ τ L)
    (ht : t ∈ Set.Icc (0 : ℝ) L) (u : Fin n ⊕ Fin m) :
    maxPathMat M N σ τ L t u u = diagMaxPath M N L t u := by
  unfold maxPathMat; rw [pairedLeft_diag hL u, pairedRight_diag hL u]
  cases u with
  | inl i =>
    simp only [diagLeft, diagRight, diagMaxPath]; rw [show M i i + L - L + t = M i i + t by ring]
    exact max_eq_right (by linarith [ht.1])
  | inr j =>
    simp only [diagLeft, diagRight, diagMaxPath]
    rw [show N j j + L - t = N j j + (L - t) by ring]; exact max_eq_left (by linarith [ht.2])

private lemma maxPathMat_closed {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) (σ : Fin n → Fin m) (τ : Fin m → Fin n)
    {L t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L) (u v : Fin n ⊕ Fin m) :
    maxPathMat M N σ τ L t u v =
      max (max (diagMaxPath M N L t u) (diagMaxPath M N L t v))
        (max (M (projLeft τ u) (projLeft τ v) - t)
          (N (projRight σ u) (projRight σ v) - (L - t))) := by
  unfold maxPathMat; rw [pairedLeft_eq hM, pairedRight_eq hN]
  have hsub : ∀ a b c : ℝ, max a b - c = max (a - c) (b - c) := fun a b c => by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hadd : ∀ a b c : ℝ, max a b + c = max (a + c) (b + c) := fun a b c => by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hdu : max (diagLeft M N L u - t) (diagRight M N L u - L + t) = diagMaxPath M N L t u := by
    cases u with
    | inl i =>
      simp only [diagLeft, diagRight, diagMaxPath]
      convert max_eq_right (by linarith [ht.1] : M i i - t ≤ M i i + L - L + t) using 1
      ring
    | inr j =>
      simp only [diagLeft, diagRight, diagMaxPath]
      convert max_eq_left (by linarith [ht.2] : N j j - L + t ≤ N j j + L - t) using 1
      ring
  have hdv : max (diagLeft M N L v - t) (diagRight M N L v - L + t) = diagMaxPath M N L t v := by
    cases v with
    | inl i =>
      simp only [diagLeft, diagRight, diagMaxPath]
      convert max_eq_right (by linarith [ht.1] : M i i - t ≤ M i i + L - L + t) using 1
      ring
    | inr j =>
      simp only [diagLeft, diagRight, diagMaxPath]
      convert max_eq_left (by linarith [ht.2] : N j j - L + t ≤ N j j + L - t) using 1
      ring
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [hsub, hsub]
      refine max_le (le_max_of_le_right (le_max_left _ _)) (max_le ?_ ?_)
      · exact le_max_of_le_left (le_trans (by rw [← hdu]; exact le_max_left _ _) (le_max_left _ _))
      · exact le_max_of_le_left (le_trans (by rw [← hdv]; exact le_max_left _ _) (le_max_right _ _))
    · rw [hsub, hadd, hsub, hadd]
      refine max_le ?_ (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (by linarith))
      · exact le_max_of_le_left (le_trans (by rw [← hdu]; exact le_max_right _ _) (le_max_left _ _))
      · exact le_max_of_le_left
          (le_trans (by rw [← hdv]; exact le_max_right _ _) (le_max_right _ _))
  · have hl1 : M (projLeft τ u) (projLeft τ v) ≤
        max (M (projLeft τ u) (projLeft τ v)) (max (diagLeft M N L u) (diagLeft M N L v)) :=
      le_max_left _ _
    have hl2 : diagLeft M N L u ≤
        max (M (projLeft τ u) (projLeft τ v)) (max (diagLeft M N L u) (diagLeft M N L v)) :=
      le_max_of_le_right (le_max_left _ _)
    have hl3 : diagLeft M N L v ≤
        max (M (projLeft τ u) (projLeft τ v)) (max (diagLeft M N L u) (diagLeft M N L v)) :=
      le_max_of_le_right (le_max_right _ _)
    have hr1 : N (projRight σ u) (projRight σ v) ≤
        max (N (projRight σ u) (projRight σ v)) (max (diagRight M N L u) (diagRight M N L v)) :=
      le_max_left _ _
    have hr2 : diagRight M N L u ≤
        max (N (projRight σ u) (projRight σ v)) (max (diagRight M N L u) (diagRight M N L v)) :=
      le_max_of_le_right (le_max_left _ _)
    have hr3 : diagRight M N L v ≤
        max (N (projRight σ u) (projRight σ v)) (max (diagRight M N L u) (diagRight M N L v)) :=
      le_max_of_le_right (le_max_right _ _)
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · rw [← hdu]
      exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_right (by linarith))
    · rw [← hdv]
      exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_right (by linarith))
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

private lemma maxPathMat_zero {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    {L : ℝ} (hL : EndpointCostLe M N σ τ L) (u v : Fin n ⊕ Fin m) :
    maxPathMat M N σ τ L 0 u v = pairedLeft M N τ L u v := by
  unfold maxPathMat; simp only [sub_zero, add_zero]
  refine max_eq_left ?_
  cases u <;> cases v <;> simp only [pairedLeft, pairedRight]
  · rename_i i i'
    have hsub : max (N (σ i) (σ i')) (max (M i i + L) (M i' i' + L)) - L ≤ M i i' := by
      refine sub_le_iff_le_add.mpr (max_le (by linarith [hL.2.1 i i']) (max_le ?_ ?_))
      · linarith [coph_diag_le_left hM i i']
      · linarith [coph_diag_le_right hM i i']
    exact hsub
  · rename_i i j
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · rcases le_max_iff.mp (hN.2.2 (σ i) j (σ (τ j))) with h1 | h2
      · linarith [hL.2.1 i (τ j), le_max_left (M i (τ j)) (N j j + L)]
      · rw [hN.1 (σ (τ j)) j] at h2; linarith [hL.2.2.2.2 j, le_max_right (M i (τ j)) (N j j + L)]
    · linarith [coph_diag_le_left hM i (τ j), le_max_left (M i (τ j)) (N j j + L)]
  · rename_i j i
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · rcases le_max_iff.mp (hN.2.2 (σ i) j (σ (τ j))) with h1 | h2
      · linarith [hL.2.1 i (τ j), le_max_left (M i (τ j)) (N j j + L)]
      · rw [hN.1 (σ (τ j)) j] at h2; linarith [hL.2.2.2.2 j, le_max_right (M i (τ j)) (N j j + L)]
    · linarith [coph_diag_le_left hM i (τ j), le_max_left (M i (τ j)) (N j j + L)]
  · rename_i j j'
    have hch := coph_chain4 hN j (σ (τ j)) (σ (τ j')) j'
    have h1 : N j (σ (τ j)) ≤ N j j + 2 * L := by linarith [hL.2.2.2.2 j]
    have h2 : N (σ (τ j)) (σ (τ j')) ≤ M (τ j) (τ j') + L := by linarith [hL.2.1 (τ j) (τ j')]
    have h3 : N (σ (τ j')) j' ≤ N j' j' + 2 * L := by
      rw [hN.1 (σ (τ j')) j']; linarith [hL.2.2.2.2 j']
    rcases le_max_iff.mp hch with ha | hb
    · exact le_trans (by linarith) (le_max_of_le_right (le_max_left _ _))
    · rcases le_max_iff.mp hb with hb1 | hb2
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_of_le_right (le_max_right _ _))

private lemma maxPathMat_end {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    {L : ℝ} (hL : EndpointCostLe M N σ τ L) (u v : Fin n ⊕ Fin m) :
    maxPathMat M N σ τ L L u v = pairedRight M N σ L u v := by
  unfold maxPathMat
  have hcancel : ∀ x : ℝ, x - L + L = x := fun x => by ring
  rw [hcancel]
  refine max_eq_right ?_
  cases u <;> cases v <;> simp only [pairedLeft, pairedRight]
  · rename_i i i'
    have hch := coph_chain4 hM i (τ (σ i)) (τ (σ i')) i'
    have h1 : M i (τ (σ i)) ≤ M i i + 2 * L := by linarith [hL.2.2.2.1 i]
    have h2 : M (τ (σ i)) (τ (σ i')) ≤ N (σ i) (σ i') + L := by linarith [hL.2.2.1 (σ i) (σ i')]
    have h3 : M (τ (σ i')) i' ≤ M i' i' + 2 * L := by
      rw [hM.1 (τ (σ i')) i']; linarith [hL.2.2.2.1 i']
    rcases le_max_iff.mp hch with ha | hb
    · exact le_trans (by linarith) (le_max_of_le_right (le_max_left _ _))
    · rcases le_max_iff.mp hb with hb1 | hb2
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_of_le_right (le_max_right _ _))
  · rename_i i j
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · rcases le_max_iff.mp (hM.2.2 i (τ j) (τ (σ i))) with h1 | h2
      · linarith [hL.2.2.2.1 i, le_max_right (N (σ i) j) (M i i + L)]
      · linarith [hL.2.2.1 (σ i) j, le_max_left (N (σ i) j) (M i i + L)]
    · linarith [coph_diag_le_right hN (σ i) j, le_max_left (N (σ i) j) (M i i + L)]
  · rename_i j i
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · rcases le_max_iff.mp (hM.2.2 i (τ j) (τ (σ i))) with h1 | h2
      · linarith [hL.2.2.2.1 i, le_max_right (N (σ i) j) (M i i + L)]
      · linarith [hL.2.2.1 (σ i) j, le_max_left (N (σ i) j) (M i i + L)]
    · linarith [coph_diag_le_right hN (σ i) j, le_max_left (N (σ i) j) (M i i + L)]
  · rename_i j j'
    refine sub_le_iff_le_add.mpr (max_le (by linarith [hL.2.2.1 j j']) (max_le ?_ ?_))
    · linarith [coph_diag_le_left hN j j']
    · linarith [coph_diag_le_right hN j j']

private lemma maxPathMat_lip {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L t₁ t₂ : ℝ) (u v : Fin n ⊕ Fin m) :
    |maxPathMat M N σ τ L t₁ u v - maxPathMat M N σ τ L t₂ u v| ≤ |t₁ - t₂| := by
  unfold maxPathMat
  have ha := abs_le.mp (le_rfl : |t₁ - t₂| ≤ |t₁ - t₂|)
  have h1a := le_max_left (pairedLeft M N τ L u v - t₁) (pairedRight M N σ L u v - L + t₁)
  have h1b := le_max_right (pairedLeft M N τ L u v - t₁) (pairedRight M N σ L u v - L + t₁)
  have h2a := le_max_left (pairedLeft M N τ L u v - t₂) (pairedRight M N σ L u v - L + t₂)
  have h2b := le_max_right (pairedLeft M N τ L u v - t₂) (pairedRight M N σ L u v - L + t₂)
  have hle1 : max (pairedLeft M N τ L u v - t₂) (pairedRight M N σ L u v - L + t₂) ≤
      max (pairedLeft M N τ L u v - t₁) (pairedRight M N σ L u v - L + t₁) + |t₁ - t₂| :=
    max_le (by linarith) (by linarith)
  have hle2 : max (pairedLeft M N τ L u v - t₁) (pairedRight M N σ L u v - L + t₁) ≤
      max (pairedLeft M N τ L u v - t₂) (pairedRight M N σ L u v - L + t₂) + |t₁ - t₂| :=
    max_le (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma maxPathMat_incomp_iff {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    {L t : ℝ} (hL : EndpointCostLe M N σ τ L) (ht : t ∈ Set.Icc (0 : ℝ) L)
    (u v : Fin n ⊕ Fin m) :
    max (maxPathMat M N σ τ L t u u) (maxPathMat M N σ τ L t v v) <
      maxPathMat M N σ τ L t u v ↔
      (WitnessHolds M N σ τ false u v L t ∨ WitnessHolds M N σ τ true u v L t) := by
  rw [maxPathMat_diag hL ht u, maxPathMat_diag hL ht v, maxPathMat_closed hM hN σ τ ht u v]
  let d := max (diagMaxPath M N L t u) (diagMaxPath M N L t v)
  have hmax : d < max d (max (M (projLeft τ u) (projLeft τ v) - t)
      (N (projRight σ u) (projRight σ v) - (L - t))) ↔
      d < M (projLeft τ u) (projLeft τ v) - t ∨
        d < N (projRight σ u) (projRight σ v) - (L - t) := by
    rw [lt_max_iff]
    exact ⟨fun h => lt_max_iff.mp (h.resolve_left (lt_irrefl d)),
      fun h => Or.inr (lt_max_iff.mpr h)⟩
  rw [hmax]
  have hadd_lt : ∀ a b c r : ℝ, max (a + c) (b + c) < r ↔ max a b + c < r := fun a b c r =>
    max_lt_iff.trans ⟨fun ⟨h1, h2⟩ => by
        have hm : max a b ≤ r - c := max_le (by linarith) (by linarith)
        rcases max_choice a b with h | h <;> (rw [h]; linarith),
      fun h => ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩⟩
  refine or_congr ?_ ?_
  · cases u <;> cases v <;> simp only [d, diagMaxPath, projLeft, WitnessHolds]
    · rw [hadd_lt]; constructor <;> intro h <;> linarith
    · rw [max_lt_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rename_i j i; rw [max_lt_iff, hM.1 (τ j) i]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [hadd_lt]; constructor <;> intro h <;> linarith
  · cases u <;> cases v <;> simp only [d, diagMaxPath, projRight, WitnessHolds]
    · rw [hadd_lt]; constructor <;> intro h <;> linarith
    · rw [max_lt_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rename_i j i; rw [max_lt_iff, hN.1 j (σ i)]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [hadd_lt]; constructor <;> intro h <;> linarith

private lemma witnessHolds_symm {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) (σ : Fin n → Fin m) (τ : Fin m → Fin n)
    (w : Bool) (u v : Fin n ⊕ Fin m) (L t : ℝ) :
    WitnessHolds M N σ τ w u v L t ↔ WitnessHolds M N σ τ w v u L t := by
  cases w <;> cases u <;> cases v <;> simp only [WitnessHolds]
  · rename_i i i'; rw [max_comm (M i i), hM.1 i i']
  · rename_i j j'; rw [max_comm (N j j), hM.1 (τ j) (τ j')]
  · rename_i i i'; rw [max_comm (M i i), hN.1 (σ i) (σ i')]
  · rename_i j j'; rw [max_comm (N j j), hN.1 j j']

private def CapFeasible {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (k : ℕ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) : Prop :=
  EndpointCostLe M N σ τ L ∧
    ∀ t ∈ Set.Icc (0 : ℝ) L, ∃ hC : IsCophenetic (maxPathMat M N σ τ L t),
      ∀ S : Finset (RayTree (maxPathMat M N σ τ L t) hC), (∀ x ∈ S, IsTreeLeaf x) → S.card ≤ k

private lemma capFeasible_iff_antichain {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) (k : ℕ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) :
    CapFeasible M N k σ τ L ↔
      EndpointCostLe M N σ τ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
          IsStrictAntichain (maxPathMat M N σ τ L t) Q → Q.card ≤ k := by
  unfold CapFeasible
  refine and_congr_right (fun hL => forall₂_congr (fun t _ => ?_))
  have hC := maxPathMat_coph hM hN hL t
  constructor
  · rintro ⟨hC', hS⟩ Q hQ
    obtain ⟨S, hSl, hcard⟩ := antichain_card_le_leaves hQ; rw [hcard]; exact hS S hSl
  · intro hQ
    refine ⟨hC, fun S hSl => ?_⟩
    obtain ⟨Q, hQa, hcard⟩ := leaves_card_le_antichain hC hSl; rw [hcard]; exact hQ Q hQa

private def optGt : Option ℝ → ℝ → Prop
  | none, _ => True
  | some r, x => x < r

private lemma witnessHolds_iff_opt {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (w : Bool) (u v : Fin n ⊕ Fin m) (L t : ℝ) :
    WitnessHolds M N σ τ w u v L t ↔
      optGt (witnessAlpha M τ w u v) t ∧ optGt (witnessBeta N σ w u v) (L - t) ∧
        optGt (witnessKappa M N σ τ w u v) L := by
  cases w <;> cases u <;> cases v <;>
    simp only [WitnessHolds, witnessAlpha, witnessBeta, witnessKappa, optGt, true_and, and_true]
  · constructor <;> intro h <;> linarith
  · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · constructor <;> intro h <;> linarith

private lemma finsetOptMin_gt_iff {α : Type} (s : Finset α) (f : α → Option ℝ) (x : ℝ) :
    optGt (finsetOptMin s f) x ↔ ∀ a ∈ s, optGt (f a) x := by
  unfold finsetOptMin
  dsimp only
  let vals := @Finset.biUnion α ℝ (Classical.decEq ℝ) s
    (fun a => match f a with | some r => {r} | none => ∅)
  have hmem : ∀ r : ℝ, r ∈ vals ↔ ∃ a ∈ s, f a = some r := by
    intro r; rw [@Finset.mem_biUnion α ℝ s _ (Classical.decEq ℝ) r]; constructor
    · rintro ⟨a, ha, hr⟩
      cases hfa : f a with
      | none => simp [hfa] at hr
      | some r' =>
        simp only [hfa, Finset.mem_singleton] at hr; exact ⟨a, ha, by rw [hfa, hr]⟩
    · rintro ⟨a, ha, hfa⟩
      exact ⟨a, ha, by simp [hfa]⟩
  change optGt (if h : vals.Nonempty then some (vals.min' h) else none) x ↔ _
  by_cases h : vals.Nonempty
  · rw [dif_pos h]; simp only [optGt, Finset.lt_min'_iff]; constructor
    · intro hall a ha
      cases hfa : f a with
      | none => trivial
      | some r => exact hall r ((hmem r).mpr ⟨a, ha, hfa⟩)
    · intro hall r hr
      obtain ⟨a, ha, hfa⟩ := (hmem r).mp hr
      have := hall a ha; rwa [hfa] at this
  · rw [dif_neg h]; simp only [optGt, true_iff]
    intro a ha
    cases hfa : f a with
    | none => trivial
    | some r => exact False.elim (h ⟨r, (hmem r).mpr ⟨a, ha, hfa⟩⟩)

private lemma finsetOptMin_isSome {α : Type} {s : Finset α} {f : α → Option ℝ}
    {a : α} (ha : a ∈ s) {r : ℝ} (hfa : f a = some r) :
    ∃ r₀ : ℝ, finsetOptMin s f = some r₀ := by
  unfold finsetOptMin
  dsimp only
  let vals := @Finset.biUnion α ℝ (Classical.decEq ℝ) s
    (fun b => match f b with | some v => {v} | none => ∅)
  have hne : vals.Nonempty :=
    ⟨r, (@Finset.mem_biUnion α ℝ s _ (Classical.decEq ℝ) r).mpr
      ⟨a, ha, by rw [hfa]; exact Finset.mem_singleton_self r⟩⟩
  change ∃ r₀, (if h : vals.Nonempty then some (vals.min' h) else none) = some r₀
  exact ⟨vals.min' hne, dif_pos hne⟩

private lemma evalWitnessBounds_nonneg (a b c : Option ℝ) : 0 ≤ evalWitnessBounds a b c := by
  unfold evalWitnessBounds
  split_ifs with h
  · exact le_rfl
  · have ha : match a with | some x => 0 < x | none => True := by
      cases a with
      | none => trivial
      | some x => exact lt_of_not_ge (fun hx => h (Or.inl hx))
    have hb : match b with | some x => 0 < x | none => True := by
      cases b with
      | none => trivial
      | some x => exact lt_of_not_ge (fun hx => h (Or.inr (Or.inl hx)))
    have hc : match c with | some x => 0 < x | none => True := by
      cases c with
      | none => trivial
      | some x => exact lt_of_not_ge (fun hx => h (Or.inr (Or.inr hx)))
    cases a <;> cases b <;> cases c <;> simp only [optMin, optAdd] at * <;>
      first | linarith | exact le_of_lt (lt_min hc (by linarith))

private lemma evalWitnessBounds_spec {a b : Option ℝ} {kc L : ℝ} (hL : 0 ≤ L) :
    (∃ t ∈ Set.Icc (0 : ℝ) L, optGt a t ∧ optGt b (L - t) ∧ optGt (some kc) L) ↔
      L < evalWitnessBounds a b (some kc) := by
  unfold evalWitnessBounds
  split_ifs with h
  · constructor
    · rintro ⟨t, ht, ha, hb, hc⟩
      rcases h with ha0 | hb0 | hc0
      · cases a with
        | none => exact False.elim ha0
        | some xa => simp only [optGt] at ha; linarith [ht.1]
      · cases b with
        | none => exact False.elim hb0
        | some xb => simp only [optGt] at hb; linarith [ht.2]
      · simp only [optGt] at hc; linarith
    · intro hlt; linarith
  · have hkc : 0 < kc := lt_of_not_ge (fun hx => h (Or.inr (Or.inr hx)))
    cases a with
    | none =>
      cases b with
      | none =>
        simp only [optAdd, optMin, optGt, true_and]
        exact ⟨fun ⟨_, _, h1⟩ => h1, fun h1 => ⟨0, ⟨le_rfl, hL⟩, h1⟩⟩
      | some xb =>
        have hxb : 0 < xb := lt_of_not_ge (fun hx => h (Or.inr (Or.inl hx)))
        simp only [optAdd, optMin, optGt, true_and]
        exact ⟨fun ⟨_, _, _, h1⟩ => h1, fun h1 => ⟨L, ⟨hL, le_rfl⟩, by linarith, h1⟩⟩
    | some xa =>
      have hxa : 0 < xa := lt_of_not_ge (fun hx => h (Or.inl hx))
      cases b with
      | none =>
        simp only [optAdd, optMin, optGt, true_and]
        exact ⟨fun ⟨_, _, _, h1⟩ => h1, fun h1 => ⟨0, ⟨le_rfl, hL⟩, hxa, h1⟩⟩
      | some xb =>
        have hxb : 0 < xb := lt_of_not_ge (fun hx => h (Or.inr (Or.inl hx)))
        simp only [optAdd, optMin, optGt, lt_min_iff]; constructor
        · rintro ⟨t, _, h1, h2, h3⟩
          exact ⟨h3, by linarith⟩
        · rintro ⟨h1, h2⟩
          have hs : 0 < xa + xb := by linarith
          refine ⟨L * xa / (xa + xb), ⟨div_nonneg (mul_nonneg hL (le_of_lt hxa)) (le_of_lt hs), ?_⟩,
            ?_, ?_, h1⟩
          · rw [div_le_iff₀ hs]; nlinarith
          · rw [div_lt_iff₀ hs]; nlinarith
          · have heq : L - L * xa / (xa + xb) = L * xb / (xa + xb) := by
              field_simp
              ring
            rw [heq, div_lt_iff₀ hs]; nlinarith

private lemma exists_mixed_pair {n m k : ℕ} (hk : max n m ≤ k)
    {Q : Finset (Fin n ⊕ Fin m)} (hQ : k < Q.card) :
    ∃ (i : Fin n) (j : Fin m), Sum.inl i ∈ Q ∧ Sum.inr j ∈ Q := by
  have h1 : ∃ i : Fin n, Sum.inl i ∈ Q := by
    by_contra hno
    have hsub : Q ⊆ Finset.univ.image (Sum.inr : Fin m → Fin n ⊕ Fin m) := by
      intro u hu
      cases u with
      | inl i => exact False.elim (hno ⟨i, hu⟩)
      | inr j => exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hle : Q.card ≤ m :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hmk : m ≤ k := le_trans (le_max_right n m) hk; omega
  have h2 : ∃ j : Fin m, Sum.inr j ∈ Q := by
    by_contra hno
    have hsub : Q ⊆ Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin m) := by
      intro u hu
      cases u with
      | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      | inr j => exact False.elim (hno ⟨j, hu⟩)
    have hle : Q.card ≤ n :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hnk : n ≤ k := le_trans (le_max_left n m) hk; omega
  rcases h1 with ⟨i, hi⟩
  rcases h2 with ⟨j, hj⟩
  exact ⟨i, j, hi, hj⟩

private lemma pairWitnessValue_spec {n m k : ℕ} (hk : max n m ≤ k)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) {Q : Finset (Fin n ⊕ Fin m)} (hQ : k < Q.card)
    (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool) {L : ℝ} (hL : 0 ≤ L) :
    (∃ t ∈ Set.Icc (0 : ℝ) L, ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → WitnessHolds M N σ τ (w u v) u v L t) ↔
      L < pairWitnessValue M N σ τ Q w := by
  let pairs := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)
  obtain ⟨i, j, hi, hj⟩ := exists_mixed_pair hk hQ
  have hpij : (Sum.inl i, Sum.inr j) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, by simp⟩
  have hkij : ∃ r, witnessKappa M N σ τ (w (Sum.inl i) (Sum.inr j)) (Sum.inl i) (Sum.inr j) =
      some r := by
    cases w (Sum.inl i) (Sum.inr j) <;> exact ⟨_, rfl⟩
  rcases hkij with ⟨r, hr⟩
  obtain ⟨kc, hkc⟩ := finsetOptMin_isSome (f := fun p => witnessKappa M N σ τ (w p.1 p.2) p.1 p.2)
    hpij hr
  unfold pairWitnessValue
  dsimp only
  change _ ↔ L < evalWitnessBounds
    (finsetOptMin pairs (fun p => witnessAlpha M τ (w p.1 p.2) p.1 p.2))
    (finsetOptMin pairs (fun p => witnessBeta N σ (w p.1 p.2) p.1 p.2))
    (finsetOptMin pairs (fun p => witnessKappa M N σ τ (w p.1 p.2) p.1 p.2))
  rw [hkc, ← evalWitnessBounds_spec hL]
  refine exists_congr (fun t => and_congr_right (fun _ => ?_))
  rw [← hkc, finsetOptMin_gt_iff, finsetOptMin_gt_iff, finsetOptMin_gt_iff]; constructor
  · intro hall
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨hu, hv⟩
      exact ((witnessHolds_iff_opt M N σ τ _ _ _ L t).mp (hall p.1 hu p.2 hv hp2)).1
    · rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨hu, hv⟩
      exact ((witnessHolds_iff_opt M N σ τ _ _ _ L t).mp (hall p.1 hu p.2 hv hp2)).2.1
    · rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨hu, hv⟩
      exact ((witnessHolds_iff_opt M N σ τ _ _ _ L t).mp (hall p.1 hu p.2 hv hp2)).2.2
  · rintro ⟨ha, hb, hc⟩ u hu v hv huv
    have hp : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
    exact (witnessHolds_iff_opt M N σ τ _ _ _ L t).mpr ⟨ha _ hp, hb _ hp, hc _ hp⟩

private lemma witnessThreshold_attained {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    let W := insert (endpointCost M N σ τ)
      {v : ℝ | ∃ (Q : Finset (Fin n ⊕ Fin m)) (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool),
        Q.card = k + 1 ∧ (∀ u u', w u u' = w u' u) ∧ v = pairWitnessValue M N σ τ Q w}
    witnessThreshold M N k σ τ ∈ W ∧
      (∀ L : ℝ, witnessThreshold M N k σ τ ≤ L ↔ ∀ v ∈ W, v ≤ L) := by
  intro W
  let idx := {qw : Finset (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool) //
    qw.1.card = k + 1 ∧ ∀ u u', qw.2 u u' = qw.2 u' u}
  have hfin : Set.Finite W := by
    refine Set.Finite.insert _ ?_
    have hrange : {v : ℝ | ∃ (Q : Finset (Fin n ⊕ Fin m))
        (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool),
        Q.card = k + 1 ∧ (∀ u u', w u u' = w u' u) ∧ v = pairWitnessValue M N σ τ Q w} =
        Set.range (fun x : idx => pairWitnessValue M N σ τ x.1.1 x.1.2) := by
      ext v; constructor
      · rintro ⟨Q, w, h1, h2, rfl⟩
        exact ⟨⟨(Q, w), h1, h2⟩, rfl⟩
      · rintro ⟨⟨⟨Q, w⟩, h1, h2⟩, rfl⟩
        exact ⟨Q, w, h1, h2, rfl⟩
    rw [hrange]; exact Set.finite_range _
  have hne : W.Nonempty := ⟨endpointCost M N σ τ, Set.mem_insert _ _⟩
  let Wf := hfin.toFinset
  have hWfne : Wf.Nonempty := by
    rcases hne with ⟨x, hx⟩; exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  have heq : witnessThreshold M N k σ τ = Wf.max' hWfne := by
    unfold witnessThreshold
    change sSup W = Wf.max' hWfne
    apply le_antisymm
    · exact csSup_le hne (fun v hv => Finset.le_max' Wf v (hfin.mem_toFinset.mpr hv))
    · exact le_csSup hfin.bddAbove (hfin.mem_toFinset.mp (Finset.max'_mem Wf hWfne))
  rw [heq]
  refine ⟨hfin.mem_toFinset.mp (Finset.max'_mem Wf hWfne), fun L => ?_⟩
  rw [Finset.max'_le_iff]
  exact ⟨fun h v hv => h v (hfin.mem_toFinset.mpr hv),
    fun h v hv => h v (hfin.mem_toFinset.mp hv)⟩

private lemma capFeasible_iff_witnessThreshold_le {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) :
    CapFeasible M N k σ τ L ↔ witnessThreshold M N k σ τ ≤ L := by
  rw [capFeasible_iff_antichain hM hN, (witnessThreshold_attained M N k σ τ).2]; constructor
  · rintro ⟨hL, hcap⟩ v hv
    rcases hv with rfl | ⟨Q, w, hQ, _, rfl⟩
    · exact endpointCost_le_iff.mpr hL
    · by_contra hlt
      have hLlt : L < pairWitnessValue M N σ τ Q w := lt_of_not_ge hlt
      have hcard : k < Q.card := by omega
      obtain ⟨t, ht, hw⟩ := (pairWitnessValue_spec hk M N σ τ hcard w hL.1).mpr hLlt
      have hanti : IsStrictAntichain (maxPathMat M N σ τ L t) Q := by
        intro u hu v hv huv; rw [maxPathMat_incomp_iff hM hN hL ht]
        cases hwuv : w u v
        · exact Or.inl (hwuv ▸ hw u hu v hv huv)
        · exact Or.inr (hwuv ▸ hw u hu v hv huv)
      have hle := hcap t ht Q hanti; omega
  · intro hall
    have hL : EndpointCostLe M N σ τ L := endpointCost_le_iff.mp (hall _ (Set.mem_insert _ _))
    refine ⟨hL, fun t ht Q hanti => ?_⟩
    by_contra hgt
    have hgt' : k + 1 ≤ Q.card := by omega
    obtain ⟨Q', hQ'sub, hQ'card⟩ := Finset.exists_subset_card_eq hgt'
    have hanti' : IsStrictAntichain (maxPathMat M N σ τ L t) Q' :=
      fun u hu v hv huv => hanti u (hQ'sub hu) v (hQ'sub hv) huv
    let raw : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool := fun u v =>
      @ite Bool (WitnessHolds M N σ τ false u v L t) (Classical.propDecidable _) false true
    have hsym : ∀ u v, raw u v = raw v u := by
      intro u v; simp only [raw]
      by_cases h : WitnessHolds M N σ τ false u v L t
      · rw [if_pos h, if_pos ((witnessHolds_symm hM hN σ τ false u v L t).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((witnessHolds_symm hM hN σ τ false u v L t).mpr h'))]
    have hex : ∃ s ∈ Set.Icc (0 : ℝ) L, ∀ u ∈ Q', ∀ v ∈ Q', u ≠ v →
        WitnessHolds M N σ τ (raw u v) u v L s := by
      refine ⟨t, ht, fun u hu v hv huv => ?_⟩
      have hinc := (maxPathMat_incomp_iff hM hN hL ht u v).mp (hanti' u hu v hv huv)
      simp only [raw]
      by_cases hf : WitnessHolds M N σ τ false u v L t
      · rwa [if_pos hf]
      · rw [if_neg hf]; exact hinc.resolve_left hf
    have hcard' : k < Q'.card := by omega
    have hlt := (pairWitnessValue_spec hk M N σ τ hcard' raw hL.1).mp hex
    have hle := hall (pairWitnessValue M N σ τ Q' raw)
      (Set.mem_insert_of_mem _ ⟨Q', raw, hQ'card, hsym, rfl⟩)
    linarith

/-- Exact combinatorial capacity threshold formula: for every `k ≥ max(n, m)` and every leaf-map
pair `(σ, τ)`, `Λ_k(σ, τ)` is attained, satisfies `E(σ, τ) ≤ Λ_k(σ, τ)`, coincides with the
explicit finite witness formula `witnessThreshold M N k σ τ`, and determines the exact closed
ray `[Λ_k(σ, τ), ∞)` of capacity-`k`-feasible parameters `L`. -/
theorem capacityThreshold_eq_witnessThreshold {n m k : ℕ} (hk : max n m ≤ k)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    capacityThreshold M N k σ τ = witnessThreshold M N k σ τ ∧
      endpointCost M N σ τ ≤ capacityThreshold M N k σ τ ∧
      (∀ L : ℝ, capacityThreshold M N k σ τ ≤ L ↔
        (EndpointCostLe M N σ τ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
            IsStrictAntichain (maxPathMat M N σ τ L t) Q → Q.card ≤ k)) := by
  have heq : capacityThreshold M N k σ τ = witnessThreshold M N k σ τ := by
    unfold capacityThreshold
    change sInf {L : ℝ | CapFeasible M N k σ τ L} = witnessThreshold M N k σ τ
    have hset : {L : ℝ | CapFeasible M N k σ τ L} =
        {L : ℝ | witnessThreshold M N k σ τ ≤ L} :=
      Set.ext (capFeasible_iff_witnessThreshold_le hk hM hN σ τ)
    rw [hset]
    apply le_antisymm
    · exact csInf_le ⟨0, fun L hL => le_trans (le_trans (endpointCost_nonneg M N σ τ)
        (((witnessThreshold_attained M N k σ τ).2 _).mp le_rfl _ (Set.mem_insert _ _))) hL⟩
        (le_rfl : witnessThreshold M N k σ τ ≤ _)
    · exact le_csInf ⟨witnessThreshold M N k σ τ, (le_rfl : witnessThreshold M N k σ τ ≤ _)⟩
        (fun _ h => h)
  refine ⟨heq, ?_, fun L => ?_⟩
  · rw [heq]; exact ((witnessThreshold_attained M N k σ τ).2 _).mp le_rfl _ (Set.mem_insert _ _)
  · rw [heq, ← capFeasible_iff_witnessThreshold_le hk hM hN σ τ,
      capFeasible_iff_antichain hM hN]

private lemma capacityThreshold_le_iff {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ} :
    capacityThreshold M N k σ τ ≤ L ↔
      (EndpointCostLe M N σ τ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
          IsStrictAntichain (maxPathMat M N σ τ L t) Q → Q.card ≤ k) :=
  (capacityThreshold_eq_witnessThreshold hk M N hM hN σ τ).2.2 L

private lemma capacityThreshold_self {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    CapFeasible M N k σ τ (capacityThreshold M N k σ τ) :=
  (capFeasible_iff_antichain hM hN k σ τ _).mpr
    ((capacityThreshold_le_iff hk hM hN).mp le_rfl)

private lemma mutual_not_incomp {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    {L t : ℝ} (hL : EndpointCostLe M N σ τ L) (ht : t ∈ Set.Icc (0 : ℝ) L)
    {i : Fin n} {j : Fin m} (hσ : σ i = j) (hτ : τ j = i) :
    ¬ (max (maxPathMat M N σ τ L t (Sum.inl i) (Sum.inl i))
        (maxPathMat M N σ τ L t (Sum.inr j) (Sum.inr j)) <
        maxPathMat M N σ τ L t (Sum.inl i) (Sum.inr j)) := by
  rw [maxPathMat_incomp_iff hM hN hL ht]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · rw [hτ] at h1; linarith [ht.1]
  · rw [hσ] at h1; linarith [ht.2]

private lemma antichain_card_le_sub_mutual {n m : ℕ} {M : Fin n → Fin n → ℝ}
    {N : Fin m → Fin m → ℝ} (hM : IsCophenetic M) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L t : ℝ}
    (hL : EndpointCostLe M N σ τ L) (ht : t ∈ Set.Icc (0 : ℝ) L)
    (P : Finset (Fin n)) (hP : ∀ i ∈ P, τ (σ i) = i)
    {Q : Finset (Fin n ⊕ Fin m)} (hQ : IsStrictAntichain (maxPathMat M N σ τ L t) Q) :
    Q.card ≤ n + m - P.card := by
  let drop : Fin n → Fin n ⊕ Fin m := fun i =>
    if Sum.inl i ∈ Q then Sum.inr (σ i) else Sum.inl i
  have hdisj : ∀ i ∈ P, drop i ∉ Q := by
    intro i hi; simp only [drop]
    split_ifs with h1
    · intro h2; exact mutual_not_incomp hM hN hL ht rfl (hP i hi)
        (hQ _ h1 _ h2 (by simp))
    · exact h1
  have hinj : Set.InjOn drop P := by
    intro i₁ hi₁ i₂ hi₂ heq; simp only [drop] at heq
    split_ifs at heq with c1 c2 c2
    · have hs : σ i₁ = σ i₂ := Sum.inr.inj heq; rw [← hP i₁ hi₁, ← hP i₂ hi₂, hs]
    · exact Sum.inl.inj heq
  let D := P.image drop
  have hDc : D.card = P.card := Finset.card_image_of_injOn hinj
  have hQD : Disjoint Q D := Finset.disjoint_right.mpr (fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩; exact hdisj i hi)
  have hsum : Q.card + P.card ≤ n + m := by
    rw [← hDc, ← Finset.card_union_of_disjoint hQD]
    have hle := Finset.card_le_univ (Q ∪ D)
    simpa [Fintype.card_sum] using hle
  omega

private lemma cap_eq_cost_of_mutual {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n}
    (P : Finset (Fin n)) (hP : ∀ i ∈ P, τ (σ i) = i) (hcard : n + m - P.card ≤ k) :
    capacityThreshold M N k σ τ = endpointCost M N σ τ := by
  apply le_antisymm _ (capacityThreshold_eq_witnessThreshold hk M N hM hN σ τ).2.1
  rw [capacityThreshold_le_iff hk hM hN]
  refine ⟨endpointCost_self M N σ τ, fun t ht Q hQ =>
    le_trans (antichain_card_le_sub_mutual hM hN (endpointCost_self M N σ τ) ht P hP hQ) hcard⟩

private def sumOfFin {n m : ℕ} (a : Fin (n + m)) : Fin n ⊕ Fin m :=
  if h : a.1 < n then Sum.inl ⟨a.1, h⟩ else Sum.inr ⟨a.1 - n, by omega⟩

private def finOfSum {n m : ℕ} : Fin n ⊕ Fin m → Fin (n + m)
  | Sum.inl i => ⟨i.1, by omega⟩
  | Sum.inr j => ⟨n + j.1, by omega⟩

private lemma sumOfFin_finOfSum {n m : ℕ} (u : Fin n ⊕ Fin m) :
    sumOfFin (finOfSum u) = u := by
  cases u with
  | inl i => simp [finOfSum, sumOfFin, i.2]
  | inr j =>
    unfold finOfSum sumOfFin
    dsimp only
    rw [dif_neg (by omega : ¬ (n + j.1 < n))]; congr 1; apply Fin.ext
    dsimp only
    omega

private lemma finOfSum_sumOfFin {n m : ℕ} (a : Fin (n + m)) :
    finOfSum (sumOfFin a) = a := by
  unfold sumOfFin
  split_ifs with h
  · rfl
  · apply Fin.ext; simp only [finOfSum]; omega

private lemma pairedLeft_dist_zero {n m : ℕ} (hn : 1 ≤ n)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L) :
    interleavingDist (treeOfMatrix hn M hM)
      (treeOfMatrix (by omega : 1 ≤ n + m)
        (fun a b => pairedLeft M N τ L (sumOfFin a) (sumOfFin b))
        (coph_reindex (pairedLeft_coph hM hL) sumOfFin)) = 0 := by
  apply le_antisymm _ (interleavingDist_nonneg _ _)
  rw [interleavingDist_le_iff]
  refine isInterleaving_of_leafMaps hn (by omega) hM _
    (fun i => finOfSum (Sum.inl i)) (fun a => projLeft τ (sumOfFin a))
    ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i i'; simp only [sumOfFin_finOfSum, pairedLeft, sub_self, le_rfl]
  · intro a b
    dsimp only
    rw [pairedLeft_eq hM]
    linarith [le_max_left (M (projLeft τ (sumOfFin a)) (projLeft τ (sumOfFin b)))
      (max (diagLeft M N L (sumOfFin a)) (diagLeft M N L (sumOfFin b)))]
  · intro i; simp [sumOfFin_finOfSum, projLeft]
  · intro a
    dsimp only
    rw [sumOfFin_finOfSum, pairedLeft_diag hL]
    cases sumOfFin a with
    | inl i => simp [pairedLeft, projLeft, diagLeft]
    | inr j =>
      simp only [pairedLeft, projLeft, diagLeft, mul_zero]
      have h : max (M (τ j) (τ j)) (N j j + L) = N j j + L :=
        max_eq_right (by linarith [hL.2.2.1 j j])
      linarith

private lemma pairedRight_dist_zero {n m : ℕ} (hm : 1 ≤ m)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hN : IsCophenetic N) {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L) :
    interleavingDist (treeOfMatrix hm N hN)
      (treeOfMatrix (by omega : 1 ≤ n + m)
        (fun a b => pairedRight M N σ L (sumOfFin a) (sumOfFin b))
        (coph_reindex (pairedRight_coph hN hL) sumOfFin)) = 0 := by
  apply le_antisymm _ (interleavingDist_nonneg _ _)
  rw [interleavingDist_le_iff]
  refine isInterleaving_of_leafMaps hm (by omega) hN _
    (fun j => finOfSum (Sum.inr j)) (fun a => projRight σ (sumOfFin a))
    ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro j j'; simp only [sumOfFin_finOfSum, pairedRight, sub_self, le_rfl]
  · intro a b
    dsimp only
    rw [pairedRight_eq hN]
    linarith [le_max_left (N (projRight σ (sumOfFin a)) (projRight σ (sumOfFin b)))
      (max (diagRight M N L (sumOfFin a)) (diagRight M N L (sumOfFin b)))]
  · intro j; simp [sumOfFin_finOfSum, projRight]
  · intro a
    dsimp only
    rw [sumOfFin_finOfSum, pairedRight_diag hL]
    cases sumOfFin a with
    | inl i =>
      simp only [pairedRight, projRight, diagRight, mul_zero]
      have h : max (N (σ i) (σ i)) (M i i + L) = M i i + L :=
        max_eq_right (by linarith [hL.2.1 i i])
      linarith
    | inr j => simp [pairedRight, projRight, diagRight]

private lemma finset_mul_sum {α : Type} (c : ℝ) (s : Finset α) (f : α → ℝ) :
    c * s.sum f = s.sum (fun x => c * f x) := by
  let _ : DecidableEq α := Classical.decEq α
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

private lemma fin_sum_castSucc {r : ℕ} (f : Fin (r + 1) → ℝ) :
    (Finset.univ : Finset (Fin (r + 1))).sum f =
      (Finset.univ : Finset (Fin r)).sum (fun i => f i.castSucc) + f (Fin.last r) := by
  have huniv : (Finset.univ : Finset (Fin (r + 1))) =
      insert (Fin.last r) (Finset.univ.image Fin.castSucc) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases h : i.1 = r
    · exact Or.inl (Fin.ext h)
    · exact Or.inr ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
  have hnot : Fin.last r ∉ (Finset.univ : Finset (Fin r)).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; have := congrArg Fin.val hi; simp at this; omega
  rw [huniv, Finset.sum_insert hnot,
    Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h), add_comm]

private lemma fin_sum_succ {r : ℕ} (f : Fin (r + 1) → ℝ) :
    (Finset.univ : Finset (Fin (r + 1))).sum f =
      f 0 + (Finset.univ : Finset (Fin r)).sum (fun i => f i.succ) := by
  have huniv : (Finset.univ : Finset (Fin (r + 1))) =
      insert 0 (Finset.univ.image Fin.succ) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases h : i.1 = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  have hnot : (0 : Fin (r + 1)) ∉ (Finset.univ : Finset (Fin r)).image Fin.succ := by
    simp
  rw [huniv, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => Fin.succ_inj.mp h)]

private lemma fin_sum_add {a b : ℕ} (f : Fin (a + b) → ℝ) :
    (Finset.univ : Finset (Fin (a + b))).sum f =
      (Finset.univ : Finset (Fin a)).sum (fun i => f (Fin.castAdd b i)) +
      (Finset.univ : Finset (Fin b)).sum (fun j => f (Fin.natAdd a j)) := by
  have huniv : (Finset.univ : Finset (Fin (a + b))) =
      Finset.univ.image (Fin.castAdd b) ∪ Finset.univ.image (Fin.natAdd a) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases h : k.1 < a
    · exact Or.inl ⟨⟨k.1, h⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
  have hdisj : Disjoint ((Finset.univ : Finset (Fin a)).image (Fin.castAdd b))
      ((Finset.univ : Finset (Fin b)).image (Fin.natAdd a)) :=
    Finset.disjoint_left.mpr (fun k h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, he⟩
      have := congrArg Fin.val he; simp at this; omega)
  rw [huniv, Finset.sum_union hdisj,
    Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.sum_image (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))]

private lemma sum_telescope (f : ℕ → ℝ) :
    ∀ r : ℕ, (Finset.univ : Finset (Fin r)).sum (fun ν => f (ν.1 + 1) - f ν.1) = f r - f 0
  | 0 => by simp
  | r + 1 => by
    rw [fin_sum_castSucc]
    have ih := sum_telescope f r; simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢; linarith

private lemma exists_maxPath_capPath {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hfeas : CapFeasible M N k σ τ L) :
    ∃ γ : ℝ → FiniteMergeTree,
      IsRectifiableCapPath (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k γ ∧ pathLength γ ≤ L ∧
        ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
          interleavingDist (γ s₁) (γ s₂) ≤ L * |s₁ - s₂| ∧
            intrinsicDist (γ s₁) (γ s₂) k ≤ L * |s₁ - s₂| := by
  have hL := hfeas.1
  have hcap := ((capFeasible_iff_antichain hM hN k σ τ L).mp hfeas).2
  let T := treeOfMatrix hn M hM
  let S := treeOfMatrix hm N hN
  let raw : ℝ → FiniteMergeTree := fun s =>
    treeOfMatrix (by omega : 1 ≤ n + m)
      (fun a b => maxPathMat M N σ τ L (s * L) (sumOfFin a) (sumOfFin b))
      (coph_reindex (maxPathMat_coph hM hN hL (s * L)) sumOfFin)
  let γ : ℝ → FiniteMergeTree := fun s =>
    @ite _ (s = 0) (Classical.propDecidable _) T
      (@ite _ (s = 1) (Classical.propDecidable _) S (raw s))
  have hγ0 : γ 0 = T := if_pos rfl
  have hγ1 : γ 1 = S := by
    change @ite _ ((1 : ℝ) = 0) _ T _ = S
    rw [if_neg one_ne_zero]; exact if_pos rfl
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, interleavingDist (γ s) (raw s) = 0 := by
    intro s _
    by_cases hs0 : s = 0
    · subst hs0; rw [hγ0]
      have hmat : (fun a b : Fin (n + m) =>
          maxPathMat M N σ τ L (0 * L) (sumOfFin a) (sumOfFin b)) =
          (fun a b => pairedLeft M N τ L (sumOfFin a) (sumOfFin b)) := by
        funext a b
        rw [zero_mul, maxPathMat_zero hM hN hL]
      have htr : raw 0 = treeOfMatrix (by omega : 1 ≤ n + m)
          (fun a b => pairedLeft M N τ L (sumOfFin a) (sumOfFin b))
          (coph_reindex (pairedLeft_coph hM hL) sumOfFin) := by
        simp only [raw, treeOfMatrix, hmat]
      rw [htr]; exact pairedLeft_dist_zero hn hM hL
    · by_cases hs1 : s = 1
      · subst hs1; rw [hγ1]
        have hmat : (fun a b : Fin (n + m) =>
            maxPathMat M N σ τ L (1 * L) (sumOfFin a) (sumOfFin b)) =
            (fun a b => pairedRight M N σ L (sumOfFin a) (sumOfFin b)) := by
          funext a b
          rw [one_mul, maxPathMat_end hM hN hL]
        have htr : raw 1 = treeOfMatrix (by omega : 1 ≤ n + m)
            (fun a b => pairedRight M N σ L (sumOfFin a) (sumOfFin b))
            (coph_reindex (pairedRight_coph hN hL) sumOfFin) := by
          simp only [raw, treeOfMatrix, hmat]
        rw [htr]; exact pairedRight_dist_zero hm hN hL
      · have heq : γ s = raw s := by
          dsimp only [γ]; rw [if_neg hs0, if_neg hs1]
        rw [heq]; exact interleavingDist_self _
  have hlip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      interleavingDist (γ s₁) (γ s₂) ≤ L * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hraw : interleavingDist (raw s₁) (raw s₂) ≤ L * |s₁ - s₂| := by
      refine labelled_stability (by omega) _ _
        (mul_nonneg hL.1 (abs_nonneg _)) (fun a b => ?_)
      have hm1 := maxPathMat_lip M N σ τ L (s₁ * L) (s₂ * L) (sumOfFin a) (sumOfFin b)
      have hmul : |s₁ * L - s₂ * L| = L * |s₁ - s₂| := by
        rw [show s₁ * L - s₂ * L = L * (s₁ - s₂) by ring, abs_mul, abs_of_nonneg hL.1]
      rwa [hmul] at hm1
    have htri := le_trans (interleavingDist_triangle (γ s₁) (raw s₁) (γ s₂))
      (add_le_add_right (interleavingDist_triangle (raw s₁) (raw s₂) (γ s₂)) _)
    rw [hzero s₁ hs₁, interleavingDist_symm (raw s₂) (γ s₂), hzero s₂ hs₂] at htri; linarith
  have hleaves : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasAtMostLeaves (γ s) k := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; rw [hγ0, hasAtMostLeaves_iff_antichain]
      intro Q _; exact le_trans (le_trans (Finset.card_le_univ Q) (by simp [T, treeOfMatrix]))
        (le_trans (le_max_left n m) hk)
    · by_cases hs1 : s = 1
      · subst hs1; rw [hγ1, hasAtMostLeaves_iff_antichain]
        intro Q _; exact le_trans (le_trans (Finset.card_le_univ Q) (by simp [S, treeOfMatrix]))
          (le_trans (le_max_right n m) hk)
      · have heq : γ s = raw s := by
          dsimp only [γ]; rw [if_neg hs0, if_neg hs1]
        rw [heq, hasAtMostLeaves_iff_antichain]
        intro Q hQ
        let Q' := Q.image sumOfFin
        have hinj : Function.Injective (sumOfFin : Fin (n + m) → Fin n ⊕ Fin m) :=
          fun a b hab => by rw [← finOfSum_sumOfFin a, ← finOfSum_sumOfFin b, hab]
        have hcard : Q.card = Q'.card := (Finset.card_image_of_injective Q hinj).symm; rw [hcard]
        have ht : s * L ∈ Set.Icc (0 : ℝ) L := ⟨mul_nonneg hs.1 hL.1, by nlinarith [hs.2, hL.1]⟩
        refine hcap (s * L) ht Q' (fun u hu v hv huv => ?_)
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        exact hQ a ha b hb (fun hab => huv (congrArg sumOfFin hab))
  have hsubpath : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      ∃ η : ℝ → FiniteMergeTree,
        IsRectifiableCapPath (γ s₁) (γ s₂) k η ∧ pathLength η ≤ L * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    let η : ℝ → FiniteMergeTree := fun u => γ ((1 - u) * s₁ + u * s₂)
    have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * s₁ + u * s₂ ∈ Set.Icc (0 : ℝ) 1 :=
      fun u hu => ⟨by nlinarith [hu.1, hu.2, hs₁.1, hs₂.1],
        by nlinarith [hu.1, hu.2, hs₁.2, hs₂.2]⟩
    have hvar : ∀ v ∈ variationSums η, v ≤ L * |s₁ - s₂| := by
      rintro v ⟨r, pts, ⟨hp0, hpr, hmono⟩, rfl⟩
      have hpt : ∀ ν : Fin (r + 1), pts ν ∈ Set.Icc (0 : ℝ) 1 := fun ν =>
        ⟨hp0 ▸ hmono (Fin.zero_le ν), hpr ▸ hmono (Fin.le_last ν)⟩
      calc Finset.univ.sum (fun ν : Fin r =>
            interleavingDist (η (pts ν.castSucc)) (η (pts ν.succ)))
          ≤ Finset.univ.sum (fun ν : Fin r =>
              L * |s₁ - s₂| * (pts ν.succ - pts ν.castSucc)) := by
            refine Finset.sum_le_sum (fun ν _ => ?_)
            have h1 := hlip _ (hmem _ (hpt ν.castSucc)) _ (hmem _ (hpt ν.succ))
            have hdiff : |((1 - pts ν.castSucc) * s₁ + pts ν.castSucc * s₂) -
                ((1 - pts ν.succ) * s₁ + pts ν.succ * s₂)| =
                |s₁ - s₂| * (pts ν.succ - pts ν.castSucc) := by
              have hge : 0 ≤ pts ν.succ - pts ν.castSucc :=
                sub_nonneg.mpr (hmono (Fin.castSucc_le_succ ν))
              rw [show ((1 - pts ν.castSucc) * s₁ + pts ν.castSucc * s₂) -
                  ((1 - pts ν.succ) * s₁ + pts ν.succ * s₂) =
                  (s₁ - s₂) * (pts ν.succ - pts ν.castSucc) by ring,
                abs_mul, abs_of_nonneg hge]
            rw [hdiff] at h1; linarith
        _ = L * |s₁ - s₂| * Finset.univ.sum (fun ν : Fin r => pts ν.succ - pts ν.castSucc) := by
            rw [finset_mul_sum]
        _ = L * |s₁ - s₂| := by
            let f : ℕ → ℝ := fun idx => if h : idx < r + 1 then pts ⟨idx, h⟩ else 1
            have htel := sum_telescope f r
            have heq : Finset.univ.sum (fun ν : Fin r => pts ν.succ - pts ν.castSucc) =
                Finset.univ.sum (fun ν : Fin r => f (ν.1 + 1) - f ν.1) := by
              refine Finset.sum_congr rfl (fun ν _ => ?_)
              simp only [f, dif_pos (by omega : ν.1 + 1 < r + 1), dif_pos (by omega : ν.1 < r + 1)]
              rfl
            rw [heq, htel]
            simp only [f, dif_pos (by omega : r < r + 1), dif_pos (by omega : 0 < r + 1)]
            change L * |s₁ - s₂| * (pts (Fin.last r) - pts 0) = _
            rw [hpr, hp0]; ring
    have hne : (variationSums η).Nonempty :=
      ⟨_, 1, fun i => if i.1 = 0 then 0 else 1,
        ⟨rfl, rfl, fun i j (hij : i.1 ≤ j.1) => by
          dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega⟩, rfl⟩
    refine ⟨η, ⟨by simp [η], by simp [η], fun u hu => hleaves _ (hmem u hu), ?_,
      ⟨L * |s₁ - s₂|, hvar⟩⟩, csSup_le hne hvar⟩
    intro u hu ε hε
    have hLnn : 0 ≤ L := hL.1
    let K := L * |s₁ - s₂| + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun u' hu' hdu => ?_⟩
    have h1 := hlip _ (hmem u' hu') _ (hmem u hu)
    have hdiff : |((1 - u') * s₁ + u' * s₂) - ((1 - u) * s₁ + u * s₂)| =
        |s₁ - s₂| * |u' - u| := by
      rw [show ((1 - u') * s₁ + u' * s₂) - ((1 - u) * s₁ + u * s₂) =
          -(s₁ - s₂) * (u' - u) by ring, abs_mul, abs_neg]
    rw [hdiff] at h1
    have h2 : L * (|s₁ - s₂| * |u' - u|) ≤ K * |u' - u| := by
      have : L * |s₁ - s₂| ≤ K := by simp [K]
      nlinarith [abs_nonneg (u' - u)]
    have h3 : K * |u' - u| < ε := by
      have := (lt_div_iff₀' hK).mp hdu; linarith
    linarith
  have hvarγ : ∀ v ∈ variationSums γ, v ≤ L := by
    rintro v ⟨r, pts, ⟨hp0, hpr, hmono⟩, rfl⟩
    have hpt : ∀ ν : Fin (r + 1), pts ν ∈ Set.Icc (0 : ℝ) 1 := fun ν =>
      ⟨hp0 ▸ hmono (Fin.zero_le ν), hpr ▸ hmono (Fin.le_last ν)⟩
    calc Finset.univ.sum (fun ν : Fin r =>
          interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ)))
        ≤ Finset.univ.sum (fun ν : Fin r => L * (pts ν.succ - pts ν.castSucc)) := by
          refine Finset.sum_le_sum (fun ν _ => ?_)
          have h1 := hlip _ (hpt ν.castSucc) _ (hpt ν.succ)
          have hge : 0 ≤ pts ν.succ - pts ν.castSucc :=
            sub_nonneg.mpr (hmono (Fin.castSucc_le_succ ν))
          rw [abs_sub_comm, abs_of_nonneg hge] at h1; exact h1
      _ = L * Finset.univ.sum (fun ν : Fin r => pts ν.succ - pts ν.castSucc) := by
          rw [finset_mul_sum]
      _ = L := by
          let f : ℕ → ℝ := fun idx => if h : idx < r + 1 then pts ⟨idx, h⟩ else 1
          have htel := sum_telescope f r
          have heq : Finset.univ.sum (fun ν : Fin r => pts ν.succ - pts ν.castSucc) =
              Finset.univ.sum (fun ν : Fin r => f (ν.1 + 1) - f ν.1) := by
            refine Finset.sum_congr rfl (fun ν _ => ?_)
            simp only [f, dif_pos (by omega : ν.1 + 1 < r + 1), dif_pos (by omega : ν.1 < r + 1)]
            rfl
          rw [heq, htel]
          simp only [f, dif_pos (by omega : r < r + 1), dif_pos (by omega : 0 < r + 1)]
          change L * (pts (Fin.last r) - pts 0) = L
          rw [hpr, hp0]; ring
  have hneγ : (variationSums γ).Nonempty :=
    ⟨_, 1, fun i => if i.1 = 0 then 0 else 1,
      ⟨rfl, rfl, fun i j (hij : i.1 ≤ j.1) => by
        dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega⟩, rfl⟩
  have hcontγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Set.Icc (0 : ℝ) 1, |s' - s| < δ →
        interleavingDist (γ s') (γ s) < ε := by
    intro s hs ε hε
    have hK : 0 < L + 1 := by linarith [hL.1]
    refine ⟨ε / (L + 1), div_pos hε hK, fun s' hs' hd => ?_⟩
    have h1 := hlip s' hs' s hs
    have h2 : (L + 1) * |s' - s| < ε := (lt_div_iff₀' hK).mp hd; nlinarith [abs_nonneg (s' - s)]
  refine ⟨γ, ⟨hγ0, hγ1, hleaves, hcontγ, ⟨L, hvarγ⟩⟩, csSup_le hneγ hvarγ,
    fun s₁ hs₁ s₂ hs₂ => ⟨hlip s₁ hs₁ s₂ hs₂, ?_⟩⟩
  obtain ⟨η, hη, hlen⟩ := hsubpath s₁ hs₁ s₂ hs₂
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨η, hη, rfl⟩) hlen
  rintro _ ⟨ζ, hζ, rfl⟩
  refine le_trans (interleavingDist_nonneg (ζ 0) (ζ 1)) (le_csSup hζ.2.2.2.2 ?_)
  refine ⟨1, fun i => if i.1 = 0 then 0 else 1,
    ⟨rfl, rfl, fun i j (hij : i.1 ≤ j.1) => by
      dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega⟩, ?_⟩
  simp

private def segVarSums (γ : ℝ → FiniteMergeTree) (a b : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (r : ℕ) (pts : Fin (r + 1) → ℝ),
    pts 0 = a ∧ pts (Fin.last r) = b ∧ Monotone pts ∧
    v = Finset.univ.sum (fun ν : Fin r => interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ)))}

private noncomputable def partialVar (γ : ℝ → FiniteMergeTree) (a b : ℝ) : ℝ :=
  sSup (segVarSums γ a b)

private lemma segVar_single_mem (γ : ℝ → FiniteMergeTree) (a b : ℝ) (hab : a ≤ b) :
    interleavingDist (γ a) (γ b) ∈ segVarSums γ a b := by
  let pts : Fin 2 → ℝ := fun i => if i.1 = 0 then a else b
  refine ⟨1, pts, rfl, rfl, ?_, by simp [pts]⟩
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  dsimp only [pts]
  by_cases hi : i.1 = 0
  · by_cases hj : j.1 = 0
    · rw [if_pos hi, if_pos hj]
    · rw [if_pos hi, if_neg hj]; exact hab
  · have hj : j.1 ≠ 0 := by omega
    rw [if_neg hi, if_neg hj]

private lemma segVar_nonempty (γ : ℝ → FiniteMergeTree) (a b : ℝ) (hab : a ≤ b) :
    (segVarSums γ a b).Nonempty :=
  ⟨interleavingDist (γ a) (γ b), segVar_single_mem γ a b hab⟩

private lemma segVar_concat {γ : ℝ → FiniteMergeTree} {a b c v₁ v₂ : ℝ}
    (hv₁ : v₁ ∈ segVarSums γ a b) (hv₂ : v₂ ∈ segVarSums γ b c) :
    v₁ + v₂ ∈ segVarSums γ a c := by
  rcases hv₁ with ⟨r₁, p₁, hp₁0, hp₁e, hm₁, rfl⟩
  rcases hv₂ with ⟨r₂, p₂, hp₂0, hp₂e, hm₂, rfl⟩
  let pts : Fin (r₁ + r₂ + 1) → ℝ := fun i =>
    if h : i.1 ≤ r₁ then p₁ ⟨i.1, by omega⟩ else p₂ ⟨i.1 - r₁, by omega⟩
  have hlast1 : p₁ ⟨r₁, by omega⟩ = b := hp₁e
  have hfirst2 : p₂ ⟨0, by omega⟩ = b := hp₂0
  refine ⟨r₁ + r₂, pts, ?_, ?_, ?_, ?_⟩
  · simp [pts, hp₁0]
  · dsimp only [pts, Fin.val_last]
    by_cases hr₂ : r₂ = 0
    · subst hr₂
      simp only [Nat.add_zero, le_rfl, ↓reduceDIte]; exact hlast1.trans (hp₂0.symm.trans hp₂e)
    · rw [dif_neg (by omega : ¬ (r₁ + r₂ ≤ r₁))]
      convert hp₂e using 2
      apply Fin.ext; dsimp only [Fin.val_last]; omega
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij; simp only [pts]
    split_ifs with hi hj hj
    · exact hm₁ (show (⟨i.1, _⟩ : Fin (r₁ + 1)) ≤ ⟨j.1, _⟩ from hij')
    · have h1 : p₁ ⟨i.1, by omega⟩ ≤ b :=
        hlast1 ▸ hm₁ (show (⟨i.1, _⟩ : Fin (r₁ + 1)) ≤ ⟨r₁, by omega⟩ from hi)
      have h2 : b ≤ p₂ ⟨j.1 - r₁, by omega⟩ :=
        hfirst2 ▸ hm₂ (show (⟨0, _⟩ : Fin (r₂ + 1)) ≤ ⟨j.1 - r₁, _⟩ from Nat.zero_le _)
      exact le_trans h1 h2
    · omega
    · exact hm₂ (Fin.le_def.mpr (by dsimp only; omega))
  · symm; rw [fin_sum_add]; congr 1
    · refine Finset.sum_congr rfl (fun ν _ => ?_)
      have h1 : (Fin.castAdd r₂ ν).castSucc.1 ≤ r₁ := by
        dsimp only [Fin.val_castSucc, Fin.val_castAdd]; omega
      have h2 : (Fin.castAdd r₂ ν).succ.1 ≤ r₁ := by
        dsimp only [Fin.val_succ, Fin.val_castAdd]; omega
      simp only [pts, dif_pos h1, dif_pos h2]; rfl
    · refine Finset.sum_congr rfl (fun ν _ => ?_)
      have h2 : ¬ ((Fin.natAdd r₁ ν).succ.1 ≤ r₁) := by simp
      simp only [pts, dif_neg h2]
      by_cases hν : ν.1 = 0
      · have h1 : (Fin.natAdd r₁ ν).castSucc.1 ≤ r₁ := by simp [hν]
        rw [dif_pos h1]
        have he1 : p₁ ⟨(Fin.natAdd r₁ ν).castSucc.1, by omega⟩ = p₂ ν.castSucc := by
          have : (Fin.natAdd r₁ ν).castSucc.1 = r₁ := by simp [hν]
          simp only [this, hlast1]
          have hν0 : ν.castSucc = 0 := Fin.ext (by simp [hν]); rw [hν0, hp₂0]
        have he2 : p₂ ⟨(Fin.natAdd r₁ ν).succ.1 - r₁, by omega⟩ = p₂ ν.succ := by
          congr 1; apply Fin.ext; simp [Fin.val_succ, Fin.val_natAdd]; omega
        rw [he1, he2]
      · have h1 : ¬ ((Fin.natAdd r₁ ν).castSucc.1 ≤ r₁) := by
          simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        rw [dif_neg h1]; congr 2
        · congr 1; apply Fin.ext; dsimp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        · congr 1; apply Fin.ext; dsimp only [Fin.val_succ, Fin.val_natAdd]; omega

private lemma segVar_bddAbove {γ : ℝ → FiniteMergeTree} (hbdd : BddAbove (variationSums γ))
    {a b : ℝ} (ha : 0 ≤ a) (_ : a ≤ b) (hb : b ≤ 1) :
    BddAbove (segVarSums γ a b) := by
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, fun v hv => ?_⟩
  have h1 := segVar_concat (segVar_single_mem γ 0 a ha) hv
  have h2 := segVar_concat h1 (segVar_single_mem γ b 1 hb)
  have hmem : interleavingDist (γ 0) (γ a) + v + interleavingDist (γ b) (γ 1) ∈
      variationSums γ := by
    rcases h2 with ⟨r, pts, h0, h1', hm, heq⟩; exact ⟨r, pts, ⟨h0, h1', hm⟩, heq⟩
  linarith [hB hmem, interleavingDist_nonneg (γ 0) (γ a), interleavingDist_nonneg (γ b) (γ 1)]

private lemma partialVar_nonneg {γ : ℝ → FiniteMergeTree} (hbdd : BddAbove (variationSums γ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ partialVar γ a b :=
  le_trans (interleavingDist_nonneg (γ a) (γ b))
    (le_csSup (segVar_bddAbove hbdd ha hab hb) (segVar_single_mem γ a b hab))

private lemma dist_le_partialVar {γ : ℝ → FiniteMergeTree} (hbdd : BddAbove (variationSums γ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    interleavingDist (γ a) (γ b) ≤ partialVar γ a b :=
  le_csSup (segVar_bddAbove hbdd ha hab hb) (segVar_single_mem γ a b hab)

private lemma partialVar_self {γ : ℝ → FiniteMergeTree} (a : ℝ) :
    partialVar γ a a = 0 := by
  unfold partialVar
  have hset : ∀ v ∈ segVarSums γ a a, v ≤ 0 := by
    rintro v ⟨r, pts, h0, hr, hm, rfl⟩
    refine Finset.sum_nonpos (fun ν _ => ?_)
    have he1 : pts ν.castSucc = a :=
      le_antisymm (hr ▸ hm (Fin.le_last _)) (h0 ▸ hm (Fin.zero_le _))
    have he2 : pts ν.succ = a := le_antisymm (hr ▸ hm (Fin.le_last _)) (h0 ▸ hm (Fin.zero_le _))
    rw [he1, he2, interleavingDist_self]
  apply le_antisymm (csSup_le (segVar_nonempty γ a a le_rfl) hset)
  have hmem := segVar_single_mem γ a a le_rfl
  rw [interleavingDist_self] at hmem; exact le_csSup ⟨0, hset⟩ hmem

private lemma partialVar_add {γ : ℝ → FiniteMergeTree} (hbdd : BddAbove (variationSums γ))
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    partialVar γ a b + partialVar γ b c = partialVar γ a c := by
  have hac : a ≤ c := le_trans hab hbc
  have hba := segVar_bddAbove hbdd ha hab (le_trans hbc hc)
  have hbb := segVar_bddAbove hbdd (le_trans ha hab) hbc hc
  have hbc' := segVar_bddAbove hbdd ha hac hc
  apply le_antisymm
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨v₁, hv₁, hlt₁⟩ := exists_lt_of_lt_csSup (segVar_nonempty γ a b hab)
      (by linarith : partialVar γ a b - ε / 2 < partialVar γ a b)
    obtain ⟨v₂, hv₂, hlt₂⟩ := exists_lt_of_lt_csSup (segVar_nonempty γ b c hbc)
      (by linarith : partialVar γ b c - ε / 2 < partialVar γ b c)
    have h12 : v₁ + v₂ ≤ partialVar γ a c := le_csSup hbc' (segVar_concat hv₁ hv₂); linarith
  · refine csSup_le (segVar_nonempty γ a c hac) ?_
    rintro v ⟨r, pts, hp0, hpr, hm, rfl⟩
    let p₁ : Fin (r + 1) → ℝ := fun i => min (pts i) b
    let p₂ : Fin (r + 1) → ℝ := fun i => max (pts i) b
    have hv₁ : Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ (p₁ ν.castSucc)) (γ (p₁ ν.succ))) ∈ segVarSums γ a b :=
      ⟨r, p₁, by simp [p₁, hp0, hab], by simp [p₁, hpr, hbc],
        fun i j hij => min_le_min_right b (hm hij), rfl⟩
    have hv₂ : Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ (p₂ ν.castSucc)) (γ (p₂ ν.succ))) ∈ segVarSums γ b c :=
      ⟨r, p₂, by simp [p₂, hp0, hab], by simp [p₂, hpr, hbc],
        fun i j hij => max_le_max_right b (hm hij), rfl⟩
    have hsum : Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ))) ≤
        Finset.univ.sum (fun ν : Fin r => interleavingDist (γ (p₁ ν.castSucc)) (γ (p₁ ν.succ))) +
        Finset.univ.sum (fun ν : Fin r =>
          interleavingDist (γ (p₂ ν.castSucc)) (γ (p₂ ν.succ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun ν _ => ?_)
      have hle : pts ν.castSucc ≤ pts ν.succ := hm (Fin.castSucc_le_succ ν)
      by_cases h1 : pts ν.succ ≤ b
      · have h1' : pts ν.castSucc ≤ b := le_trans hle h1
        simp only [p₁, p₂, min_eq_left h1, min_eq_left h1', max_eq_right h1, max_eq_right h1',
          interleavingDist_self, add_zero, le_rfl]
      · by_cases h2 : b ≤ pts ν.castSucc
        · have h2' : b ≤ pts ν.succ := le_trans h2 hle
          simp only [p₁, p₂, min_eq_right h2, min_eq_right h2', max_eq_left h2, max_eq_left h2',
            interleavingDist_self, zero_add, le_rfl]
        · have hl : pts ν.castSucc ≤ b := le_of_not_ge h2
          have hr : b ≤ pts ν.succ := le_of_not_ge h1
          simp only [p₁, p₂, min_eq_left hl, min_eq_right hr, max_eq_right hl, max_eq_left hr]
          exact interleavingDist_triangle _ (γ b) _
    exact le_trans hsum (add_le_add (le_csSup hba hv₁) (le_csSup hbb hv₂))

private lemma partialVar_zero_one (γ : ℝ → FiniteMergeTree) :
    partialVar γ 0 1 = pathLength γ := by
  unfold partialVar pathLength segVarSums variationSums IsUnitPartition
  simp only [and_assoc]

private lemma strip_right_partition (γ : ℝ → FiniteMergeTree) {a s : ℝ} :
    ∀ (r : ℕ) (pts : Fin (r + 1) → ℝ),
      pts 0 = a → pts (Fin.last r) = s → Monotone pts →
      (Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ))) = 0) ∨
      ∃ (r' : ℕ) (pts' : Fin (r' + 2) → ℝ),
        pts' 0 = a ∧ pts' (Fin.last (r' + 1)) = s ∧ Monotone pts' ∧
        pts' (Fin.castSucc (Fin.last r')) < s ∧
        Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (pts' ν.castSucc)) (γ (pts' ν.succ))) =
        Finset.univ.sum (fun ν : Fin r => interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ)))
  | 0, _, _, _, _ => Or.inl (by simp)
  | r + 1, pts, h0, hr, hm => by
    by_cases hlt : pts (Fin.castSucc (Fin.last r)) < s
    · exact Or.inr ⟨r, pts, h0, hr, hm, hlt, rfl⟩
    · have heq : pts (Fin.castSucc (Fin.last r)) = s :=
        le_antisymm (hr ▸ hm (Fin.le_last _)) (not_lt.mp hlt)
      let pre : Fin (r + 1) → ℝ := fun i => pts i.castSucc
      have hsum : Finset.univ.sum (fun ν : Fin (r + 1) =>
          interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ))) =
          Finset.univ.sum (fun ν : Fin r =>
            interleavingDist (γ (pre ν.castSucc)) (γ (pre ν.succ))) := by
        rw [fin_sum_castSucc, Fin.succ_last, heq, hr, interleavingDist_self, add_zero]; rfl
      rcases strip_right_partition γ r pre h0 heq
          (fun i j hij => hm (Fin.castSucc_le_castSucc_iff.mpr hij)) with
        hz | ⟨r', pts', h0', hr', hm', hlt', he'⟩
      · exact Or.inl (hsum.trans hz)
      · exact Or.inr ⟨r', pts', h0', hr', hm', hlt', he'.trans hsum.symm⟩

private lemma strip_left_partition (γ : ℝ → FiniteMergeTree) {s b : ℝ} :
    ∀ (r : ℕ) (pts : Fin (r + 1) → ℝ),
      pts 0 = s → pts (Fin.last r) = b → Monotone pts →
      (Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ))) = 0) ∨
      ∃ (r' : ℕ) (pts' : Fin (r' + 2) → ℝ),
        pts' 0 = s ∧ pts' (Fin.last (r' + 1)) = b ∧ Monotone pts' ∧
        s < pts' (Fin.succ 0) ∧
        Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (pts' ν.castSucc)) (γ (pts' ν.succ))) =
        Finset.univ.sum (fun ν : Fin r => interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ)))
  | 0, _, _, _, _ => Or.inl (by simp)
  | r + 1, pts, h0, hr, hm => by
    by_cases hlt : s < pts (Fin.succ 0)
    · exact Or.inr ⟨r, pts, h0, hr, hm, hlt, rfl⟩
    · have heq : pts (Fin.succ 0) = s :=
        le_antisymm (le_of_not_gt hlt) (h0 ▸ hm (Fin.zero_le _))
      let suf : Fin (r + 1) → ℝ := fun i => pts i.succ
      have hsum : Finset.univ.sum (fun ν : Fin (r + 1) =>
          interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ))) =
          Finset.univ.sum (fun ν : Fin r =>
            interleavingDist (γ (suf ν.castSucc)) (γ (suf ν.succ))) := by
        rw [fin_sum_succ]
        have hfirst : interleavingDist (γ (pts (Fin.castSucc 0))) (γ (pts (Fin.succ 0))) = 0 := by
          change interleavingDist (γ (pts 0)) (γ (pts (Fin.succ 0))) = 0
          rw [h0, heq, interleavingDist_self]
        rw [hfirst, zero_add]; rfl
      rcases strip_left_partition γ r suf heq hr
          (fun i j hij => hm (Fin.succ_le_succ_iff.mpr hij)) with
        hz | ⟨r', pts', h0', hr', hm', hlt', he'⟩
      · exact Or.inl (hsum.trans hz)
      · exact Or.inr ⟨r', pts', h0', hr', hm', hlt', he'.trans hsum.symm⟩

private lemma contOn_pVar {T S : FiniteMergeTree} {k : ℕ}
    {γ : ℝ → FiniteMergeTree} (hγ : IsRectifiableCapPath T S k γ) :
    ContinuousOn (fun s => partialVar γ 0 s) (Set.Icc (0 : ℝ) 1) := by
  have hbdd := hγ.2.2.2.2
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨δ₀, hδ₀, hcont⟩ := hγ.2.2.2.1 s hs (ε / 3) (by linarith)
  have hleft : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ s' ∈ Set.Icc (0 : ℝ) s, s - s' < δ₁ →
      partialVar γ s' s < ε := by
    obtain ⟨v, ⟨r, pts, hp0, hpr, hm, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup (segVar_nonempty γ 0 s hs.1)
        (by linarith : partialVar γ 0 s - ε / 3 < partialVar γ 0 s)
    rcases strip_right_partition γ r pts hp0 hpr hm with hz |
      ⟨r', pts', hp0', hpr', hm', hlt', he'⟩
    · refine ⟨δ₀, hδ₀, fun s' hs' _ => ?_⟩
      have hadd := partialVar_add hbdd le_rfl hs'.1 hs'.2 hs.2
      have hnn := partialVar_nonneg hbdd le_rfl hs'.1 (le_trans hs'.2 hs.2)
      rw [hz] at hv; linarith
    · let u := pts' (Fin.castSucc (Fin.last r'))
      refine ⟨min δ₀ (s - u), lt_min hδ₀ (by linarith), fun s' hs' hd => ?_⟩
      have hd0 : s - s' < δ₀ := lt_of_lt_of_le hd (min_le_left _ _)
      have hus' : u < s' := by linarith [lt_of_lt_of_le hd (min_le_right _ _)]
      let q : Fin (r' + 2) → ℝ := fun i => if i = Fin.last (r' + 1) then s' else pts' i
      have hqmem : Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (q ν.castSucc)) (γ (q ν.succ))) ∈ segVarSums γ 0 s' := by
        refine ⟨r' + 1, q, ?_, if_pos rfl, ?_, rfl⟩
        · have h0ne : (0 : Fin (r' + 2)) ≠ Fin.last (r' + 1) := by
            intro hc; have := congrArg Fin.val hc; simp at this
          dsimp only [q]; rw [if_neg h0ne, hp0']
        · intro i j hij
          by_cases hj : j = Fin.last (r' + 1)
          · by_cases hi : i = Fin.last (r' + 1)
            · simp [q, hi, hj]
            · simp only [q, if_neg hi, if_pos hj]
              have hle : i ≤ Fin.castSucc (Fin.last r') := by
                apply Fin.le_def.mpr
                have := i.2
                have : i.1 ≠ r' + 1 := fun h => hi (Fin.ext h)
                simp
                omega
              exact le_trans (hm' hle) (le_of_lt hus')
          · have hi : i ≠ Fin.last (r' + 1) := fun h => hj (le_antisymm (Fin.le_last j) (h ▸ hij))
            simp only [q, if_neg hi, if_neg hj]; exact hm' hij
      have hqle : Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (q ν.castSucc)) (γ (q ν.succ))) ≤ partialVar γ 0 s' :=
        le_csSup (segVar_bddAbove hbdd le_rfl hs'.1 (le_trans hs'.2 hs.2)) hqmem
      have hdiff : Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (pts' ν.castSucc)) (γ (pts' ν.succ))) ≤
          Finset.univ.sum (fun ν : Fin (r' + 1) =>
            interleavingDist (γ (q ν.castSucc)) (γ (q ν.succ))) +
          interleavingDist (γ s') (γ s) := by
        rw [fin_sum_castSucc, fin_sum_castSucc]
        have hpre : Finset.univ.sum (fun ν : Fin r' =>
            interleavingDist (γ (pts' ν.castSucc.castSucc)) (γ (pts' ν.castSucc.succ))) =
            Finset.univ.sum (fun ν : Fin r' =>
              interleavingDist (γ (q ν.castSucc.castSucc)) (γ (q ν.castSucc.succ))) := by
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          have h1 : ν.castSucc.castSucc ≠ Fin.last (r' + 1) := by simp [Fin.ext_iff]; omega
          have h2 : ν.castSucc.succ ≠ Fin.last (r' + 1) := by simp [Fin.ext_iff]; omega
          simp only [q, if_neg h1, if_neg h2]
        rw [hpre, add_assoc]
        refine add_le_add_right ?_ _
        have h1 : (Fin.last r').castSucc ≠ Fin.last (r' + 1) := by simp [Fin.ext_iff]
        have h2 : (Fin.last r').succ = Fin.last (r' + 1) := Fin.succ_last r'
        simp only [q, if_neg h1, h2, if_pos rfl, hpr']; exact interleavingDist_triangle _ (γ s') _
      have hds : interleavingDist (γ s') (γ s) < ε / 3 := by
        refine hcont s' ⟨hs'.1, le_trans hs'.2 hs.2⟩ ?_
        rw [abs_of_nonpos (by linarith [hs'.2])]; linarith
      have hadd := partialVar_add hbdd le_rfl hs'.1 hs'.2 hs.2; rw [← he'] at hv; linarith
  have hright : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ s' ∈ Set.Icc s 1, s' - s < δ₂ →
      partialVar γ s s' < ε := by
    obtain ⟨v, ⟨r, pts, hp0, hpr, hm, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup (segVar_nonempty γ s 1 hs.2)
        (by linarith : partialVar γ s 1 - ε / 3 < partialVar γ s 1)
    rcases strip_left_partition γ r pts hp0 hpr hm with hz |
      ⟨r', pts', hp0', hpr', hm', hlt', he'⟩
    · refine ⟨δ₀, hδ₀, fun s' hs' _ => ?_⟩
      have hadd := partialVar_add hbdd hs.1 hs'.1 hs'.2 le_rfl
      have hnn := partialVar_nonneg hbdd (le_trans hs.1 hs'.1) hs'.2 le_rfl
      rw [hz] at hv; linarith
    · let u := pts' (Fin.succ 0)
      refine ⟨min δ₀ (u - s), lt_min hδ₀ (by linarith), fun s' hs' hd => ?_⟩
      have hd0 : s' - s < δ₀ := lt_of_lt_of_le hd (min_le_left _ _)
      have hs'u : s' < u := by linarith [lt_of_lt_of_le hd (min_le_right _ _)]
      let q : Fin (r' + 2) → ℝ := fun i => if i = 0 then s' else pts' i
      have hqmem : Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (q ν.castSucc)) (γ (q ν.succ))) ∈ segVarSums γ s' 1 := by
        refine ⟨r' + 1, q, if_pos rfl, ?_, ?_, rfl⟩
        · have hlne : Fin.last (r' + 1) ≠ (0 : Fin (r' + 2)) := by
            intro hc; have := congrArg Fin.val hc; simp at this
          dsimp only [q]; rw [if_neg hlne, hpr']
        · intro i j hij
          by_cases hi : i = 0
          · by_cases hj : j = 0
            · simp [q, hi, hj]
            · simp only [q, if_pos hi, if_neg hj]
              have hge : Fin.succ 0 ≤ j := by
                apply Fin.le_def.mpr
                have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
                simp
                omega
              exact le_trans (le_of_lt hs'u) (hm' hge)
          · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij) (Fin.zero_le i))
            simp only [q, if_neg hi, if_neg hj]; exact hm' hij
      have hqle : Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (q ν.castSucc)) (γ (q ν.succ))) ≤ partialVar γ s' 1 :=
        le_csSup (segVar_bddAbove hbdd (le_trans hs.1 hs'.1) hs'.2 le_rfl) hqmem
      have hdiff : Finset.univ.sum (fun ν : Fin (r' + 1) =>
          interleavingDist (γ (pts' ν.castSucc)) (γ (pts' ν.succ))) ≤
          interleavingDist (γ s) (γ s') +
          Finset.univ.sum (fun ν : Fin (r' + 1) =>
            interleavingDist (γ (q ν.castSucc)) (γ (q ν.succ))) := by
        rw [fin_sum_succ, fin_sum_succ]
        have hsuf : Finset.univ.sum (fun ν : Fin r' =>
            interleavingDist (γ (pts' ν.succ.castSucc)) (γ (pts' ν.succ.succ))) =
            Finset.univ.sum (fun ν : Fin r' =>
              interleavingDist (γ (q ν.succ.castSucc)) (γ (q ν.succ.succ))) := by
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          have h1 : ν.succ.castSucc ≠ 0 := by simp [Fin.ext_iff]
          have h2 : ν.succ.succ ≠ 0 := by simp [Fin.ext_iff]
          simp only [q, if_neg h1, if_neg h2]
        rw [hsuf, ← add_assoc]
        refine add_le_add_left ?_ _
        have h1 : (0 : Fin (r' + 1)).castSucc = 0 := rfl
        have h2 : (0 : Fin (r' + 1)).succ ≠ 0 := Fin.succ_ne_zero 0
        simp only [q, h1, if_pos rfl, if_neg h2, hp0']; exact interleavingDist_triangle _ (γ s') _
      have hds : interleavingDist (γ s) (γ s') < ε / 3 := by
        rw [interleavingDist_symm]
        refine hcont s' ⟨le_trans hs.1 hs'.1, hs'.2⟩ ?_
        rw [abs_of_nonneg (by linarith [hs'.1])]; exact hd0
      have hadd := partialVar_add hbdd hs.1 hs'.1 hs'.2 le_rfl; rw [← he'] at hv; linarith
  rcases hleft with ⟨δ₁, hδ₁, hl⟩
  rcases hright with ⟨δ₂, hδ₂, hr⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total s' s with hle | hle
  · have hadd := partialVar_add hbdd le_rfl hs'.1 hle hs.2
    have hnn := partialVar_nonneg hbdd hs'.1 hle hs.2
    have hlt := hl s' ⟨hs'.1, hle⟩
      (by rw [abs_of_nonpos (by linarith)] at hd; linarith [min_le_left δ₁ δ₂])
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hadd := partialVar_add hbdd le_rfl hs.1 hle hs'.2
    have hnn := partialVar_nonneg hbdd hs.1 hle hs'.2
    have hlt := hr s' ⟨hle, hs'.2⟩
      (by rw [abs_of_nonneg (by linarith)] at hd; linarith [min_le_right δ₁ δ₂])
    rw [abs_of_nonneg (by linarith)]; linarith

private structure RawInterleaving (T S : FiniteMergeTree) (ε : ℝ) where
  nonneg : 0 ≤ ε
  fwd : RayTree T.mat T.coph → RayTree S.mat S.coph
  bwd : RayTree S.mat S.coph → RayTree T.mat T.coph
  fwd_anc : ∀ u u', treeAnc u u' → treeAnc (fwd u) (fwd u')
  bwd_anc : ∀ v v', treeAnc v v' → treeAnc (bwd v) (bwd v')
  fwd_h : ∀ u, treeHeight (fwd u) = treeHeight u + ε
  bwd_h : ∀ v, treeHeight (bwd v) = treeHeight v + ε
  bwd_fwd : ∀ u, bwd (fwd u) = treeShift (2 * ε) (mul_nonneg zero_le_two nonneg) u
  fwd_bwd : ∀ v, fwd (bwd v) = treeShift (2 * ε) (mul_nonneg zero_le_two nonneg) v

private def rawRefl (T : FiniteMergeTree) : RawInterleaving T T 0 where
  nonneg := le_rfl
  fwd := id
  bwd := id
  fwd_anc := fun _ _ h => h
  bwd_anc := fun _ _ h => h
  fwd_h := fun u => (add_zero _).symm
  bwd_h := fun v => (add_zero _).symm
  bwd_fwd := fun u => by simpa [mul_zero] using (treeShift_zero u).symm
  fwd_bwd := fun v => by simpa [mul_zero] using (treeShift_zero v).symm

private def rawComp {T U S : FiniteMergeTree} {ε₁ ε₂ : ℝ}
    (I₁ : RawInterleaving T U ε₁) (I₂ : RawInterleaving U S ε₂) :
    RawInterleaving T S (ε₁ + ε₂) where
  nonneg := add_nonneg I₁.nonneg I₂.nonneg
  fwd := I₂.fwd ∘ I₁.fwd
  bwd := I₁.bwd ∘ I₂.bwd
  fwd_anc := fun _ _ h => I₂.fwd_anc _ _ (I₁.fwd_anc _ _ h)
  bwd_anc := fun _ _ h => I₁.bwd_anc _ _ (I₂.bwd_anc _ _ h)
  fwd_h := fun u => by simp only [Function.comp_apply, I₂.fwd_h, I₁.fwd_h]; ring
  bwd_h := fun v => by simp only [Function.comp_apply, I₁.bwd_h, I₂.bwd_h]; ring
  bwd_fwd := fun u => by
    simp only [Function.comp_apply, I₂.bwd_fwd,
      shift_comm_of_height_add I₁.bwd_anc I₁.bwd_h (2 * ε₂) (mul_nonneg zero_le_two I₂.nonneg),
      I₁.bwd_fwd, treeShift_add]
    congr 1
    ring
  fwd_bwd := fun v => by
    simp only [Function.comp_apply, I₁.fwd_bwd,
      shift_comm_of_height_add I₂.fwd_anc I₂.fwd_h (2 * ε₁) (mul_nonneg zero_le_two I₁.nonneg),
      I₂.fwd_bwd, treeShift_add]
    congr 1
    ring

private def rawCast {T S : FiniteMergeTree} {ε ε' : ℝ} (h : ε = ε')
    (I : RawInterleaving T S ε) : RawInterleaving T S ε' where
  nonneg := h ▸ I.nonneg
  fwd := I.fwd
  bwd := I.bwd
  fwd_anc := I.fwd_anc
  bwd_anc := I.bwd_anc
  fwd_h := fun u => h ▸ I.fwd_h u
  bwd_h := fun v => h ▸ I.bwd_h v
  bwd_fwd := fun u => by subst h; exact I.bwd_fwd u
  fwd_bwd := fun v => by subst h; exact I.fwd_bwd v

private def rawCongrIdx (U : ℕ → FiniteMergeTree) {a b c d : ℕ} {ε : ℝ}
    (h1 : a = b) (h2 : c = d) (I : RawInterleaving (U a) (U c) ε) :
    RawInterleaving (U b) (U d) ε :=
  h1 ▸ h2 ▸ I

private noncomputable def rawOfInterleaving {T S : FiniteMergeTree} {ε : ℝ}
    (h : IsInterleaving T S ε) : RawInterleaving T S ε :=
  let hε := h.choose
  let φ := h.choose_spec.choose
  let h1 := h.choose_spec.choose_spec
  let ψ := h1.choose
  let hp := h1.choose_spec
  ⟨hε, φ, ψ, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

private lemma rawPrefixSuffix {p : ℕ} (U : ℕ → FiniteMergeTree) {δ : ℝ}
    (step : ∀ ν, ν < p → RawInterleaving (U ν) (U (ν + 1)) δ) :
    ∃ (pre : ∀ ν, ν ≤ p → RawInterleaving (U 0) (U ν) ((ν : ℝ) * δ))
      (suf : ∀ ν, ν ≤ p → RawInterleaving (U ν) (U p) (((p - ν : ℕ) : ℝ) * δ)),
      ∀ ν (hν : ν ≤ p),
        (∀ u, (suf ν hν).fwd ((pre ν hν).fwd u) = (pre p le_rfl).fwd u) ∧
        (∀ v, (pre ν hν).bwd ((suf ν hν).bwd v) = (pre p le_rfl).bwd v) := by
  let pre : ∀ ν, ν ≤ p → RawInterleaving (U 0) (U ν) ((ν : ℝ) * δ) :=
    fun ν => Nat.recOn ν
      (fun _ => rawCast (by push_cast; ring) (rawRefl (U 0)))
      (fun ν' ih hν => rawCast (by push_cast; ring)
        (rawComp (ih (by omega)) (step ν' (by omega))))
  have hpre_step : ∀ (a b : ℕ) (heq : a + 1 = b) (hb : b ≤ p),
      (∀ u, (rawCongrIdx U rfl heq (step a (by omega))).fwd ((pre a (by omega)).fwd u) =
        (pre b hb).fwd u) ∧
      (∀ w, (pre a (by omega)).bwd ((rawCongrIdx U rfl heq (step a (by omega))).bwd w) =
        (pre b hb).bwd w) := by
    intro a b heq hb
    subst heq; exact ⟨fun _ => rfl, fun _ => rfl⟩
  let sufAux : ∀ d, d ≤ p → RawInterleaving (U (p - d)) (U p) ((d : ℝ) * δ) :=
    fun d => Nat.recOn d
      (fun _ => rawCast (by push_cast; ring) (rawRefl (U p)))
      (fun d' ih hd => rawCast (by push_cast; ring)
        (rawComp (rawCongrIdx U rfl (by omega : p - (d' + 1) + 1 = p - d')
          (step (p - (d' + 1)) (by omega))) (ih (by omega))))
  have hcomp : ∀ d (hd : d ≤ p) (hsub : p - d ≤ p),
      (∀ u, (sufAux d hd).fwd ((pre (p - d) hsub).fwd u) = (pre p le_rfl).fwd u) ∧
      (∀ v, (pre (p - d) hsub).bwd ((sufAux d hd).bwd v) = (pre p le_rfl).bwd v) := by
    intro d
    induction d with
    | zero => exact fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
    | succ d' ih =>
      intro hd hsub
      have hps := hpre_step (p - (d' + 1)) (p - d') (by omega) (by omega)
      have hih := ih (by omega) (by omega)
      exact ⟨fun u => (congrArg (sufAux d' (by omega)).fwd (hps.1 u)).trans (hih.1 u),
        fun v => (hps.2 ((sufAux d' (by omega)).bwd v)).trans (hih.2 v)⟩
  let suf : ∀ ν, ν ≤ p → RawInterleaving (U ν) (U p) (((p - ν : ℕ) : ℝ) * δ) :=
    fun ν hν => rawCongrIdx U (by omega : p - (p - ν) = ν) rfl (sufAux (p - ν) (by omega))
  have hbridge : ∀ (ν d : ℕ) (hd : d ≤ p) (hν : ν ≤ p) (he : p - d = ν),
      (∀ u, (rawCongrIdx U he rfl (sufAux d hd)).fwd ((pre ν hν).fwd u) = (pre p le_rfl).fwd u) ∧
      (∀ v, (pre ν hν).bwd ((rawCongrIdx U he rfl (sufAux d hd)).bwd v) =
        (pre p le_rfl).bwd v) := by
    intro ν d hd hν he
    subst he; exact hcomp d hd hν
  exact ⟨pre, suf, fun ν hν => hbridge ν (p - ν) (by omega) hν (by omega)⟩

private lemma grid_subdivision {T S : FiniteMergeTree} {k : ℕ}
    {γ : ℝ → FiniteMergeTree} (hγ : IsRectifiableCapPath T S k γ)
    (hL : 0 < pathLength γ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ g : ℕ → ℝ, g 0 = 0 ∧ g p = 1 ∧ (∀ ν, ν ≤ p → g ν ∈ Set.Icc (0 : ℝ) 1 ∧
        partialVar γ 0 (g ν) = (ν : ℝ) * (pathLength γ / (p : ℝ))) ∧
      (∀ ν, ν < p → g ν ≤ g (ν + 1)) := by
  let L := pathLength γ
  have hcont := contOn_pVar hγ
  have hbdd := hγ.2.2.2.2
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ (ν : ℕ) (s : ℝ), ν < p → s ∈ Set.Icc (0 : ℝ) 1 →
      partialVar γ 0 s = (ν : ℝ) * (L / (p : ℝ)) →
      ∃ s' ∈ Set.Icc s 1, partialVar γ 0 s' = ((ν + 1 : ℕ) : ℝ) * (L / (p : ℝ)) := by
    intro ν s hν hs hvs
    by_cases hlast : ν + 1 = p
    · refine ⟨1, ⟨hs.2, le_rfl⟩, ?_⟩
      rw [hlast, partialVar_zero_one]
      change L = (p : ℝ) * (L / (p : ℝ))
      field_simp
    · have htarget : ((ν + 1 : ℕ) : ℝ) * (L / (p : ℝ)) ∈
          Set.Icc (partialVar γ 0 s) (partialVar γ 0 1) := by
        rw [hvs, partialVar_zero_one]
        refine ⟨by push_cast; nlinarith [div_pos hL hp0], ?_⟩
        have hle : ((ν + 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (by omega)
        have : ((ν + 1 : ℕ) : ℝ) * (L / (p : ℝ)) ≤ (p : ℝ) * (L / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt (div_pos hL hp0))
        have hmul : (p : ℝ) * (L / (p : ℝ)) = L := by field_simp
        linarith
      exact intermediate_value_Icc hs.2
        (hcont.mono (fun x hx => ⟨le_trans hs.1 hx.1, hx.2⟩)) htarget
  let nextPt : ∀ (ν' : ℕ)
      (ih : {s : ℝ // ν' ≤ p → s ∈ Set.Icc (0 : ℝ) 1 ∧
        partialVar γ 0 s = (ν' : ℝ) * (L / (p : ℝ))}),
      {s : ℝ // ν' + 1 ≤ p → s ∈ Set.Icc (0 : ℝ) 1 ∧
        partialVar γ 0 s = ((ν' + 1 : ℕ) : ℝ) * (L / (p : ℝ))} :=
    fun ν' ih => if h : ν' + 1 ≤ p then
        let hih := ih.2 (by omega)
        let hex := hstep ν' ih.1 (by omega) hih.1 hih.2
        ⟨if ν' + 1 = p then 1 else hex.choose, fun _ => by
          split_ifs with he
          · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
            rw [partialVar_zero_one, show ((ν' + 1 : ℕ) : ℝ) = (p : ℝ) from by exact_mod_cast he]
            change L = (p : ℝ) * (L / (p : ℝ))
            field_simp
          · exact ⟨⟨le_trans hih.1.1 hex.choose_spec.1.1, hex.choose_spec.1.2⟩, hex.choose_spec.2⟩⟩
      else ⟨1, fun h' => False.elim (h h')⟩
  let build : ∀ ν : ℕ, {s : ℝ // ν ≤ p → s ∈ Set.Icc (0 : ℝ) 1 ∧
      partialVar γ 0 s = (ν : ℝ) * (L / (p : ℝ))} :=
    fun ν => Nat.recOn ν
      ⟨0, fun _ => ⟨⟨le_rfl, zero_le_one⟩, by simp [partialVar_self]⟩⟩
      nextPt
  refine ⟨fun ν => (build ν).1, rfl, ?_, fun ν hν => (build ν).2 hν, fun ν hν => ?_⟩
  · cases p with
    | zero => omega
    | succ p' =>
      change (nextPt p' (build p')).1 = 1
      dsimp only [nextPt]; rw [dif_pos le_rfl]; exact if_pos rfl
  · change (build ν).1 ≤ (nextPt ν (build ν)).1
    dsimp only [nextPt]; rw [dif_pos (by omega : ν + 1 ≤ p)]
    dsimp only
    split_ifs with he
    · exact ((build ν).2 (by omega)).1.2
    · exact (hstep ν (build ν).1 hν ((build ν).2 (by omega)).1
        ((build ν).2 (by omega)).2).choose_spec.1.1

private lemma raw_grid_cap {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    {γ : ℝ → FiniteMergeTree} (hγ : IsRectifiableCapPath
      (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k γ)
    (hL : 0 < pathLength γ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      EndpointCostLe M N σ τ (pathLength γ) ∧
      ∀ ν, ν ≤ p → ∀ Q : Finset (Fin n ⊕ Fin m),
        IsStrictAntichain (maxPathMat M N σ τ (pathLength γ)
          ((ν : ℝ) * (pathLength γ / (p : ℝ)))) Q → Q.card ≤ k := by
  let L := pathLength γ
  let δ := L / (p : ℝ)
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbdd := hγ.2.2.2.2
  obtain ⟨g, hg0, hgp, hgv, hgmono⟩ := grid_subdivision hγ hL p hp
  let U : ℕ → FiniteMergeTree := fun ν => γ (g ν)
  have hU0 : U 0 = treeOfMatrix hn M hM := by simp [U, hg0, hγ.1]
  have hUp : U p = treeOfMatrix hm N hN := by simp [U, hgp, hγ.2.1]
  have hstepI : ∀ ν, ν < p → IsInterleaving (U ν) (U (ν + 1)) δ := by
    intro ν hν; rw [← interleavingDist_le_iff]
    have h1 := hgv ν (by omega)
    have h2 := hgv (ν + 1) (by omega)
    have hadd := partialVar_add hbdd le_rfl h1.1.1 (hgmono ν hν) h2.1.2
    have hpv : partialVar γ (g ν) (g (ν + 1)) = δ := by
      rw [h1.2, h2.2] at hadd
      push_cast at hadd; linarith
    rw [← hpv]; exact dist_le_partialVar hbdd h1.1.1 (hgmono ν hν) h2.1.2
  obtain ⟨pre, suf, hcomp⟩ := rawPrefixSuffix U (fun ν hν => rawOfInterleaving (hstepI ν hν))
  have hpδ : (p : ℝ) * δ = L := by simp only [δ]; field_simp
  let Ip : RawInterleaving (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) L :=
    hU0 ▸ hUp ▸ rawCast hpδ (pre p le_rfl)
  have hσex : ∀ i : Fin n, ∃ j : Fin m,
      treeAnc (labelPt N hN j) (Ip.fwd (labelPt M hM i)) := fun i => by
    obtain ⟨y, hy, hya⟩ := exists_leaf_below (Ip.fwd (labelPt M hM i))
    obtain ⟨j, rfl⟩ := leaf_eq_labelPt hy; exact ⟨j, hya⟩
  have hτex : ∀ j : Fin m, ∃ i : Fin n,
      treeAnc (labelPt M hM i) (Ip.bwd (labelPt N hN j)) := fun j => by
    obtain ⟨x, hx, hxa⟩ := exists_leaf_below (Ip.bwd (labelPt N hN j))
    obtain ⟨i, rfl⟩ := leaf_eq_labelPt hx; exact ⟨i, hxa⟩
  choose σ hσa using hσex
  choose τ hτa using hτex
  have hcost : EndpointCostLe M N σ τ L := by
    have hφeq : ∀ (i : Fin n) (t : ℝ) (ht : M i i ≤ t),
        ∃ hjt : N (σ i) (σ i) ≤ t + L,
          Ip.fwd (rayMk M hM i t ht) = rayMk N hN (σ i) (t + L) hjt := by
      intro i t ht
      have hb : N (σ i) (σ i) ≤ M i i + L :=
        (treeAnc_height_le (hσa i)).trans (le_of_eq (Ip.fwd_h (labelPt M hM i)))
      have hjt : N (σ i) (σ i) ≤ t + L := by linarith
      refine ⟨hjt, ?_⟩
      have hle_mk : treeAnc (labelPt M hM i) (rayMk M hM i t ht) := ⟨ht, ht⟩
      have hanc := treeAnc_trans (hσa i) (Ip.fwd_anc _ _ hle_mk)
      rw [treeAnc_shift_of_height (by linarith : 0 ≤ t + L - N (σ i) (σ i)) hanc
        ((Ip.fwd_h (rayMk M hM i t ht)).trans (by change t + L = N (σ i) (σ i) + _; ring))]
      exact Quotient.sound ⟨by dsimp; ring, by dsimp; linarith⟩
    have hψeq : ∀ (j : Fin m) (t : ℝ) (ht : N j j ≤ t),
        ∃ hit : M (τ j) (τ j) ≤ t + L,
          Ip.bwd (rayMk N hN j t ht) = rayMk M hM (τ j) (t + L) hit := by
      intro j t ht
      have hb : M (τ j) (τ j) ≤ N j j + L :=
        (treeAnc_height_le (hτa j)).trans (le_of_eq (Ip.bwd_h (labelPt N hN j)))
      have hit : M (τ j) (τ j) ≤ t + L := by linarith
      refine ⟨hit, ?_⟩
      have hle_mk : treeAnc (labelPt N hN j) (rayMk N hN j t ht) := ⟨ht, ht⟩
      have hanc := treeAnc_trans (hτa j) (Ip.bwd_anc _ _ hle_mk)
      rw [treeAnc_shift_of_height (by linarith : 0 ≤ t + L - M (τ j) (τ j)) hanc
        ((Ip.bwd_h (rayMk N hN j t ht)).trans (by change t + L = M (τ j) (τ j) + _; ring))]
      exact Quotient.sound ⟨by dsimp; ring, by dsimp; linarith⟩
    refine ⟨le_of_lt hL, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
    · have hi := coph_diag_le_left hM i i'
      have hi' := coph_diag_le_right hM i i'
      obtain ⟨h1, e1⟩ := hφeq i (M i i') hi
      obtain ⟨h2, e2⟩ := hφeq i' (M i i') hi'
      have he : rayMk N hN (σ i) (M i i' + L) h1 = rayMk N hN (σ i') (M i i' + L) h2 := by
        rw [← e1, ← e2]; exact congrArg Ip.fwd (Quotient.sound ⟨rfl, le_rfl⟩)
      linarith [((rayMk_eq_iff h1 h2).mp he).2]
    · have hj := coph_diag_le_left hN j j'
      have hj' := coph_diag_le_right hN j j'
      obtain ⟨h1, e1⟩ := hψeq j (N j j') hj
      obtain ⟨h2, e2⟩ := hψeq j' (N j j') hj'
      have he : rayMk M hM (τ j) (N j j' + L) h1 = rayMk M hM (τ j') (N j j' + L) h2 := by
        rw [← e1, ← e2]; exact congrArg Ip.bwd (Quotient.sound ⟨rfl, le_rfl⟩)
      linarith [((rayMk_eq_iff h1 h2).mp he).2]
    · obtain ⟨h1, e1⟩ := hφeq i (M i i) le_rfl
      obtain ⟨h2, e2⟩ := hψeq (σ i) (M i i + L) h1
      have h3 : M i i ≤ M i i + 2 * L := by linarith
      have he : rayMk M hM (τ (σ i)) (M i i + L + L) h2 = rayMk M hM i (M i i + 2 * L) h3 := by
        rw [← e2, ← e1]; exact Ip.bwd_fwd (labelPt M hM i)
      have hle := ((rayMk_eq_iff h2 h3).mp he).2; rw [hM.1 (τ (σ i)) i] at hle; linarith
    · obtain ⟨h1, e1⟩ := hψeq j (N j j) le_rfl
      obtain ⟨h2, e2⟩ := hφeq (τ j) (N j j + L) h1
      have h3 : N j j ≤ N j j + 2 * L := by linarith
      have he : rayMk N hN (σ (τ j)) (N j j + L + L) h2 = rayMk N hN j (N j j + 2 * L) h3 := by
        rw [← e2, ← e1]; exact Ip.fwd_bwd (labelPt N hN j)
      have hle := ((rayMk_eq_iff h2 h3).mp he).2; rw [hN.1 (σ (τ j)) j] at hle; linarith
  refine ⟨σ, τ, hcost, fun ν hν Q hQ => ?_⟩
  let t := (ν : ℝ) * δ
  have ht : t ∈ Set.Icc (0 : ℝ) L := by
    refine ⟨mul_nonneg (Nat.cast_nonneg ν) (le_of_lt (div_pos hL hp0)), ?_⟩
    rw [← hpδ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hν) (le_of_lt (div_pos hL hp0))
  have htb : ((p - ν : ℕ) : ℝ) * δ = L - t := by
    rw [Nat.cast_sub hν, sub_mul, hpδ]
  have hpair : ∃ (A : RawInterleaving (treeOfMatrix hn M hM) (U ν) t)
      (B : RawInterleaving (U ν) (treeOfMatrix hm N hN) (L - t)),
      (∀ u, B.fwd (A.fwd u) = Ip.fwd u) ∧ (∀ v, A.bwd (B.bwd v) = Ip.bwd v) := by
    have htr : ∀ {X₀ X Y₀ Y W : FiniteMergeTree} (e0 : X₀ = X) (ep : Y₀ = Y)
        (P0 : RawInterleaving X₀ W t) (S0 : RawInterleaving W Y₀ (L - t))
        (P1 : RawInterleaving X₀ Y₀ L),
        (∀ u, S0.fwd (P0.fwd u) = P1.fwd u) →
        (∀ v, P0.bwd (S0.bwd v) = P1.bwd v) →
        ∃ (A : RawInterleaving X W t) (B : RawInterleaving W Y (L - t)),
          (∀ u, B.fwd (A.fwd u) = (e0 ▸ ep ▸ P1 : RawInterleaving X Y L).fwd u) ∧
          (∀ v, A.bwd (B.bwd v) = (e0 ▸ ep ▸ P1 : RawInterleaving X Y L).bwd v) := by
      intro X₀ X Y₀ Y W e0 ep P0 S0 P1 h1 h2
      subst e0; subst ep; exact ⟨P0, S0, h1, h2⟩
    exact htr hU0 hUp (pre ν hν) (rawCast htb (suf ν hν)) (rawCast hpδ (pre p le_rfl))
      (hcomp ν hν).1 (hcomp ν hν).2
  rcases hpair with ⟨A, B, hBA, hAB⟩
  let z : Fin n ⊕ Fin m → RayTree (U ν).mat (U ν).coph := fun u =>
    match u with
    | Sum.inl i => A.fwd (labelPt M hM i)
    | Sum.inr j => B.bwd (labelPt N hN j)
  have hzh : ∀ u, treeHeight (z u) = diagMaxPath M N L t u := by
    intro u
    cases u with
    | inl i => exact A.fwd_h (labelPt M hM i)
    | inr j => exact B.bwd_h (labelPt N hN j)
  have hancL : ∀ u, treeAnc (labelPt M hM (projLeft τ u)) (A.bwd (z u)) := by
    intro u
    cases u with
    | inl i =>
      dsimp only [z, projLeft]; rw [A.bwd_fwd (labelPt M hM i)]; exact treeAnc_shift _ _ _
    | inr j =>
      dsimp only [z, projLeft]; rw [hAB (labelPt N hN j)]; exact hτa j
  have hancR : ∀ u, treeAnc (labelPt N hN (projRight σ u)) (B.fwd (z u)) := by
    intro u
    cases u with
    | inl i =>
      dsimp only [z, projRight]; rw [hBA (labelPt M hM i)]; exact hσa i
    | inr j =>
      dsimp only [z, projRight]; rw [B.fwd_bwd (labelPt N hN j)]; exact treeAnc_shift _ _ _
  have common_le : ∀ {r : ℕ} {H : Fin r → Fin r → ℝ} (hH : IsCophenetic H)
      (a b : Fin r) (w : RayTree H hH),
      treeAnc (labelPt H hH a) w → treeAnc (labelPt H hH b) w → H a b ≤ treeHeight w := by
    intro r H hH a b w ha hw
    revert ha hw
    refine Quotient.inductionOn w (fun q ha hw => ?_)
    exact le_trans (hH.2.2 a b q.1.1) (max_le ha.2 (by rw [hH.1 q.1.1 b]; exact hw.2))
  have hnotanc : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ treeAnc (z u) (z v) := by
    intro u hu v hv huv hanc
    have hlt := hQ u hu v hv huv
    rw [maxPathMat_diag hcost ht u, maxPathMat_diag hcost ht v,
      maxPathMat_closed hM hN σ τ ht u v] at hlt
    have hduv : diagMaxPath M N L t u ≤ diagMaxPath M N L t v := by
      rw [← hzh u, ← hzh v]; exact treeAnc_height_le hanc
    have hMle : M (projLeft τ u) (projLeft τ v) - t ≤ diagMaxPath M N L t v := by
      have hc := (common_le hM (projLeft τ u) (projLeft τ v) (A.bwd (z v))
        (treeAnc_trans (hancL u) (A.bwd_anc _ _ hanc)) (hancL v)).trans
        (le_of_eq (A.bwd_h (z v)))
      rw [hzh v] at hc; linarith
    have hNle : N (projRight σ u) (projRight σ v) - (L - t) ≤ diagMaxPath M N L t v := by
      have hc := (common_le hN (projRight σ u) (projRight σ v) (B.fwd (z v))
        (treeAnc_trans (hancR u) (B.fwd_anc _ _ hanc)) (hancR v)).trans
        (le_of_eq (B.fwd_h (z v)))
      rw [hzh v] at hc; linarith
    have hle : max (max (diagMaxPath M N L t u) (diagMaxPath M N L t v))
        (max (M (projLeft τ u) (projLeft τ v) - t)
          (N (projRight σ u) (projRight σ v) - (L - t))) ≤
        max (diagMaxPath M N L t u) (diagMaxPath M N L t v) :=
      max_le le_rfl (le_trans (max_le hMle hNle) (le_max_right _ _))
    linarith
  have hlf : ∀ u : Fin n ⊕ Fin m,
      ∃ y : RayTree (U ν).mat (U ν).coph, IsTreeLeaf y ∧ treeAnc y (z u) :=
    fun u => exists_leaf_below (z u)
  choose y hy using hlf
  let Sset := @Finset.image _ _ (Classical.decEq _) y Q
  have hcard : Q.card = Sset.card := by
    symm
    refine @Finset.card_image_of_injOn _ _ Q y (Classical.decEq _) (fun u hu v hv hyuv => ?_)
    by_contra huv
    rcases treeAnc_up_comparable (hy u).2 (hyuv ▸ (hy v).2) with h | h
    · exact hnotanc u hu v hv huv h
    · exact hnotanc v hv u hu (Ne.symm huv) h
  rw [hcard]
  refine hγ.2.2.1 (g ν) (hgv ν hν).1 Sset (fun x hx => ?_)
  rcases (@Finset.mem_image _ _ (Classical.decEq _) y Q x).mp hx with ⟨u, _, rfl⟩
  exact (hy u).1

private lemma path_lower_bound {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    {γ : ℝ → FiniteMergeTree}
    (hγ : IsRectifiableCapPath (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k γ) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      capacityThreshold M N k σ τ ≤ pathLength γ := by
  let L := pathLength γ
  have hLnn : 0 ≤ L := by
    dsimp only [L]; rw [← partialVar_zero_one]
    exact partialVar_nonneg hγ.2.2.2.2 le_rfl zero_le_one le_rfl
  by_cases hL0 : L = 0
  · have hd0 : interleavingDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) ≤ 0 := by
      rw [← hL0, ← hγ.1, ← hγ.2.1]
      exact (dist_le_partialVar hγ.2.2.2.2 le_rfl zero_le_one le_rfl).trans
        (le_of_eq (partialVar_zero_one γ))
    obtain ⟨σ, τ, hcost⟩ := exists_leafMaps_of_isInterleaving hn hm hM hN
      ((interleavingDist_le_iff _ _ 0).mp hd0)
    refine ⟨σ, τ, ?_⟩
    rw [show pathLength γ = 0 from hL0, capacityThreshold_le_iff hk hM hN]
    refine ⟨hcost, fun t ht Q hQ => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    have hA0 := pairedLeft_dist_zero hn hM hcost
    obtain ⟨φ, ψ, _, _, haφ, _, hli, hri⟩ :=
      ((interleavingDist_eq_min_endpointCost hn (by omega) M _ hM _).2.1).mp hA0
    let Q' : Finset (Fin (n + m)) := Q.image finOfSum
    have hinj : Function.Injective (finOfSum : Fin n ⊕ Fin m → Fin (n + m)) :=
      fun u v h => by rw [← sumOfFin_finOfSum u, ← sumOfFin_finOfSum v, h]
    have hc1 : Q.card = Q'.card := (Finset.card_image_of_injective Q hinj).symm
    have hanti' : IsStrictAntichain
        (fun a b : Fin (n + m) => pairedLeft M N τ 0 (sumOfFin a) (sumOfFin b)) Q' := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      simp only [sumOfFin_finOfSum, ← maxPathMat_zero hM hN hcost]
      exact hQ u hu v hv (fun huv => hab (congrArg finOfSum huv))
    obtain ⟨SA, hSAl, hc2⟩ := antichain_card_le_leaves hanti'
    let ST := @Finset.image _ _ (Classical.decEq _) ψ SA
    have hc3 : SA.card = ST.card := by
      symm; exact @Finset.card_image_of_injOn _ _ SA ψ (Classical.decEq _)
        (fun x _ y _ hxy => by rw [← hri x, ← hri y, hxy])
    have hSTl : ∀ x ∈ ST, IsTreeLeaf x := by
      intro x hx
      rcases (@Finset.mem_image _ _ (Classical.decEq _) ψ SA x).mp hx with ⟨z, hz, rfl⟩
      intro y hy
      have h1 : treeAnc (φ y) z := by rw [← hri z]; exact (haφ y (ψ z)).mp hy
      have h2 : φ y = z := hSAl z hz _ h1; rw [← hli y, h2]
    rw [hc1, hc2, hc3]
    have hT0 : HasAtMostLeaves (treeOfMatrix hn M hM) k := hγ.1 ▸ hγ.2.2.1 0 ⟨le_rfl, zero_le_one⟩
    exact hT0 ST hSTl
  · have hLpos : 0 < L := lt_of_le_of_ne hLnn (Ne.symm hL0)
    have hseq : ∀ p : ℕ, ∃ pair : (Fin n → Fin m) × (Fin m → Fin n),
        EndpointCostLe M N pair.1 pair.2 L ∧
        ∀ ν, ν ≤ p + 1 → ∀ Q : Finset (Fin n ⊕ Fin m),
          IsStrictAntichain (maxPathMat M N pair.1 pair.2 L
            ((ν : ℝ) * (L / ((p + 1 : ℕ) : ℝ)))) Q → Q.card ≤ k := by
      intro p
      obtain ⟨σ, τ, hc, hg⟩ := raw_grid_cap hn hm hM hN hγ hLpos (p + 1) (by omega)
      exact ⟨(σ, τ), hc, hg⟩
    choose pair hpair using hseq
    obtain ⟨⟨σ, τ⟩, hinf⟩ := Finite.exists_infinite_fiber pair
    obtain ⟨p₀, hp₀⟩ := hinf.nonempty
    have hp₀eq : pair p₀ = (σ, τ) := hp₀
    have hcost : EndpointCostLe M N σ τ L := by
      have := (hpair p₀).1; rwa [hp₀eq] at this
    refine ⟨σ, τ, (capacityThreshold_le_iff hk hM hN).mpr ⟨hcost, fun t ht Q hQ => ?_⟩⟩
    by_contra hgt
    have hklt : k < Q.card := by omega
    let pairs := (Q ×ˢ Q).filter (fun ab => ab.1 ≠ ab.2)
    obtain ⟨i₀, j₀, hi₀, hj₀⟩ := exists_mixed_pair hk hklt
    have hpne : pairs.Nonempty :=
      ⟨(Sum.inl i₀, Sum.inr j₀),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₀, hj₀⟩, by simp⟩⟩
    let margin : (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m) → ℝ := fun ab =>
      maxPathMat M N σ τ L t ab.1 ab.2 -
        max (maxPathMat M N σ τ L t ab.1 ab.1) (maxPathMat M N σ τ L t ab.2 ab.2)
    let gaps := @Finset.image _ ℝ (Classical.decEq ℝ) margin pairs
    have hgne : gaps.Nonempty := hpne.image margin
    let η := gaps.min' hgne
    have hηpos : 0 < η := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases (@Finset.mem_image _ ℝ (Classical.decEq ℝ) margin pairs r).mp hr with ⟨ab, hab, rfl⟩
      rcases Finset.mem_filter.mp hab with ⟨hab1, hab2⟩
      rcases Finset.mem_product.mp hab1 with ⟨ha, hb⟩; linarith [hQ ab.1 ha ab.2 hb hab2]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * L / η)
    have hbddN : ¬ (pair ⁻¹' {(σ, τ)} ⊆ (Finset.range N₀ : Set ℕ)) := fun hsub => by
      have hfin : Finite (pair ⁻¹' {(σ, τ)}) :=
        ((Finset.finite_toSet (Finset.range N₀)).subset hsub).to_subtype
      exact not_finite (pair ⁻¹' {(σ, τ)})
    obtain ⟨p, hpmem, hpnot⟩ : ∃ p, p ∈ pair ⁻¹' {(σ, τ)} ∧ p ∉ (Finset.range N₀ : Set ℕ) := by
      by_contra hall
      exact hbddN (fun p hp => by
        by_contra hnr; exact hall ⟨p, hp, hnr⟩)
    have hpeq : pair p = (σ, τ) := hpmem
    have hpge : N₀ ≤ p := by by_contra hlt; exact hpnot (Finset.mem_range.mpr (lt_of_not_ge hlt))
    let q := p + 1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_lt : L / (q : ℝ) < η / 2 := by
      have hqgt : 2 * L / η < (q : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast (by omega : N₀ ≤ q))
      rw [div_lt_iff₀ hqpos]
      have := (div_lt_iff₀ hηpos).mp hqgt; linarith
    let ν := min q ⌊(q : ℝ) * t / L⌋₊
    have hνle : ν ≤ q := min_le_left _ _
    have hclose : |t - (ν : ℝ) * (L / (q : ℝ))| ≤ L / (q : ℝ) := by
      have hxnn : 0 ≤ (q : ℝ) * t / L := div_nonneg (mul_nonneg (le_of_lt hqpos) ht.1) hLnn
      have hfl1 : (⌊(q : ℝ) * t / L⌋₊ : ℝ) ≤ (q : ℝ) * t / L := Nat.floor_le hxnn
      have hfl2 : (q : ℝ) * t / L < (⌊(q : ℝ) * t / L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hflle : ⌊(q : ℝ) * t / L⌋₊ ≤ q := by
        have : (⌊(q : ℝ) * t / L⌋₊ : ℝ) ≤ (q : ℝ) := by
          refine le_trans hfl1 ?_
          rw [div_le_iff₀ hLpos]; nlinarith [ht.2, hqpos]
        exact_mod_cast this
      have hνeq : ν = ⌊(q : ℝ) * t / L⌋₊ := min_eq_right hflle; rw [hνeq, abs_le]
      have h1 : (⌊(q : ℝ) * t / L⌋₊ : ℝ) * (L / (q : ℝ)) ≤ t := by
        have := mul_le_mul_of_nonneg_right hfl1 (le_of_lt (div_pos hLpos hqpos))
        have hsimp : (q : ℝ) * t / L * (L / (q : ℝ)) = t := by field_simp
        linarith
      have h2 : t ≤ ((⌊(q : ℝ) * t / L⌋₊ : ℝ) + 1) * (L / (q : ℝ)) := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hfl2) (le_of_lt (div_pos hLpos hqpos))
        have hsimp : (q : ℝ) * t / L * (L / (q : ℝ)) = t := by field_simp
        linarith
      exact ⟨by linarith, by linarith⟩
    have hantiν : IsStrictAntichain (maxPathMat M N σ τ L ((ν : ℝ) * (L / (q : ℝ)))) Q := by
      intro u hu v hv huv
      have hpuv : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
      have hηle : η ≤ margin (u, v) := Finset.min'_le gaps _
        ((@Finset.mem_image _ ℝ (Classical.decEq ℝ) margin pairs _).mpr ⟨(u, v), hpuv, rfl⟩)
      have hl1 := (abs_le.mp (maxPathMat_lip M N σ τ L t ((ν : ℝ) * (L / (q : ℝ))) u v)).2
      have hl2 := (abs_le.mp (maxPathMat_lip M N σ τ L t ((ν : ℝ) * (L / (q : ℝ))) u u)).1
      have hl3 := (abs_le.mp (maxPathMat_lip M N σ τ L t ((ν : ℝ) * (L / (q : ℝ))) v v)).1
      have hmaxle : max (maxPathMat M N σ τ L ((ν : ℝ) * (L / (q : ℝ))) u u)
          (maxPathMat M N σ τ L ((ν : ℝ) * (L / (q : ℝ))) v v) ≤
          max (maxPathMat M N σ τ L t u u) (maxPathMat M N σ τ L t v v) +
            |t - (ν : ℝ) * (L / (q : ℝ))| :=
        max_le (by
          have hmu := le_max_left (maxPathMat M N σ τ L t u u) (maxPathMat M N σ τ L t v v)
          linarith) (by
          have hmv := le_max_right (maxPathMat M N σ τ L t u u) (maxPathMat M N σ τ L t v v)
          linarith)
      dsimp only [margin] at hηle; linarith
    have hcap := (hpair p).2 ν hνle Q; rw [hpeq] at hcap
    have := hcap hantiν; omega

private lemma intrDist_tri_aux {T U S : FiniteMergeTree} {k : ℕ}
    {γ₁ γ₂ : ℝ → FiniteMergeTree}
    (h₁ : IsRectifiableCapPath T U k γ₁) (h₂ : IsRectifiableCapPath U S k γ₂) :
    ∃ γ : ℝ → FiniteMergeTree,
      IsRectifiableCapPath T S k γ ∧ pathLength γ ≤ pathLength γ₁ + pathLength γ₂ := by
  let γ : ℝ → FiniteMergeTree := fun s =>
    @ite _ (s ≤ 1 / 2) (Classical.propDecidable _) (γ₁ (2 * s)) (γ₂ (2 * s - 1))
  have hγhalf : γ (1 / 2) = U := by
    dsimp only [γ]; rw [if_pos le_rfl]; norm_num; exact h₁.2.1
  have h0 : γ 0 = T := by
    dsimp only [γ]; rw [if_pos (by norm_num)]; norm_num; exact h₁.1
  have h1 : γ 1 = S := by
    dsimp only [γ]; rw [if_neg (by norm_num)]; norm_num; exact h₂.2.1
  have hl : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasAtMostLeaves (γ s) k := by
    intro s hs; dsimp only [γ]
    split_ifs with h
    · exact h₁.2.2.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · exact h₂.2.2.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Set.Icc (0 : ℝ) 1, |s' - s| < δ →
        interleavingDist (γ s') (γ s) < ε := by
    intro s hs ε hε
    by_cases hlt : s < 1 / 2
    · obtain ⟨δ₁, hδ₁, hc₁⟩ := h₁.2.2.2.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩ ε hε
      refine ⟨min (δ₁ / 2) (1 / 2 - s), lt_min (by linarith) (by linarith), fun s' hs' hd => ?_⟩
      have hs'le : s' ≤ 1 / 2 := by
        have := lt_of_lt_of_le hd (min_le_right _ _); linarith [(abs_lt.mp this).2]
      have hd1 : |2 * s' - 2 * s| < δ₁ := by
        have := lt_of_lt_of_le hd (min_le_left _ _)
        rw [show 2 * s' - 2 * s = 2 * (s' - s) by ring, abs_mul, abs_of_pos two_pos]; linarith
      dsimp only [γ]; rw [if_pos hs'le, if_pos (le_of_lt hlt)]
      exact hc₁ (2 * s') ⟨by linarith [hs'.1], by linarith⟩ hd1
    · by_cases hgt : 1 / 2 < s
      · obtain ⟨δ₂, hδ₂, hc₂⟩ :=
          h₂.2.2.2.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ ε hε
        refine ⟨min (δ₂ / 2) (s - 1 / 2), lt_min (by linarith) (by linarith), fun s' hs' hd => ?_⟩
        have hs'gt : ¬ (s' ≤ 1 / 2) := by
          have := lt_of_lt_of_le hd (min_le_right _ _); linarith [(abs_lt.mp this).1]
        have hd2 : |(2 * s' - 1) - (2 * s - 1)| < δ₂ := by
          have := lt_of_lt_of_le hd (min_le_left _ _)
          rw [show (2 * s' - 1) - (2 * s - 1) = 2 * (s' - s) by ring, abs_mul, abs_of_pos two_pos]
          linarith
        dsimp only [γ]; rw [if_neg hs'gt, if_neg (not_le.mpr hgt)]
        exact hc₂ (2 * s' - 1) ⟨by linarith, by linarith [hs'.2]⟩ hd2
      · have heq : s = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        obtain ⟨δ₁, hδ₁, hc₁⟩ := h₁.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩ ε hε
        obtain ⟨δ₂, hδ₂, hc₂⟩ := h₂.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ ε hε
        refine ⟨min δ₁ δ₂ / 2, by positivity, fun s' hs' hd => ?_⟩
        rw [hγhalf]; dsimp only [γ]
        split_ifs with h
        · rw [← h₁.2.1]
          refine hc₁ (2 * s') ⟨by linarith [hs'.1], by linarith⟩ ?_
          have : |s' - 1 / 2| < δ₁ / 2 := lt_of_lt_of_le hd (by linarith [min_le_left δ₁ δ₂])
          rw [show 2 * s' - 1 = 2 * (s' - 1 / 2) by ring, abs_mul, abs_of_pos two_pos]; linarith
        · rw [← h₂.1]
          refine hc₂ (2 * s' - 1) ⟨by linarith, by linarith [hs'.2]⟩ ?_
          have : |s' - 1 / 2| < δ₂ / 2 := lt_of_lt_of_le hd (by linarith [min_le_right δ₁ δ₂])
          rw [show 2 * s' - 1 - 0 = 2 * (s' - 1 / 2) by ring, abs_mul, abs_of_pos two_pos]
          linarith
  have hvar : ∀ v ∈ variationSums γ, v ≤ pathLength γ₁ + pathLength γ₂ := by
    rintro v ⟨r, pts, ⟨hp0, hpr, hm⟩, rfl⟩
    let p₁ : Fin (r + 1) → ℝ := fun i => 2 * min (pts i) (1 / 2)
    let p₂ : Fin (r + 1) → ℝ := fun i => 2 * max (pts i) (1 / 2) - 1
    have hv₁ : Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ₁ (p₁ ν.castSucc)) (γ₁ (p₁ ν.succ))) ≤ pathLength γ₁ :=
      le_csSup h₁.2.2.2.2 ⟨r, p₁, ⟨by simp [p₁, hp0], by norm_num [p₁, hpr],
        fun i j hij => mul_le_mul_of_nonneg_left (min_le_min_right _ (hm hij)) zero_le_two⟩, rfl⟩
    have hv₂ : Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ₂ (p₂ ν.castSucc)) (γ₂ (p₂ ν.succ))) ≤ pathLength γ₂ :=
      le_csSup h₂.2.2.2.2 ⟨r, p₂, ⟨by norm_num [p₂, hp0], by norm_num [p₂, hpr],
        fun i j hij => sub_le_sub_right
          (mul_le_mul_of_nonneg_left (max_le_max_right _ (hm hij)) zero_le_two) 1⟩, rfl⟩
    have hge1 : ∀ x : ℝ, 1 / 2 ≤ x → γ x = γ₂ (2 * x - 1) := by
      intro x hx
      by_cases he : x = 1 / 2
      · subst he; rw [hγhalf]; norm_num; exact h₂.1.symm
      · dsimp only [γ]; rw [if_neg (fun h => he (le_antisymm h hx))]
    have hle1 : ∀ x : ℝ, x ≤ 1 / 2 → γ x = γ₁ (2 * x) := by
      intro x hx; dsimp only [γ]; exact if_pos hx
    have hsum : Finset.univ.sum (fun ν : Fin r =>
        interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ))) ≤
        Finset.univ.sum (fun ν : Fin r =>
          interleavingDist (γ₁ (p₁ ν.castSucc)) (γ₁ (p₁ ν.succ))) +
        Finset.univ.sum (fun ν : Fin r =>
          interleavingDist (γ₂ (p₂ ν.castSucc)) (γ₂ (p₂ ν.succ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun ν _ => ?_)
      have hle : pts ν.castSucc ≤ pts ν.succ := hm (Fin.castSucc_le_succ ν)
      by_cases ha : pts ν.succ ≤ 1 / 2
      · have ha' : pts ν.castSucc ≤ 1 / 2 := le_trans hle ha; rw [hle1 _ ha', hle1 _ ha]
        simp only [p₁, p₂, min_eq_left ha', min_eq_left ha, max_eq_right ha', max_eq_right ha,
          interleavingDist_self, add_zero, le_rfl]
      · by_cases hb : 1 / 2 ≤ pts ν.castSucc
        · have hb' : 1 / 2 ≤ pts ν.succ := le_trans hb hle; rw [hge1 _ hb, hge1 _ hb']
          simp only [p₁, p₂, min_eq_right hb, min_eq_right hb', max_eq_left hb, max_eq_left hb',
            interleavingDist_self, zero_add, le_rfl]
        · have ha' : pts ν.castSucc ≤ 1 / 2 := le_of_not_ge hb
          have hb' : 1 / 2 ≤ pts ν.succ := le_of_not_ge ha
          refine le_trans (interleavingDist_triangle _ (γ (1 / 2)) _) ?_
          rw [hle1 _ ha', hge1 _ hb']
          simp only [p₁, p₂, min_eq_left ha', min_eq_right hb', max_eq_right ha', max_eq_left hb']
          have he1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          have he2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
          rw [he2, he1, hγhalf, h₁.2.1, h₂.1]
    exact le_trans hsum (add_le_add hv₁ hv₂)
  have hne : (variationSums γ).Nonempty :=
    ⟨_, 1, fun i => if i.1 = 0 then 0 else 1,
      ⟨rfl, rfl, fun i j (hij : i.1 ≤ j.1) => by
        dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega⟩, rfl⟩
  exact ⟨γ, ⟨h0, h1, hl, hc, ⟨_, hvar⟩⟩, csSup_le hne hvar⟩

private lemma intrDist_tri_ne {T U S : FiniteMergeTree} {k : ℕ}
    (h1 : {L : ℝ | ∃ γ, IsRectifiableCapPath T U k γ ∧ L = pathLength γ}.Nonempty)
    (h2 : {L : ℝ | ∃ γ, IsRectifiableCapPath U S k γ ∧ L = pathLength γ}.Nonempty) :
    intrinsicDist T S k ≤ intrinsicDist T U k + intrinsicDist U S k := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨_, ⟨γ₁, hγ₁, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt h1
    (by linarith : intrinsicDist T U k < intrinsicDist T U k + ε / 2)
  obtain ⟨_, ⟨γ₂, hγ₂, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt h2
    (by linarith : intrinsicDist U S k < intrinsicDist U S k + ε / 2)
  obtain ⟨γ, hγ, hlen⟩ := intrDist_tri_aux hγ₁ hγ₂
  have hle : intrinsicDist T S k ≤ pathLength γ := csInf_le ⟨0, fun _ h => by
    rcases h with ⟨ζ, hζ, rfl⟩; rw [← partialVar_zero_one]
    exact partialVar_nonneg hζ.2.2.2.2 le_rfl zero_le_one le_rfl⟩ ⟨γ, hγ, rfl⟩
  linarith

/-- Normal form, geodesic realization, and exact leaf-map formula for the intrinsic leaf-constrained
interleaving distance: for every `k ≥ max(n, m)`, `d_k(T, S)` equals the attained minimum
`min_{σ, τ} Λ_k(σ, τ)`, satisfies `d_I(T, S) ≤ d_k(T, S)`, equals `d_I(T, S)` whenever
`n + m - 1 ≤ k`, is antitone in `k`, and is realized by a constant-speed `d_k`-geodesic path in
`MT_k` of `d_I`-length `d_k(T, S)`. -/
theorem normal_form_and_intrinsicDist_formula {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N) :
    let T := treeOfMatrix hn M hM
    let S := treeOfMatrix hm N hN
    (∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      intrinsicDist T S k = capacityThreshold M N k σ τ ∧
      ∀ σ' τ', intrinsicDist T S k ≤ capacityThreshold M N k σ' τ') ∧
    (∃ γ : ℝ → FiniteMergeTree,
      IsRectifiableCapPath T S k γ ∧
      pathLength γ = intrinsicDist T S k ∧
      ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
        intrinsicDist (γ s₁) (γ s₂) k = |s₁ - s₂| * intrinsicDist T S k) ∧
    interleavingDist T S ≤ intrinsicDist T S k ∧
    (∀ k' : ℕ, k ≤ k' → intrinsicDist T S k' ≤ intrinsicDist T S k) ∧
    (n + m - 1 ≤ k → intrinsicDist T S k = interleavingDist T S) := by
  intro T S
  have hne : Nonempty ((Fin n → Fin m) × (Fin m → Fin n)) := nonempty_leafMaps hn hm
  obtain ⟨⟨σ, τ⟩, _, hmin⟩ :=
    (Finset.univ : Finset ((Fin n → Fin m) × (Fin m → Fin n))).exists_min_image
      (fun p => capacityThreshold M N k p.1 p.2) (@Finset.univ_nonempty _ _ hne)
  let L := capacityThreshold M N k σ τ
  have hfeas : CapFeasible M N k σ τ L := capacityThreshold_self hk hM hN σ τ
  obtain ⟨γ, hγ, hlen, hsub⟩ := exists_maxPath_capPath hn hm hk hM hN hfeas
  have hbdd : BddBelow {v : ℝ | ∃ ζ, IsRectifiableCapPath T S k ζ ∧ v = pathLength ζ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← partialVar_zero_one]; exact partialVar_nonneg hζ.2.2.2.2 le_rfl zero_le_one le_rfl
  have hle : intrinsicDist T S k ≤ pathLength γ := csInf_le hbdd ⟨γ, hγ, rfl⟩
  have hge : L ≤ intrinsicDist T S k := by
    refine le_csInf ⟨pathLength γ, γ, hγ, rfl⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨σ', τ', hle'⟩ := path_lower_bound hn hm hk hM hN hζ
    exact le_trans (hmin (σ', τ') (Finset.mem_univ _)) hle'
  have heq : intrinsicDist T S k = L := le_antisymm (le_trans hle hlen) hge
  have hplen : pathLength γ = L := le_antisymm hlen (le_trans hge hle)
  have hdIle : interleavingDist T S ≤ intrinsicDist T S k := by
    rw [heq]
    have h1 := ((interleavingDist_eq_min_endpointCost hn hm M N hM hN
      ).2.2.1).choose_spec.choose_spec.2 σ τ
    exact le_trans h1 (capacityThreshold_eq_witnessThreshold hk M N hM hN σ τ).2.1
  have hgeo : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      intrinsicDist (γ s₁) (γ s₂) k = |s₁ - s₂| * L := by
    have hord : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
        intrinsicDist (γ a) (γ b) k = (b - a) * L := by
      intro a ha b hb hab
      have hub : intrinsicDist (γ a) (γ b) k ≤ (b - a) * L := by
        have := (hsub a ha b hb).2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at this; linarith
      apply le_antisymm hub
      have h0a : intrinsicDist (γ 0) (γ a) k ≤ a * L := by
        have := (hsub 0 ⟨le_rfl, zero_le_one⟩ a ha).2
        rw [abs_sub_comm, sub_zero, abs_of_nonneg ha.1] at this; linarith
      have hb1 : intrinsicDist (γ b) (γ 1) k ≤ (1 - b) * L := by
        have := (hsub b hb 1 ⟨zero_le_one, le_rfl⟩).2
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hb.2])] at this; linarith
      have hne_seg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          {x : ℝ | ∃ η, IsRectifiableCapPath (γ u) (γ v) k η ∧ x = pathLength η}.Nonempty := by
        intro u hu v hv
        let η : ℝ → FiniteMergeTree := fun r => γ ((1 - r) * u + r * v)
        have hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) * u + r * v ∈ Set.Icc (0 : ℝ) 1 :=
          fun r hr => ⟨by nlinarith [hr.1, hr.2, hu.1, hv.1],
            by nlinarith [hr.1, hr.2, hu.2, hv.2]⟩
        have hvη : ∀ x ∈ variationSums η, x ≤ L * |u - v| := by
          rintro x ⟨r, pts, ⟨hp0, hpr, hmo⟩, rfl⟩
          have hpt : ∀ ν : Fin (r + 1), pts ν ∈ Set.Icc (0 : ℝ) 1 := fun ν =>
            ⟨hp0 ▸ hmo (Fin.zero_le ν), hpr ▸ hmo (Fin.le_last ν)⟩
          calc Finset.univ.sum (fun ν : Fin r =>
                interleavingDist (η (pts ν.castSucc)) (η (pts ν.succ)))
              ≤ Finset.univ.sum (fun ν : Fin r =>
                  L * |u - v| * (pts ν.succ - pts ν.castSucc)) := by
                refine Finset.sum_le_sum (fun ν _ => ?_)
                have h1 := (hsub _ (hm _ (hpt ν.castSucc)) _ (hm _ (hpt ν.succ))).1
                have hge : 0 ≤ pts ν.succ - pts ν.castSucc :=
                  sub_nonneg.mpr (hmo (Fin.castSucc_le_succ ν))
                rw [show ((1 - pts ν.castSucc) * u + pts ν.castSucc * v) -
                    ((1 - pts ν.succ) * u + pts ν.succ * v) =
                    (u - v) * (pts ν.succ - pts ν.castSucc) by ring,
                  abs_mul, abs_of_nonneg hge] at h1
                linarith
            _ = L * |u - v| * Finset.univ.sum (fun ν : Fin r => pts ν.succ - pts ν.castSucc) := by
                rw [finset_mul_sum]
            _ = L * |u - v| := by
                let f : ℕ → ℝ := fun idx => if h : idx < r + 1 then pts ⟨idx, h⟩ else 1
                have htel := sum_telescope f r
                have hs : Finset.univ.sum (fun ν : Fin r => pts ν.succ - pts ν.castSucc) =
                    Finset.univ.sum (fun ν : Fin r => f (ν.1 + 1) - f ν.1) :=
                  Finset.sum_congr rfl (fun ν _ => by
                    simp only [f, dif_pos (by omega : ν.1 + 1 < r + 1),
                      dif_pos (by omega : ν.1 < r + 1)]; rfl)
                rw [hs, htel]
                simp only [f, dif_pos (by omega : r < r + 1), dif_pos (by omega : 0 < r + 1)]
                change L * |u - v| * (pts (Fin.last r) - pts 0) = _
                rw [hpr, hp0]; ring
        refine ⟨pathLength η, η, ⟨by simp [η], by simp [η],
          fun r hr => hγ.2.2.1 _ (hm r hr), ?_, ⟨L * |u - v|, hvη⟩⟩, rfl⟩
        intro r hr ε hε
        have hLnn : 0 ≤ L := hfeas.1.1
        let K := L * |u - v| + 1
        have hK : 0 < K := by positivity
        refine ⟨ε / K, div_pos hε hK, fun r' hr' hd => ?_⟩
        have h1 := (hsub _ (hm r' hr') _ (hm r hr)).1
        rw [show ((1 - r') * u + r' * v) - ((1 - r) * u + r * v) =
            -(u - v) * (r' - r) by ring, abs_mul, abs_neg] at h1
        have h2 : K * |r' - r| < ε := (lt_div_iff₀' hK).mp hd
        have : L * |u - v| ≤ K := by simp [K]
        nlinarith [abs_nonneg (r' - r)]
      have htri1 := intrDist_tri_ne
        (hne_seg 0 ⟨le_rfl, zero_le_one⟩ a ha) (hne_seg a ha 1 ⟨zero_le_one, le_rfl⟩)
      have htri2 := intrDist_tri_ne
        (hne_seg a ha b hb) (hne_seg b hb 1 ⟨zero_le_one, le_rfl⟩)
      rw [hγ.1, hγ.2.1] at htri1; rw [hγ.1] at h0a; rw [hγ.2.1] at hb1 htri2
      have hLeq : intrinsicDist T S k = L := heq
      have hlin : a * L + (b - a) * L + (1 - b) * L = L := by ring
      linarith
    intro s₁ hs₁ s₂ hs₂
    rcases le_total s₁ s₂ with h12 | h21
    · rw [hord s₁ hs₁ s₂ hs₂ h12, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    · have hsym : intrinsicDist (γ s₁) (γ s₂) k = intrinsicDist (γ s₂) (γ s₁) k := by
        have hrev : ∀ A B : FiniteMergeTree, intrinsicDist A B k = intrinsicDist B A k := by
          intro A B
          unfold intrinsicDist; congr 1
          ext v
          let flip : (ℝ → FiniteMergeTree) → (ℝ → FiniteMergeTree) := fun ζ s => ζ (1 - s)
          have hfl : ∀ {X Y} {ζ}, IsRectifiableCapPath X Y k ζ →
              IsRectifiableCapPath Y X k (flip ζ) ∧ pathLength (flip ζ) = pathLength ζ := by
            intro X Y ζ hζ
            have hvs : variationSums (flip ζ) = variationSums ζ := by
              ext x
              constructor <;> rintro ⟨r, pts, ⟨hp0, hpr, hmo⟩, rfl⟩
              · let q : Fin (r + 1) → ℝ := fun i => 1 - pts i.rev
                refine ⟨r, q, ⟨by simp [q, hpr], by simp [q, hp0],
                  fun i j hij => sub_le_sub_left (hmo (Fin.rev_le_rev.mpr hij)) 1⟩, ?_⟩
                symm
                refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) (fun ν _ => ?_)
                simp only [q, flip, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]
                exact interleavingDist_symm _ _
              · let q : Fin (r + 1) → ℝ := fun i => 1 - pts i.rev
                refine ⟨r, q, ⟨by simp [q, hpr], by simp [q, hp0],
                  fun i j hij => sub_le_sub_left (hmo (Fin.rev_le_rev.mpr hij)) 1⟩, ?_⟩
                symm
                refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) (fun ν _ => ?_)
                simp only [q, flip, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ,
                  sub_sub_cancel]
                exact interleavingDist_symm _ _
            refine ⟨⟨by simp [flip, hζ.2.1], by simp [flip, hζ.1],
              fun s hs => hζ.2.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
              fun s hs ε hε => by
                obtain ⟨δ, hδ, hc⟩ :=
                  hζ.2.2.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ε hε
                exact ⟨δ, hδ, fun s' hs' hd => hc (1 - s')
                  ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
                  (by rw [show (1 - s') - (1 - s) = -(s' - s) by ring, abs_neg]; exact hd)⟩,
              hvs ▸ hζ.2.2.2.2⟩, by unfold pathLength; rw [hvs]⟩
          constructor
          · rintro ⟨ζ, hζ, rfl⟩
            exact ⟨flip ζ, (hfl hζ).1, (hfl hζ).2.symm⟩
          · rintro ⟨ζ, hζ, rfl⟩
            exact ⟨flip ζ, (hfl hζ).1, (hfl hζ).2.symm⟩
        exact hrev _ _
      rw [hsym, hord s₂ hs₂ s₁ hs₁ h21, abs_of_nonneg (sub_nonneg.mpr h21)]
  refine ⟨⟨σ, τ, heq, fun σ' τ' => heq ▸ hmin (σ', τ') (Finset.mem_univ _)⟩,
    ⟨γ, hγ, heq ▸ hplen, fun s₁ hs₁ s₂ hs₂ => heq ▸ hgeo s₁ hs₁ s₂ hs₂⟩,
    hdIle, ?_, ?_⟩
  · intro k' hk'
    have hγ' : IsRectifiableCapPath T S k' γ :=
      ⟨hγ.1, hγ.2.1, fun s hs S' hS' => le_trans (hγ.2.2.1 s hs S' hS') hk',
        hγ.2.2.2.1, hγ.2.2.2.2⟩
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨γ, hγ', rfl⟩) (le_of_eq (heq ▸ hplen))
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← partialVar_zero_one]; exact partialVar_nonneg hζ.2.2.2.2 le_rfl zero_le_one le_rfl
  · intro hklarge
    apply le_antisymm _ hdIle
    obtain ⟨i₀, _, hi₀min⟩ := (Finset.univ : Finset (Fin n)).exists_min_image
      (fun i => M i i) (@Finset.univ_nonempty _ _ ⟨⟨0, by omega⟩⟩)
    have hi₀ : IsLowestLeaf M i₀ := fun i => hi₀min i (Finset.mem_univ i)
    obtain ⟨σ₀, τ₀, hfix, hdIeq⟩ :=
      (interleavingDist_eq_min_endpointCost hn hm M N hM hN).2.2.2 i₀ hi₀
    have hcap0 := cap_eq_cost_of_mutual hk hM hN {i₀}
      (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hfix) (by simpa using hklarge)
    calc intrinsicDist T S k ≤ capacityThreshold M N k σ₀ τ₀ :=
          heq ▸ hmin (σ₀, τ₀) (Finset.mem_univ _)
      _ = endpointCost M N σ₀ τ₀ := hcap0
      _ = interleavingDist T S := hdIeq.symm

private lemma intrinsicDist_eq_min_cap {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k =
        capacityThreshold M N k σ τ ∧
      ∀ σ' τ', intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ≤
        capacityThreshold M N k σ' τ' :=
  (normal_form_and_intrinsicDist_formula hn hm hk M N hM hN).1

private lemma anchoredDist_attained {n m : ℕ} (hm : 1 ≤ m)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (k : ℕ) (i₀ : Fin n) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      τ (σ i₀) = i₀ ∧ anchoredDist M N k i₀ = capacityThreshold M N k σ τ ∧
      ∀ σ' τ', τ' (σ' i₀) = i₀ → anchoredDist M N k i₀ ≤ capacityThreshold M N k σ' τ' := by
  let S := {p : (Fin n → Fin m) × (Fin m → Fin n) // p.2 (p.1 i₀) = i₀}
  have hne : Nonempty S := ⟨⟨(fun _ => ⟨0, by omega⟩, fun _ => i₀), rfl⟩⟩
  have hfin : Set.Finite {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      τ (σ i₀) = i₀ ∧ L = capacityThreshold M N k σ τ} := by
    have hr : {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
        τ (σ i₀) = i₀ ∧ L = capacityThreshold M N k σ τ} =
        Set.range (fun x : S => capacityThreshold M N k x.1.1 x.1.2) := by
      ext L
      exact ⟨fun ⟨σ, τ, h, he⟩ => ⟨⟨(σ, τ), h⟩, he.symm⟩,
        fun ⟨⟨⟨σ, τ⟩, h⟩, he⟩ => ⟨σ, τ, h, he.symm⟩⟩
    rw [hr]; exact Set.finite_range _
  let F := hfin.toFinset
  have hFne : F.Nonempty :=
    ⟨_, hfin.mem_toFinset.mpr ⟨hne.some.1.1, hne.some.1.2, hne.some.2, rfl⟩⟩
  have heq : anchoredDist M N k i₀ = F.min' hFne := by
    unfold anchoredDist
    apply le_antisymm
    · exact csInf_le hfin.bddBelow (hfin.mem_toFinset.mp (Finset.min'_mem F hFne))
    · exact le_csInf ⟨_, hfin.mem_toFinset.mp (Finset.min'_mem F hFne)⟩
        (fun L hL => Finset.min'_le F L (hfin.mem_toFinset.mpr hL))
  obtain ⟨σ, τ, hfix, hval⟩ := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  refine ⟨σ, τ, hfix, heq.trans hval, fun σ' τ' h' => ?_⟩
  rw [heq]; exact Finset.min'_le F _ (hfin.mem_toFinset.mpr ⟨σ', τ', h', rfl⟩)

private lemma imageAnchoredDist_attained {n m : ℕ} (hm : 1 ≤ m)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (k : ℕ) (i₀ : Fin n) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      (∃ j, τ j = i₀) ∧ imageAnchoredDist M N k i₀ = capacityThreshold M N k σ τ ∧
      ∀ σ' τ', (∃ j, τ' j = i₀) → imageAnchoredDist M N k i₀ ≤ capacityThreshold M N k σ' τ' := by
  let S := {p : (Fin n → Fin m) × (Fin m → Fin n) // ∃ j, p.2 j = i₀}
  have hne : Nonempty S := ⟨⟨(fun _ => ⟨0, by omega⟩, fun _ => i₀), ⟨⟨0, by omega⟩, rfl⟩⟩⟩
  have hfin : Set.Finite {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      (∃ j, τ j = i₀) ∧ L = capacityThreshold M N k σ τ} := by
    have hr : {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
        (∃ j, τ j = i₀) ∧ L = capacityThreshold M N k σ τ} =
        Set.range (fun x : S => capacityThreshold M N k x.1.1 x.1.2) := by
      ext L
      exact ⟨fun ⟨σ, τ, h, he⟩ => ⟨⟨(σ, τ), h⟩, he.symm⟩,
        fun ⟨⟨⟨σ, τ⟩, h⟩, he⟩ => ⟨σ, τ, h, he.symm⟩⟩
    rw [hr]; exact Set.finite_range _
  let F := hfin.toFinset
  have hFne : F.Nonempty :=
    ⟨_, hfin.mem_toFinset.mpr ⟨hne.some.1.1, hne.some.1.2, hne.some.2, rfl⟩⟩
  have heq : imageAnchoredDist M N k i₀ = F.min' hFne := by
    unfold imageAnchoredDist
    apply le_antisymm
    · exact csInf_le hfin.bddBelow (hfin.mem_toFinset.mp (Finset.min'_mem F hFne))
    · exact le_csInf ⟨_, hfin.mem_toFinset.mp (Finset.min'_mem F hFne)⟩
        (fun L hL => Finset.min'_le F L (hfin.mem_toFinset.mpr hL))
  obtain ⟨σ, τ, him, hval⟩ := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  refine ⟨σ, τ, him, heq.trans hval, fun σ' τ' h' => ?_⟩
  rw [heq]; exact Finset.min'_le F _ (hfin.mem_toFinset.mpr ⟨σ', τ', h', rfl⟩)

private lemma intr_le_img_le_anch {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N) (i₀ : Fin n) :
    intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ≤
      imageAnchoredDist M N k i₀ ∧
    imageAnchoredDist M N k i₀ ≤ anchoredDist M N k i₀ := by
  obtain ⟨_, _, _, hmin⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
  obtain ⟨σ₁, τ₁, _, he1, hmin1⟩ := imageAnchoredDist_attained hm M N k i₀
  obtain ⟨σ₂, τ₂, hfix2, he2, _⟩ := anchoredDist_attained hm M N k i₀
  exact ⟨he1 ▸ hmin σ₁ τ₁, he2 ▸ hmin1 σ₂ τ₂ ⟨σ₂ i₀, hfix2⟩⟩

private lemma endpointCost_mem_candidate {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    endpointCost M N σ τ ∈ candidateFinset M N := by
  have hd : ∀ i₁ i₂ j₁ j₂, |M i₁ i₂ - N j₁ j₂| ∈ candidateFinset M N :=
    fun i₁ i₂ j₁ j₂ => (@Finset.mem_union ℝ (Classical.decEq ℝ) _ _ _).mpr
      (Or.inl (Finset.mem_image.mpr ⟨((i₁, i₂), (j₁, j₂)), Finset.mem_univ _, rfl⟩))
  have hs : ∀ i₁ i₂ j₁ j₂,
      (M i₁ i₂ - M i₁ i₁) / 2 + (N j₁ j₂ - N j₁ j₁) / 2 ∈ candidateFinset M N :=
    fun i₁ i₂ j₁ j₂ => (@Finset.mem_union ℝ (Classical.decEq ℝ) _ _ _).mpr
      (Or.inr (Finset.mem_image.mpr ⟨((i₁, i₂), (j₁, j₂)), Finset.mem_univ _, rfl⟩))
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin m := ⟨0, by omega⟩
  let E := endpointCost M N σ τ
  have hE := endpointCost_self M N σ τ
  let F := @Finset.filter ℝ (· ≤ E) (fun _ => Classical.propDecidable _) (candidateFinset M N)
  let mf := fun x => @Finset.mem_filter ℝ (· ≤ E) (fun _ => Classical.propDecidable _)
    (candidateFinset M N) x
  have h0c : (0 : ℝ) ∈ candidateFinset M N := by simpa using hs i0 i0 j0 j0
  let B := F.max' ⟨0, (mf 0).mpr ⟨h0c, hE.1⟩⟩
  have hF : ∀ x ∈ candidateFinset M N, x ≤ E → x ≤ B :=
    fun x hx hle => Finset.le_max' F x ((mf x).mpr ⟨hx, hle⟩)
  have h0B : 0 ≤ B := hF 0 h0c hE.1
  have hEB : E ≤ B := endpointCost_le_iff.mpr
    ⟨h0B, fun i i' => by
        by_cases h : 0 ≤ N (σ i) (σ i') - M i i'
        · have he : |M i i' - N (σ i) (σ i')| = N (σ i) (σ i') - M i i' := by
            rw [abs_sub_comm, abs_of_nonneg h]
          exact he ▸ hF _ (hd i i' (σ i) (σ i')) (he.symm ▸ hE.2.1 i i')
        · linarith,
      fun j j' => by
        by_cases h : 0 ≤ M (τ j) (τ j') - N j j'
        · have he : |M (τ j) (τ j') - N j j'| = M (τ j) (τ j') - N j j' := abs_of_nonneg h
          exact he ▸ hF _ (hd (τ j) (τ j') j j') (he.symm ▸ hE.2.2.1 j j')
        · linarith,
      fun i => by
        have h1 := hF _ (hs i (τ (σ i)) j0 j0)
          (by rw [sub_self, zero_div, add_zero]; linarith [hE.2.2.2.1 i])
        rw [sub_self, zero_div, add_zero] at h1; linarith,
      fun j => by
        have h1 := hF _ (hs i0 i0 j (σ (τ j)))
          (by rw [sub_self, zero_div, zero_add]; linarith [hE.2.2.2.2 j])
        rw [sub_self, zero_div, zero_add] at h1; linarith⟩
  have hBm := (mf B).mp (Finset.max'_mem F _)
  change E ∈ candidateFinset M N
  rw [← le_antisymm hBm.2 hEB]; exact hBm.1

private lemma finsetOptMin_mem {α : Type} {s : Finset α} {f : α → Option ℝ} {r : ℝ}
    (h : finsetOptMin s f = some r) : ∃ a ∈ s, f a = some r := by
  unfold finsetOptMin at h
  dsimp only at h
  let vals := @Finset.biUnion α ℝ (Classical.decEq ℝ) s
    (fun a => match f a with | some v => {v} | none => ∅)
  change (if hv : vals.Nonempty then some (vals.min' hv) else none) = some r at h
  by_cases hv : vals.Nonempty
  · rw [dif_pos hv] at h
    have hr : vals.min' hv = r := Option.some.inj h
    have hm : r ∈ vals := hr ▸ Finset.min'_mem vals hv
    rcases (@Finset.mem_biUnion α ℝ s _ (Classical.decEq ℝ) r).mp hm with ⟨a, ha, hfa⟩
    cases hfx : f a with
    | none => simp [hfx] at hfa
    | some v =>
      simp only [hfx, Finset.mem_singleton] at hfa; exact ⟨a, ha, by rw [hfx, hfa]⟩
  · rw [dif_neg hv] at h
    cases h

private lemma capacityThreshold_mem_candidate {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    capacityThreshold M N k σ τ ∈ candidateFinset M N := by
  have i0 : Fin n := ⟨0, by omega⟩
  have j0 : Fin m := ⟨0, by omega⟩
  have hdiff_mem : ∀ i₁ i₂ j₁ j₂, |M i₁ i₂ - N j₁ j₂| ∈ candidateFinset M N :=
    fun i₁ i₂ j₁ j₂ => (@Finset.mem_union ℝ (Classical.decEq ℝ) _ _ _).mpr
      (Or.inl (Finset.mem_image.mpr ⟨((i₁, i₂), (j₁, j₂)), Finset.mem_univ _, rfl⟩))
  have hsum_mem : ∀ i₁ i₂ j₁ j₂,
      (M i₁ i₂ - M i₁ i₁) / 2 + (N j₁ j₂ - N j₁ j₁) / 2 ∈ candidateFinset M N :=
    fun i₁ i₂ j₁ j₂ => (@Finset.mem_union ℝ (Classical.decEq ℝ) _ _ _).mpr
      (Or.inr (Finset.mem_image.mpr ⟨((i₁, i₂), (j₁, j₂)), Finset.mem_univ _, rfl⟩))
  rw [(capacityThreshold_eq_witnessThreshold hk M N hM hN σ τ).1]
  rcases (witnessThreshold_attained M N k σ τ).1 with he | ⟨Q, w, _, _, hval⟩
  · rw [he]; exact endpointCost_mem_candidate hn hm M N σ τ
  · rw [hval]
    let pairs := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)
    let a := finsetOptMin pairs (fun p => witnessAlpha M τ (w p.1 p.2) p.1 p.2)
    let b := finsetOptMin pairs (fun p => witnessBeta N σ (w p.1 p.2) p.1 p.2)
    let c := finsetOptMin pairs (fun p => witnessKappa M N σ τ (w p.1 p.2) p.1 p.2)
    change evalWitnessBounds a b c ∈ candidateFinset M N
    have h0mem : (0 : ℝ) ∈ candidateFinset M N := by simpa using hsum_mem i0 i0 j0 j0
    have hsub_in : ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m) {kc : ℝ},
        0 ≤ kc → (M i₁ i₂ - N j₁ j₂ = kc ∨ N j₁ j₂ - M i₁ i₂ = kc) →
        kc ∈ candidateFinset M N := fun i₁ i₂ j₁ j₂ {kc} hnn h => by
      rcases h with he | he
      · rw [← abs_of_nonneg hnn, ← he]; exact hdiff_mem i₁ i₂ j₁ j₂
      · rw [← abs_of_nonneg hnn, ← he, abs_sub_comm]; exact hdiff_mem i₁ i₂ j₁ j₂
    have hc_mem : ∀ kc : ℝ, c = some kc → 0 ≤ kc → kc ∈ candidateFinset M N := by
      intro kc hkc hnn
      obtain ⟨⟨u, v⟩, _, huv⟩ := finsetOptMin_mem hkc
      dsimp only at huv
      generalize w u v = wb at huv
      cases wb with
      | false =>
        cases u with
        | inl i =>
          cases v with
          | inl _ => cases huv
          | inr j => exact hsub_in i (τ j) j j hnn (Or.inl (Option.some.inj huv))
        | inr j =>
          cases v with
          | inl i => exact hsub_in i (τ j) j j hnn (Or.inl (Option.some.inj huv))
          | inr j' =>
            have he : M (τ j) (τ j') - max (N j j) (N j' j') = kc := Option.some.inj huv
            rcases max_choice (N j j) (N j' j') with hm1 | hm1
            · exact hsub_in (τ j) (τ j') j j hnn (Or.inl (by rwa [hm1] at he))
            · exact hsub_in (τ j) (τ j') j' j' hnn (Or.inl (by rwa [hm1] at he))
      | true =>
        cases u with
        | inl i =>
          cases v with
          | inl i' =>
            have he : N (σ i) (σ i') - max (M i i) (M i' i') = kc := Option.some.inj huv
            rcases max_choice (M i i) (M i' i') with hm1 | hm1
            · exact hsub_in i i (σ i) (σ i') hnn (Or.inr (by rwa [hm1] at he))
            · exact hsub_in i' i' (σ i) (σ i') hnn (Or.inr (by rwa [hm1] at he))
          | inr j => exact hsub_in i i (σ i) j hnn (Or.inr (Option.some.inj huv))
        | inr j =>
          cases v with
          | inl i => exact hsub_in i i (σ i) j hnn (Or.inr (Option.some.inj huv))
          | inr _ => cases huv
    have ha_form : ∀ xa : ℝ, a = some xa → ∃ i₁ i₂ : Fin n, xa = (M i₁ i₂ - M i₁ i₁) / 2 := by
      intro xa hxa
      obtain ⟨⟨u, v⟩, _, huv⟩ := finsetOptMin_mem hxa
      dsimp only at huv
      generalize w u v = wb at huv
      cases wb with
      | true => cases u <;> cases v <;> cases huv
      | false =>
        cases u with
        | inl i =>
          cases v with
          | inl i' =>
            have he : xa = (M i i' - max (M i i) (M i' i')) / 2 := (Option.some.inj huv).symm
            rcases max_choice (M i i) (M i' i') with hm1 | hm1
            · exact ⟨i, i', by rw [he, hm1]⟩
            · exact ⟨i', i, by rw [he, hm1, hM.1 i i']⟩
          | inr j => exact ⟨i, τ j, (Option.some.inj huv).symm⟩
        | inr j =>
          cases v with
          | inl i => exact ⟨i, τ j, (Option.some.inj huv).symm⟩
          | inr _ => cases huv
    have hb_form : ∀ xb : ℝ, b = some xb → ∃ j₁ j₂ : Fin m, xb = (N j₁ j₂ - N j₁ j₁) / 2 := by
      intro xb hxb
      obtain ⟨⟨u, v⟩, _, huv⟩ := finsetOptMin_mem hxb
      dsimp only at huv
      generalize w u v = wb at huv
      cases wb with
      | false => cases u <;> cases v <;> cases huv
      | true =>
        cases u with
        | inl i =>
          cases v with
          | inl _ => cases huv
          | inr j => exact ⟨j, σ i, by rw [hN.1 j (σ i)]; exact (Option.some.inj huv).symm⟩
        | inr j =>
          cases v with
          | inl i => exact ⟨j, σ i, by rw [hN.1 j (σ i)]; exact (Option.some.inj huv).symm⟩
          | inr j' =>
            have he : xb = (N j j' - max (N j j) (N j' j')) / 2 := (Option.some.inj huv).symm
            rcases max_choice (N j j) (N j' j') with hm1 | hm1
            · exact ⟨j, j', by rw [he, hm1]⟩
            · exact ⟨j', j, by rw [he, hm1, hN.1 j j']⟩
    unfold evalWitnessBounds
    split_ifs with hcond
    · exact h0mem
    · cases hca : c with
      | none =>
        cases haa : a with
        | none => exact h0mem
        | some xa =>
          cases hba : b with
          | none => exact h0mem
          | some xb =>
            dsimp only [optAdd, optMin]
            obtain ⟨i₁, i₂, rfl⟩ := ha_form xa haa
            obtain ⟨j₁, j₂, rfl⟩ := hb_form xb hba; exact hsum_mem i₁ i₂ j₁ j₂
      | some kc =>
        have hkc : 0 ≤ kc := le_of_not_ge (fun hx =>
          hcond (Or.inr (Or.inr (by simp only [hca]; exact hx))))
        cases haa : a with
        | none => exact hc_mem kc hca hkc
        | some xa =>
          cases hba : b with
          | none => exact hc_mem kc hca hkc
          | some xb =>
            dsimp only [optAdd, optMin]
            rcases min_choice kc (xa + xb) with hm1 | hm1
            · rw [hm1]; exact hc_mem kc hca hkc
            · rw [hm1]
              obtain ⟨i₁, i₂, rfl⟩ := ha_form xa haa
              obtain ⟨j₁, j₂, rfl⟩ := hb_form xb hba; exact hsum_mem i₁ i₂ j₁ j₂

/-- Finite candidate spectrum and half-integrality: the explicit arithmetic set `D(M, N)` has
cardinality at most `2 n^2 m^2`, contains `d_I(T, S)`, `d_k(T, S)`, `d_k^anch(M, N, i₀)`, and
every `Λ_k(σ, τ)` (`k ≥ max(n, m)`), and consists solely of half-integers whenever `M` and `N`
have integer entries. -/
theorem intrinsicDist_mem_candidateSet {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (i₀ : Fin n) :
    let T := treeOfMatrix hn M hM
    let S := treeOfMatrix hm N hN
    (candidateFinset M N).card ≤ 2 * n ^ 2 * m ^ 2 ∧ interleavingDist T S ∈ candidateFinset M N ∧
      intrinsicDist T S k ∈ candidateFinset M N ∧
      anchoredDist M N k i₀ ∈ candidateFinset M N ∧
      (∀ σ τ, capacityThreshold M N k σ τ ∈ candidateFinset M N) ∧
      ((∀ i i', ∃ z : ℤ, M i i' = (z : ℝ)) → (∀ j j', ∃ z : ℤ, N j j' = (z : ℝ)) →
        ∀ x ∈ candidateFinset M N, ∃ z : ℤ, x = (z : ℝ) / 2) := by
  intro T S
  refine ⟨?_, ?_, ?_, ?_, fun σ τ => capacityThreshold_mem_candidate hn hm hk hM hN σ τ, ?_⟩
  · unfold candidateFinset
    refine le_trans (@Finset.card_union_le ℝ (Classical.decEq ℝ) _ _) ?_
    have hc : Fintype.card ((Fin n × Fin n) × (Fin m × Fin m)) = n ^ 2 * m ^ 2 := by
      simp [Fintype.card_prod, sq]
    have h1 : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin m × Fin m))).image
        (fun p => |M p.1.1 p.1.2 - N p.2.1 p.2.2|)).card ≤ n ^ 2 * m ^ 2 :=
      le_trans Finset.card_image_le (by simp [hc])
    have h2 : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin m × Fin m))).image
        (fun p => (M p.1.1 p.1.2 - M p.1.1 p.1.1) / 2 +
          (N p.2.1 p.2.2 - N p.2.1 p.2.1) / 2)).card ≤ n ^ 2 * m ^ 2 :=
      le_trans Finset.card_image_le (by simp [hc])
    linarith
  · obtain ⟨σ, τ, heq, _⟩ := (interleavingDist_eq_min_endpointCost hn hm M N hM hN).2.2.1
    rw [heq]; exact endpointCost_mem_candidate hn hm M N σ τ
  · obtain ⟨σ, τ, heq, _⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
    rw [heq]; exact capacityThreshold_mem_candidate hn hm hk hM hN σ τ
  · obtain ⟨σ, τ, _, heq, _⟩ := anchoredDist_attained hm M N k i₀
    rw [heq]; exact capacityThreshold_mem_candidate hn hm hk hM hN σ τ
  · intro hMi hNi x hx
    unfold candidateFinset at hx
    rcases (@Finset.mem_union ℝ (Classical.decEq ℝ) _ _ _).mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, _, rfl⟩
      obtain ⟨z₁, hz₁⟩ := hMi i₁ i₂
      obtain ⟨z₂, hz₂⟩ := hNi j₁ j₂
      refine ⟨2 * |z₁ - z₂|, ?_⟩
      rw [hz₁, hz₂]
      have habs : |(z₁ : ℝ) - (z₂ : ℝ)| = ((|z₁ - z₂| : ℤ) : ℝ) := by
        exact_mod_cast (rfl : |z₁ - z₂| = |z₁ - z₂|)
      rw [habs]
      push_cast; ring
    · rcases Finset.mem_image.mp hx with ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, _, rfl⟩
      obtain ⟨z₁, hz₁⟩ := hMi i₁ i₂
      obtain ⟨z₂, hz₂⟩ := hMi i₁ i₁
      obtain ⟨w₁, hw₁⟩ := hNi j₁ j₂
      obtain ⟨w₂, hw₂⟩ := hNi j₁ j₁
      refine ⟨(z₁ - z₂) + (w₁ - w₂), ?_⟩
      rw [hz₁, hz₂, hw₁, hw₂]
      push_cast; ring

private lemma endpointCostLe_mono {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L L' : ℝ}
    (hL : EndpointCostLe M N σ τ L) (hle : L ≤ L') :
    EndpointCostLe M N σ τ L' :=
  ⟨le_trans hL.1 hle,
    fun i i' => le_trans (hL.2.1 i i') hle,
    fun j j' => le_trans (hL.2.2.1 j j') hle,
    fun i => le_trans (hL.2.2.2.1 i) (by linarith),
    fun j => le_trans (hL.2.2.2.2 j) (by linarith)⟩

/-- Direct unpruned max-path factor-`2` bound: for every `k ≥ max(n, m)` and every leaf-map pair
`(σ, τ)`, running the unpruned max path at parameter `2 E(σ, τ)` stays inside `MT_k` at all times,
so `Λ_k(σ, τ) ≤ 2 E(σ, τ)` and consequently `d_k(T, S) ≤ 2 d_I(T, S)`. -/
theorem capacityThreshold_le_two_mul_endpointCost {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N) :
    (∀ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      capacityThreshold M N k σ τ ≤ 2 * endpointCost M N σ τ) ∧
    intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ≤
      2 * interleavingDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) := by
  have hbound : ∀ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      capacityThreshold M N k σ τ ≤ 2 * endpointCost M N σ τ := by
    intro σ τ
    let L := endpointCost M N σ τ
    have hL : EndpointCostLe M N σ τ L := endpointCost_self M N σ τ
    have h2L : EndpointCostLe M N σ τ (2 * L) := endpointCostLe_mono hL (by linarith [hL.1])
    rw [capacityThreshold_le_iff hk hM hN]
    refine ⟨h2L, fun s hs Q hQ => ?_⟩
    rcases le_total s L with hsL | hLs
    · have hinj : Set.InjOn (projLeft τ) Q := by
        intro u hu v hv heq
        by_contra huv
        have hinc := (maxPathMat_incomp_iff hM hN h2L hs u v).mp (hQ u hu v hv huv)
        cases u <;> cases v <;> simp only [projLeft] at heq
        · exact huv (congrArg Sum.inl heq)
        · rename_i i j
          subst heq
          rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith [hs.1]
          · have hc := hL.2.2.2.2 j; rw [hN.1 j (σ (τ j))] at hc; linarith
        · rename_i j i
          subst heq
          rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith [hs.1]
          · have hc := hL.2.2.2.2 j; rw [hN.1 j (σ (τ j))] at hc; linarith
        · rename_i j j'
          rcases hinc with h1 | h1
          · simp only [WitnessHolds] at h1
            rw [heq] at h1; linarith [hL.2.2.1 j' j', le_max_right (N j j) (N j' j'), hL.1]
          · simp only [WitnessHolds] at h1
            have htri := hN.2.2 j j' (σ (τ j))
            have hc1 : N j (σ (τ j)) ≤ N j j + 2 * L := by linarith [hL.2.2.2.2 j]
            have hc2 : N (σ (τ j)) j' ≤ N j' j' + 2 * L := by
              rw [heq, hN.1 (σ (τ j')) j']; linarith [hL.2.2.2.2 j']
            have hub : N j j' ≤ max (N j j) (N j' j') + 2 * L :=
              le_trans htri (max_le (by linarith [le_max_left (N j j) (N j' j')])
                (by linarith [le_max_right (N j j) (N j' j')]))
            linarith
      have hcard : Q.card ≤ n := by
        rw [← Finset.card_image_of_injOn hinj]; exact le_trans (Finset.card_le_univ _) (by simp)
      exact le_trans hcard (le_trans (le_max_left n m) hk)
    · have hinj : Set.InjOn (projRight σ) Q := by
        intro u hu v hv heq
        by_contra huv
        have hinc := (maxPathMat_incomp_iff hM hN h2L hs u v).mp (hQ u hu v hv huv)
        cases u <;> cases v <;> simp only [projRight] at heq
        · rename_i i i'
          rcases hinc with h1 | h1
          · simp only [WitnessHolds] at h1
            have htri := hM.2.2 i i' (τ (σ i))
            have hc1 : M i (τ (σ i)) ≤ M i i + 2 * L := by linarith [hL.2.2.2.1 i]
            have hc2 : M (τ (σ i)) i' ≤ M i' i' + 2 * L := by
              rw [heq, hM.1 (τ (σ i')) i']; linarith [hL.2.2.2.1 i']
            have hub : M i i' ≤ max (M i i) (M i' i') + 2 * L :=
              le_trans htri (max_le (by linarith [le_max_left (M i i) (M i' i')])
                (by linarith [le_max_right (M i i) (M i' i')]))
            linarith
          · simp only [WitnessHolds] at h1
            rw [heq] at h1; linarith [hL.2.1 i' i', le_max_right (M i i) (M i' i'), hL.1]
        · rename_i i j
          subst heq
          rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith [hL.2.2.2.1 i]
          · linarith [hs.2]
        · rename_i j i
          subst heq
          rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith [hL.2.2.2.1 i]
          · linarith [hs.2]
        · exact huv (congrArg Sum.inr heq)
      have hcard : Q.card ≤ m := by
        rw [← Finset.card_image_of_injOn hinj]; exact le_trans (Finset.card_le_univ _) (by simp)
      exact le_trans hcard (le_trans (le_max_right n m) hk)
  refine ⟨hbound, ?_⟩
  obtain ⟨σ, τ, hdI, _⟩ := (interleavingDist_eq_min_endpointCost hn hm M N hM hN).2.2.1
  obtain ⟨_, _, _, hmin⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
  rw [hdI]; exact le_trans (hmin σ τ) (hbound σ τ)

private lemma redirectSource_feasible {n m : ℕ} {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ} (hL : EndpointCostLe M N σ τ L)
    {i₀ : Fin n} (hi₀ : IsLowestLeaf M i₀) {j₁ : Fin m}
    (hj₁ : N j₁ (σ i₀) ≤ M i₀ i₀ + L) :
    let σ₁ := redirectSource σ i₀ j₁
    EndpointCostLe M N σ₁ τ L ∧ (∀ j : Fin m, N j j₁ ≤ M i₀ i₀ + L ↔ N j (σ i₀) ≤ M i₀ i₀ + L) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
        IsStrictAntichain (maxPathMat M N σ₁ τ L t) Q →
          IsStrictAntichain (maxPathMat M N σ τ L t) Q := by
  intro σ₁
  have hball : ∀ j : Fin m, N j j₁ ≤ M i₀ i₀ + L ↔ N j (σ i₀) ≤ M i₀ i₀ + L := by
    intro j
    constructor <;> intro h
    · exact le_trans (hN.2.2 j (σ i₀) j₁) (max_le h hj₁)
    · exact le_trans (hN.2.2 j j₁ (σ i₀)) (max_le h (by rw [hN.1 (σ i₀) j₁]; exact hj₁))
  have hcost : EndpointCostLe M N σ₁ τ L := by
    refine ⟨hL.1, ?_, hL.2.2.1, ?_, ?_⟩
    · intro i i'; simp only [σ₁, redirectSource]
      split_ifs with hi hi' hi'
      · rw [hi, hi']; linarith [coph_diag_le_left hN j₁ (σ i₀)]
      · subst hi
        rcases le_max_iff.mp (hN.2.2 j₁ (σ i') (σ i)) with h1 | h2
        · linarith [coph_diag_le_left hM i i']
        · linarith [hL.2.1 i i']
      · subst hi'; rw [hN.1 (σ i) j₁]
        rcases le_max_iff.mp (hN.2.2 j₁ (σ i) (σ i')) with h1 | h2
        · linarith [coph_diag_le_right hM i i']
        · rw [hN.1 (σ i') (σ i)] at h2; linarith [hL.2.1 i i']
      · exact hL.2.1 i i'
    · intro i; simp only [σ₁, redirectSource]
      split_ifs with hi
      · subst hi
        rcases le_max_iff.mp (hM.2.2 i (τ j₁) (τ (σ i))) with h1 | h2
        · linarith [hL.2.2.2.1 i]
        · rw [hM.1 (τ (σ i)) (τ j₁)] at h2; linarith [hL.2.2.1 j₁ (σ i)]
      · exact hL.2.2.2.1 i
    · intro j; simp only [σ₁, redirectSource]
      split_ifs with hj
      · have h1 : M i₀ i₀ ≤ N j j + L := by
          have := hL.2.2.1 j j; rw [hj] at this; linarith
        rcases le_max_iff.mp (hN.2.2 j j₁ (σ i₀)) with ha | hb
        · rw [← hj] at ha; linarith [hL.2.2.2.2 j]
        · rw [hN.1 (σ i₀) j₁] at hb; linarith
      · exact hL.2.2.2.2 j
  refine ⟨hcost, hball, fun t ht Q hQ u hu v hv huv => ?_⟩
  have hinc := (maxPathMat_incomp_iff hM hN hcost ht u v).mp (hQ u hu v hv huv)
  rw [maxPathMat_incomp_iff hM hN hL ht u v]
  have heqN : ∀ y : Fin m, M i₀ i₀ + L < N j₁ y → N (σ i₀) y = N j₁ y := fun y hy => by
    have h1 : N (σ i₀) j₁ ≤ M i₀ i₀ + L := by rw [hN.1 (σ i₀) j₁]; exact hj₁
    have h2 : M i₀ i₀ + L < N y j₁ := by rw [hN.1 y j₁]; exact hy
    exact (coph_ultra_eq hN (lt_of_le_of_lt h1 h2)).trans (hN.1 y j₁)
  rcases hinc with hf | htr
  · left; cases u <;> cases v <;> exact hf
  · right
    cases u <;> cases v <;> simp only [WitnessHolds, σ₁, redirectSource] at htr ⊢
    · rename_i i i'
      split_ifs at htr with hi hi' hi'
      · subst hi; subst hi'; exact False.elim (huv rfl)
      · subst hi
        rwa [heqN (σ i') (lt_of_le_of_lt (by linarith [le_max_left (M i i) (M i' i')]) htr)]
      · have hgt : M i₀ i₀ + L < N j₁ (σ i) := by
          rw [hN.1 j₁ (σ i), ← hi']; linarith [le_max_right (M i i) (M i' i')]
        rw [hi'] at htr ⊢
        rw [hN.1 (σ i) (σ i₀), heqN (σ i) hgt, hN.1 j₁ (σ i)]; exact htr
      · exact htr
    · rename_i i j
      split_ifs at htr with hi
      · subst hi; rwa [heqN j htr.2]
      · exact htr
    · rename_i j i
      split_ifs at htr with hi
      · subst hi; rwa [heqN j htr.2]
      · exact htr
    · exact htr

private lemma comb_surgery_core {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ} {i₀ : Fin n}
    (hcomb : IsCanonicalCombAt M i₀) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
      IsStrictAntichain (maxPathMat M N σ τ L t) Q → Q.card ≤ k)
    (hne0' : ∀ j : Fin m, N j (σ i₀) ≤ M i₀ i₀ + L → τ j ≠ i₀)
    (j₀ : Fin m) (hj₀le : N j₀ (σ i₀) ≤ M i₀ i₀ + L)
    (hj₀min' : ∀ j : Fin m, N j (σ i₀) ≤ M i₀ i₀ + L → M i₀ (τ j₀) ≤ M i₀ (τ j)) :
    let σ₁ := redirectSource σ i₀ j₀
    let τs : Fin m → Fin n := fun j =>
      @ite _ (N j (σ i₀) ≤ M i₀ i₀ + L ∧ τ j = τ j₀) (Classical.propDecidable _) i₀ (τ j)
    τs (σ₁ i₀) = i₀ ∧ capacityThreshold M N k σ₁ τs ≤ L := by
  intro σ₁ τs0
  have hM := hcomb.1
  have hi₀ := hcomb.2.1
  have hflat := hcomb.2.2
  have hcomb_le : ∀ i x : Fin n, i ≠ i₀ → x ≠ i → M i₀ i ≤ M i x := by
    intro i x hi hx
    by_cases hx0 : x = i₀
    · rw [hx0, hM.1 i i₀]
    · rw [hflat i x hi hx0 (Ne.symm hx)]; exact le_max_left _ _
  let Z : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun j => N j (σ i₀) ≤ M i₀ i₀ + L)
      (fun _ => Classical.propDecidable _) Finset.univ
  have hmemZ : ∀ j : Fin m, j ∈ Z ↔ N j (σ i₀) ≤ M i₀ i₀ + L := fun j => by simp [Z]
  have hne0 : ∀ j ∈ Z, τ j ≠ i₀ := fun j hj => hne0' j ((hmemZ j).mp hj)
  have hj₀Z : j₀ ∈ Z := (hmemZ j₀).mpr hj₀le
  have hj₀min : ∀ j ∈ Z, M i₀ (τ j₀) ≤ M i₀ (τ j) := fun j hj => hj₀min' j ((hmemZ j).mp hj)
  have hσ₁0 : σ₁ i₀ = j₀ := by simp [σ₁, redirectSource]
  obtain ⟨hL₁, hball, hanti₁⟩ := redirectSource_feasible hM hN hL hi₀ ((hmemZ j₀).mp hj₀Z)
  have hcap₁ : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
      IsStrictAntichain (maxPathMat M N σ₁ τ L t) Q → Q.card ≤ k :=
    fun t ht Q hQ => hcap t ht Q (hanti₁ t ht Q hQ)
  have hmemZ' : ∀ j : Fin m, j ∈ Z ↔ N j j₀ ≤ M i₀ i₀ + L :=
    fun j => (hmemZ j).trans (hball j).symm
  let is := τ j₀
  have his0 : is ≠ i₀ := hne0 j₀ hj₀Z
  have his2L : M i₀ is ≤ M i₀ i₀ + 2 * L := by
    have h0 : M i₀ (τ (σ₁ i₀)) - M i₀ i₀ ≤ 2 * L := hL₁.2.2.2.1 i₀; rw [hσ₁0] at h0; linarith
  let Zs : Finset (Fin m) := Z.filter (fun j => τ j = is)
  have hmemZs : ∀ j : Fin m, j ∈ Zs ↔ j ∈ Z ∧ τ j = is := fun _ => Finset.mem_filter
  have hj₀Zs : j₀ ∈ Zs := (hmemZs j₀).mpr ⟨hj₀Z, rfl⟩
  let τs : Fin m → Fin n := fun j => if j ∈ Zs then i₀ else τ j
  have hτseq : τs0 = τs := by
    funext j; dsimp [τs0, τs, is]
    by_cases h : j ∈ Zs
    · rw [if_pos h, if_pos ⟨(hmemZ j).mp ((hmemZs j).mp h).1, ((hmemZs j).mp h).2⟩]
    · rw [if_neg h, if_neg (fun hc => h ((hmemZs j).mpr ⟨(hmemZ j).mpr hc.1, hc.2⟩))]
  rw [hτseq]
  have hfix : τs (σ₁ i₀) = i₀ := by rw [hσ₁0]; simp [τs, hj₀Zs]
  suffices hex : ∃ (σ' : Fin n → Fin m) (τ' : Fin m → Fin n),
      σ' = σ₁ ∧ τ' = τs ∧ τ' (σ' i₀) = i₀ ∧ capacityThreshold M N k σ' τ' ≤ L by
    rcases hex with ⟨_, _, rfl, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  have hLs : EndpointCostLe M N σ₁ τs L := by
    refine ⟨hL₁.1, hL₁.2.1, ?_, ?_, ?_⟩
    · have hrev_one : ∀ j j' : Fin m, j ∈ Zs → j' ∉ Zs → M i₀ (τ j') - N j j' ≤ L := by
        intro j j' hj hj'
        have hjZ : j ∈ Z := ((hmemZs j).mp hj).1
        have hτj : τ j = is := ((hmemZs j).mp hj).2
        by_cases hj'Z : j' ∈ Z
        · have hτj's : τ j' ≠ is := fun h => hj' ((hmemZs j').mpr ⟨hj'Z, h⟩)
          have hτj'0 : τ j' ≠ i₀ := hne0 j' hj'Z
          have hmin' : M i₀ is ≤ M i₀ (τ j') := hj₀min j' hj'Z
          have heq : M is (τ j') = M i₀ (τ j') := by
            rw [hflat is (τ j') his0 hτj'0 (Ne.symm hτj's), max_eq_right hmin']
          have hrev := hL₁.2.2.1 j j'; rw [hτj, heq] at hrev; exact hrev
        · have hgt : M i₀ i₀ + L < N j' j₀ := lt_of_not_ge (mt (hmemZ' j').mpr hj'Z)
          have hnj : N j j' = N j' j₀ :=
            coph_ultra_eq hN (lt_of_le_of_lt ((hmemZ' j).mp hjZ) hgt)
          rcases le_max_iff.mp (hM.2.2 i₀ (τ j') is) with hc1 | hc2
          · linarith
          · have hrev := hL₁.2.2.1 j₀ j'; rw [hN.1 j₀ j', ← hnj] at hrev; linarith
      intro j j'; simp only [τs]
      split_ifs with hj hj' hj'
      · linarith [hi₀ (τ j), hL₁.2.2.1 j j, coph_diag_le_left hN j j']
      · exact hrev_one j j' hj hj'
      · rw [hM.1 (τ j) i₀, hN.1 j j']; exact hrev_one j' j hj' hj
      · exact hL₁.2.2.1 j j'
    · intro i; simp only [τs]
      split_ifs with hs
      · have hτsi : τ (σ₁ i) = is := ((hmemZs _).mp hs).2
        by_cases hi : i = i₀
        · subst hi; linarith [hL₁.1]
        · by_cases his : i = is
          · rw [his, hM.1 is i₀]; linarith [hi₀ is]
          · have hle : M i i₀ ≤ M i is := by
              rw [hM.1 i i₀]; exact hcomb_le i is hi (Ne.symm his)
            have hc := hL₁.2.2.2.1 i; rw [hτsi] at hc; linarith
      · exact hL₁.2.2.2.1 i
    · intro j; simp only [τs]
      split_ifs with hj
      · rw [hσ₁0]
        have h1 : N j j₀ ≤ M i₀ i₀ + L := (hmemZ' j).mp ((hmemZs j).mp hj).1
        linarith [hi₀ (τ j), hL₁.2.2.1 j j]
      · exact hL₁.2.2.2.2 j
  refine ⟨σ₁, τs, rfl, rfl, hfix,
    (capacityThreshold_le_iff hk hM hN).mpr ⟨hLs, fun t ht Q hQ => ?_⟩⟩
  let inc : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop := fun u v =>
    WitnessHolds M N σ₁ τ false u v L t ∨ WitnessHolds M N σ₁ τ true u v L t
  let incs : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop := fun u v =>
    WitnessHolds M N σ₁ τs false u v L t ∨ WitnessHolds M N σ₁ τs true u v L t
  have hQinc : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → incs u v := fun u hu v hv huv =>
    (maxPathMat_incomp_iff hM hN hLs ht u v).mp (hQ u hu v hv huv)
  have hinc_symm : ∀ u v, inc u v ↔ inc v u := fun u v =>
    or_congr (witnessHolds_symm hM hN σ₁ τ false u v L t)
      (witnessHolds_symm hM hN σ₁ τ true u v L t)
  have hkeep : ∀ u v, incs u v → ¬ inc u v →
      (∃ j ∈ Zs, (u = Sum.inl is ∧ v = Sum.inr j) ∨ (u = Sum.inr j ∧ v = Sum.inl is)) ∨
      (∃ j ∈ Zs, ∃ j' : Fin m, j' ∉ Z ∧ τ j' = is ∧
        ((u = Sum.inr j ∧ v = Sum.inr j') ∨ (u = Sum.inr j' ∧ v = Sum.inr j))) := by
    intro u v h1 h2
    rcases h1 with hf | htr
    · cases u <;> cases v
      · exact False.elim (h2 (Or.inl hf))
      · rename_i i j
        by_cases hj : j ∈ Zs
        · simp only [WitnessHolds, τs, if_pos hj] at hf
          by_cases hi0 : i = i₀
          · subst hi0; linarith [ht.1]
          · by_cases hisi : i = is
            · subst hisi; exact Or.inl ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
            · have hle : M i i₀ ≤ M i (τ j) := by
                rw [((hmemZs j).mp hj).2, hM.1 i i₀]; exact hcomb_le i is hi0 (Ne.symm hisi)
              exact False.elim (h2 (Or.inl ⟨by linarith [hf.1], by linarith [hf.2]⟩))
        · simp only [WitnessHolds, τs, if_neg hj] at hf; exact False.elim (h2 (Or.inl hf))
      · rename_i j i
        by_cases hj : j ∈ Zs
        · simp only [WitnessHolds, τs, if_pos hj] at hf
          by_cases hi0 : i = i₀
          · subst hi0; linarith [ht.1]
          · by_cases hisi : i = is
            · subst hisi; exact Or.inl ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩
            · have hle : M i i₀ ≤ M i (τ j) := by
                rw [((hmemZs j).mp hj).2, hM.1 i i₀]; exact hcomb_le i is hi0 (Ne.symm hisi)
              exact False.elim (h2 (Or.inl ⟨by linarith [hf.1], by linarith [hf.2]⟩))
        · simp only [WitnessHolds, τs, if_neg hj] at hf; exact False.elim (h2 (Or.inl hf))
      · rename_i j j'
        have hpair : ∀ a b : Fin m, a ∈ Zs → b ∉ Zs →
            max (N a a) (N b b) + L < M i₀ (τ b) →
            ¬ (max (N a a) (N b b) + L < M (τ a) (τ b)) →
            b ∉ Z ∧ τ b = is := by
          intro a b ha hb hlt hnlt
          have hτa : τ a = is := ((hmemZs a).mp ha).2
          by_cases hb0 : τ b = i₀
          · rw [hb0] at hlt; linarith [hi₀ (τ a), hL₁.2.2.1 a a, le_max_left (N a a) (N b b)]
          · by_cases hbs : τ b = is
            · refine ⟨fun hbZ => hb ((hmemZs b).mpr ⟨hbZ, hbs⟩), hbs⟩
            · have hle : M i₀ (τ b) ≤ M (τ a) (τ b) := by
                rw [hτa, hflat is (τ b) his0 hb0 (Ne.symm hbs)]; exact le_max_right _ _
              exact False.elim (hnlt (lt_of_lt_of_le hlt hle))
        by_cases hj : j ∈ Zs
        · by_cases hj' : j' ∈ Zs
          · simp only [WitnessHolds, τs, if_pos hj, if_pos hj'] at hf
            linarith [hi₀ (τ j), hL₁.2.2.1 j j, le_max_left (N j j) (N j' j')]
          · simp only [WitnessHolds, τs, if_pos hj, if_neg hj'] at hf
            have hp := hpair j j' hj hj' hf (fun h => h2 (Or.inl h))
            exact Or.inr ⟨j, hj, j', hp.1, hp.2, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hj' : j' ∈ Zs
          · simp only [WitnessHolds, τs, if_neg hj, if_pos hj'] at hf
            rw [hM.1 (τ j) i₀, max_comm] at hf
            have hp := hpair j' j hj' hj hf (fun h => h2 (Or.inl (by
              change max (N j j) (N j' j') + L < M (τ j) (τ j')
              rwa [max_comm, hM.1 (τ j) (τ j')])))
            exact Or.inr ⟨j', hj', j, hp.1, hp.2, Or.inr ⟨rfl, rfl⟩⟩
          · simp only [WitnessHolds, τs, if_neg hj, if_neg hj'] at hf
            exact False.elim (h2 (Or.inl hf))
    · exact False.elim (h2 (Or.inr (by cases u <;> cases v <;> exact htr)))
  by_cases hall : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → inc u v
  · refine hcap₁ t ht Q (fun u hu v hv huv => ?_)
    rw [maxPathMat_incomp_iff hM hN hL₁ ht]; exact hall u hu v hv huv
  · let QZ := Zs.filter (fun j => Sum.inr j ∈ Q)
    have hQZne : QZ.Nonempty := by
      by_contra hem
      apply hall
      intro u hu v hv huv
      by_contra hni
      rcases hkeep u v (hQinc u hu v hv huv) hni with
        ⟨j, hj, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ | ⟨j, hj, _, _, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;>
        exact hem ⟨j, Finset.mem_filter.mpr ⟨hj, by assumption⟩⟩
    have hi₀_not : Sum.inl i₀ ∉ Q := by
      intro hi0Q
      obtain ⟨j, hj⟩ := hQZne
      rcases Finset.mem_filter.mp hj with ⟨hjZs, hjQ⟩
      rcases hQinc _ hi0Q _ hjQ (by simp) with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp only [τs, if_pos hjZs] at h1; linarith [ht.1]
      · rw [hσ₁0, hN.1 j₀ j] at h2; linarith [(hmemZ' j).mp ((hmemZs j).mp hjZs).1]
    have hswap_card : ∀ w ∈ Q, (insert (Sum.inl i₀) (Q.erase w)).card = Q.card := by
      intro w hw
      have hnot : Sum.inl i₀ ∉ Q.erase w := fun h => hi₀_not (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hw]
      have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨w, hw⟩; omega
    by_cases hcaseA : ∃ j₁ ∈ QZ, M i₀ i₀ + L < N j₁ j₁ + 2 * (L - t)
    · rcases hcaseA with ⟨j₁, hj₁QZ, hj₁gt⟩
      rcases Finset.mem_filter.mp hj₁QZ with ⟨hj₁Zs, hj₁Q⟩
      have hj₁0 : N j₁ j₀ ≤ M i₀ i₀ + L := (hmemZ' j₁).mp ((hmemZs j₁).mp hj₁Zs).1
      have hQZuniq : ∀ j₂ ∈ QZ, j₂ = j₁ := by
        intro j₂ hj₂QZ
        by_contra hne
        rcases Finset.mem_filter.mp hj₂QZ with ⟨hj₂Zs, hj₂Q⟩
        rcases hQinc _ hj₁Q _ hj₂Q (by simp [Ne.symm hne]) with h1 | h1
        · simp only [WitnessHolds, τs, if_pos hj₁Zs, if_pos hj₂Zs] at h1
          linarith [hi₀ (τ j₁), hL₁.2.2.1 j₁ j₁, le_max_left (N j₁ j₁) (N j₂ j₂)]
        · simp only [WitnessHolds] at h1
          have h12 : N j₁ j₂ ≤ M i₀ i₀ + L :=
            le_trans (hN.2.2 j₁ j₂ j₀)
              (max_le hj₁0 (by rw [hN.1 j₀ j₂]; exact (hmemZ' j₂).mp ((hmemZs j₂).mp hj₂Zs).1))
          linarith [le_max_left (N j₁ j₁) (N j₂ j₂)]
      let Q' := insert (Sum.inl i₀) (Q.erase (Sum.inr j₁))
      rw [← hswap_card _ hj₁Q]
      refine hcap₁ t ht Q' (fun u hu v hv huv => ?_)
      rw [maxPathMat_incomp_iff hM hN hL₁ ht]
      have hpair0 : ∀ w ∈ Q.erase (Sum.inr j₁), inc (Sum.inl i₀) w := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwne, hwQ⟩
        have h1w := hQinc _ hj₁Q _ hwQ (Ne.symm hwne)
        cases w with
        | inl i =>
          have hi0 : i ≠ i₀ := fun h => hi₀_not (h ▸ hwQ)
          rcases h1w with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [τs, if_pos hj₁Zs] at ha hb
            left; dsimp only [WitnessHolds]; rw [hM.1 i₀ i, max_eq_right (hi₀ i)]; exact ha
          · right; dsimp only [WitnessHolds]
            have heq : N j₀ (σ₁ i) = N (σ₁ i) j₁ := by
              have h1 : N j₀ j₁ ≤ M i₀ i₀ + L := by rw [hN.1 j₀ j₁]; exact hj₁0
              exact coph_ultra_eq hN (lt_of_le_of_lt h1 (by linarith [hi₀ i]))
            rw [hσ₁0, heq, max_eq_right (hi₀ i)]; exact hb
        | inr j' =>
          have hj'nZs : j' ∉ Zs := fun h =>
            hwne (congrArg Sum.inr (hQZuniq j' (Finset.mem_filter.mpr ⟨h, hwQ⟩)))
          rcases h1w with ha | ha
          · simp only [WitnessHolds, τs, if_pos hj₁Zs, if_neg hj'nZs] at ha
            left; simp only [WitnessHolds]
            exact ⟨by linarith [le_max_left (N j₁ j₁) (N j' j')],
              by linarith [le_max_right (N j₁ j₁) (N j' j')]⟩
          · simp only [WitnessHolds] at ha
            right; simp only [WitnessHolds, hσ₁0]
            have hgt1 : M i₀ i₀ + L < N j₁ j' := by linarith [le_max_left (N j₁ j₁) (N j' j')]
            have heq : N j₀ j' = N j₁ j' := by
              have h1 : N j₀ j₁ ≤ M i₀ i₀ + L := by rw [hN.1 j₀ j₁]; exact hj₁0
              have h2 : M i₀ i₀ + L < N j' j₁ := by rw [hN.1 j' j₁]; exact hgt1
              exact (coph_ultra_eq hN (lt_of_le_of_lt h1 h2)).trans (hN.1 j' j₁)
            rw [heq]; exact ⟨by linarith [le_max_right (N j₁ j₁) (N j' j')], hgt1⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact False.elim (huv rfl)
        · exact hpair0 v hv'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact (hinc_symm _ _).mp (hpair0 u hu')
        · have huQ := Finset.mem_of_mem_erase hu'
          have hvQ := Finset.mem_of_mem_erase hv'
          by_contra hni
          have hnoZ : ∀ j ∈ Zs, ∀ x ∈ Q.erase (Sum.inr j₁), x ≠ Sum.inr j := by
            intro j hj x hx hxj
            rcases Finset.mem_erase.mp hx with ⟨hxne, hxQ⟩; rw [hxj] at hxne hxQ
            exact hxne (congrArg Sum.inr (hQZuniq j (Finset.mem_filter.mpr ⟨hj, hxQ⟩)))
          rcases hkeep u v (hQinc u huQ v hvQ huv) hni with
            ⟨j, hj, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨j, hj, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact hnoZ j hj v hv' h2
          · exact hnoZ j hj u hu' h1
          · exact hnoZ j hj u hu' h1
          · exact hnoZ j hj v hv' h2
    · have hQZle : ∀ j ∈ QZ, N j j + 2 * (L - t) ≤ M i₀ i₀ + L :=
        fun j hj => le_of_not_gt (fun h => hcaseA ⟨j, hj, h⟩)
      let Bad := @Finset.filter (Fin n ⊕ Fin m)
        (fun u => ∃ j ∈ QZ, u ≠ Sum.inr j ∧ ¬ inc u (Sum.inr j))
        (fun _ => Classical.propDecidable _) Q
      have hmemBad : ∀ u, u ∈ Bad ↔ u ∈ Q ∧ ∃ j ∈ QZ, u ≠ Sum.inr j ∧ ¬ inc u (Sum.inr j) :=
        fun u => @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) Q u
      have hBad_form : ∀ u ∈ Bad,
          (u = Sum.inl is ∧ N (σ₁ is) j₀ ≤ M is is + L ∧
            M i₀ i₀ + 2 * t < M i₀ is ∧ ∃ j ∈ QZ, N j j + L < M i₀ is) ∨
          (∃ j' : Fin m, u = Sum.inr j' ∧ j' ∉ Z ∧ τ j' = is ∧ N j₀ j' ≤ N j' j' + 2 * (L - t) ∧
            M i₀ i₀ + 2 * t < M i₀ is ∧ ∃ j ∈ QZ, N j j + L < M i₀ is) := by
        intro u hu
        rcases (hmemBad u).mp hu with ⟨huQ, j, hjQZ, hune, hni⟩
        rcases Finset.mem_filter.mp hjQZ with ⟨hjZs, hjQ⟩
        have hj0 : N j j₀ ≤ M i₀ i₀ + L := (hmemZ' j).mp ((hmemZs j).mp hjZs).1
        have hjle := hQZle j hjQZ
        have hiu := hQinc u huQ _ hjQ hune
        rcases hkeep u (Sum.inr j) hiu hni with
          ⟨ja, hja, ⟨rfl, hve⟩ | ⟨hue, hve⟩⟩ |
          ⟨ja, hja, j', hj'nZ, hτj', ⟨hue, hve⟩ | ⟨rfl, hve⟩⟩
        · left
          have hmf : WitnessHolds M N σ₁ τs false (Sum.inl is) (Sum.inr j) L t :=
            hiu.resolve_right (fun h => hni (Or.inr h))
          simp only [WitnessHolds, τs, hjZs, ↓reduceIte] at hmf; rw [hM.1 is i₀] at hmf
          have hnf : ¬ WitnessHolds M N σ₁ τ true (Sum.inl is) (Sum.inr j) L t :=
            fun h => hni (Or.inr h)
          simp only [WitnessHolds] at hnf
          have hnj : N (σ₁ is) j ≤ M is is + L := by
            by_contra hgt
            have h1 : N (σ₁ is) j ≤ N j j + 2 * (L - t) :=
              le_of_not_gt (fun h2 => hnf ⟨h2, lt_of_not_ge hgt⟩)
            linarith [hi₀ is]
          have hn0 : N (σ₁ is) j₀ ≤ M is is + L :=
            le_trans (hN.2.2 (σ₁ is) j₀ j) (max_le hnj (by linarith [hi₀ is]))
          exact ⟨rfl, hn0, by linarith [hi₀ is, hmf.1], ⟨j, hjQZ, hmf.2⟩⟩
        · cases hve
        · have hjeq : j' = j := (Sum.inr.inj hve).symm
          subst hjeq; exact False.elim (hj'nZ ((hmemZs j').mp hjZs).1)
        · right
          have hmf : WitnessHolds M N σ₁ τs false (Sum.inr j') (Sum.inr j) L t :=
            hiu.resolve_right (fun h => hni (Or.inr h))
          have hj'nZs : j' ∉ Zs := fun h => hj'nZ ((hmemZs j').mp h).1
          simp only [WitnessHolds, τs, hj'nZs, hjZs, ↓reduceIte, hτj'] at hmf
          rw [hM.1 is i₀] at hmf
          have hnf : ¬ WitnessHolds M N σ₁ τ true (Sum.inr j') (Sum.inr j) L t :=
            fun h => hni (Or.inr h)
          simp only [WitnessHolds] at hnf
          have hgt0 : M i₀ i₀ + L < N j' j₀ := lt_of_not_ge (mt (hmemZ' j').mpr hj'nZ)
          have heq0 : N j j' = N j' j₀ := coph_ultra_eq hN (by linarith)
          have hle' : N j₀ j' ≤ N j' j' + 2 * (L - t) := by
            have h1 : N j' j ≤ max (N j' j') (N j j) + 2 * (L - t) := le_of_not_gt hnf
            rw [hN.1 j' j, heq0] at h1; rw [hN.1 j₀ j']
            rcases max_choice (N j' j') (N j j) with hm1 | hm1 <;> rw [hm1] at h1
            · exact h1
            · linarith
          have hgt0' : M i₀ i₀ + L < N j₀ j' := by rwa [hN.1 j₀ j']
          refine ⟨j', rfl, hj'nZ, hτj', hle', ?_,
            ⟨j, hjQZ, by linarith [le_max_right (N j' j') (N j j)]⟩⟩
          linarith [le_max_left (N j' j') (N j j)]
      have hBad_ne : Bad.Nonempty := by
        by_contra hem
        apply hall
        intro u hu v hv huv
        by_contra hni
        rcases hkeep u v (hQinc u hu v hv huv) hni with
          ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨j, hj, j', _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hem ⟨_, (hmemBad _).mpr
            ⟨hu, j, Finset.mem_filter.mpr ⟨hj, hv⟩, huv, hni⟩⟩
        · exact hem ⟨_, (hmemBad _).mpr ⟨hv, j, Finset.mem_filter.mpr ⟨hj, hu⟩,
            Ne.symm huv, fun h => hni ((hinc_symm _ _).mp h)⟩⟩
        · exact hem ⟨_, (hmemBad _).mpr ⟨hv, j, Finset.mem_filter.mpr ⟨hj, hu⟩,
            Ne.symm huv, fun h => hni ((hinc_symm _ _).mp h)⟩⟩
        · exact hem ⟨_, (hmemBad _).mpr
            ⟨hu, j, Finset.mem_filter.mpr ⟨hj, hv⟩, huv, hni⟩⟩
      have hBad_uniq : ∀ u₁ ∈ Bad, ∀ u₂ ∈ Bad, u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂
        by_contra hne
        have h12 := hQinc u₁ ((hmemBad u₁).mp hu₁).1 u₂ ((hmemBad u₂).mp hu₂).1 hne
        rcases hBad_form u₁ hu₁ with ⟨rfl, hn1, _, _⟩ | ⟨j₁', rfl, hj₁nZ, hτ1, hn1, _, _⟩ <;>
          rcases hBad_form u₂ hu₂ with ⟨rfl, hn2, _, _⟩ | ⟨j₂', rfl, hj₂nZ, hτ2, hn2, _, _⟩
        · exact hne rfl
        · have hj₂nZs : j₂' ∉ Zs := fun h => hj₂nZ ((hmemZs j₂').mp h).1
          rcases h12 with ⟨ha, _⟩ | ⟨ha, hb⟩
          · simp only [τs, if_neg hj₂nZs, hτ2] at ha; linarith [ht.1]
          · rcases le_max_iff.mp (hN.2.2 (σ₁ is) j₂' j₀) with hc | hc <;> linarith
        · have hj₁nZs : j₁' ∉ Zs := fun h => hj₁nZ ((hmemZs j₁').mp h).1
          rcases h12 with ⟨ha, _⟩ | ⟨ha, hb⟩
          · simp only [τs, if_neg hj₁nZs, hτ1] at ha; linarith [ht.1]
          · rcases le_max_iff.mp (hN.2.2 (σ₁ is) j₁' j₀) with hc | hc <;> linarith
        · have hj₁nZs : j₁' ∉ Zs := fun h => hj₁nZ ((hmemZs j₁').mp h).1
          have hj₂nZs : j₂' ∉ Zs := fun h => hj₂nZ ((hmemZs j₂').mp h).1
          rcases h12 with ha | ha
          · simp only [WitnessHolds, τs, if_neg hj₁nZs, if_neg hj₂nZs, hτ1, hτ2] at ha
            have := hL₁.2.2.1 j₁' j₁'
            rw [hτ1] at this; linarith [le_max_left (N j₁' j₁') (N j₂' j₂')]
          · simp only [WitnessHolds] at ha
            have htri := hN.2.2 j₁' j₂' j₀; rw [hN.1 j₁' j₀] at htri
            rcases le_max_iff.mp htri with hc | hc
            · linarith [le_max_left (N j₁' j₁') (N j₂' j₂')]
            · linarith [le_max_right (N j₁' j₁') (N j₂' j₂')]
      obtain ⟨u₁, hu₁Bad⟩ := hBad_ne
      have hu₁Q : u₁ ∈ Q := ((hmemBad u₁).mp hu₁Bad).1
      have hinfo : M i₀ i₀ + 2 * t < M i₀ is ∧ ∃ ja ∈ QZ, N ja ja + L < M i₀ is := by
        rcases hBad_form u₁ hu₁Bad with ⟨_, _, h1, h2⟩ | ⟨_, _, _, _, _, h1, h2⟩ <;>
          exact ⟨h1, h2⟩
      rcases hinfo with ⟨his_t, ja, hjaQZ, hja_L⟩
      rcases Finset.mem_filter.mp hjaQZ with ⟨hjaZs, hjaQ⟩
      have hja0 : N ja j₀ ≤ M i₀ i₀ + L := (hmemZ' ja).mp ((hmemZs ja).mp hjaZs).1
      have hja_nBad : Sum.inr ja ≠ u₁ := by
        intro he; rw [← he] at hu₁Bad
        rcases hBad_form _ hu₁Bad with ⟨h, _⟩ | ⟨j', h, hj'nZ, _⟩
        · cases h
        · exact hj'nZ (Sum.inr.inj h ▸ ((hmemZs ja).mp hjaZs).1)
      let Q' := insert (Sum.inl i₀) (Q.erase u₁)
      rw [← hswap_card u₁ hu₁Q]
      refine hcap₁ t ht Q' (fun u hu v hv huv => ?_)
      rw [maxPathMat_incomp_iff hM hN hL₁ ht]
      have hpair0 : ∀ w ∈ Q.erase u₁, inc (Sum.inl i₀) w := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwne, hwQ⟩
        cases w with
        | inl i =>
          have hi0 : i ≠ i₀ := fun h => hi₀_not (h ▸ hwQ)
          rcases hQinc _ hwQ _ hjaQ (by simp) with ⟨ha, _⟩ | ⟨_, hb⟩
          · simp only [τs, if_pos hjaZs] at ha
            left; dsimp only [WitnessHolds]; rw [hM.1 i₀ i, max_eq_right (hi₀ i)]; exact ha
          · right; dsimp only [WitnessHolds]
            have heq : N j₀ (σ₁ i) = N (σ₁ i) ja := by
              have h1 : N j₀ ja ≤ M i₀ i₀ + L := by rw [hN.1 j₀ ja]; exact hja0
              exact coph_ultra_eq hN (lt_of_le_of_lt h1 (by linarith [hi₀ i]))
            rw [hσ₁0, heq, max_eq_right (hi₀ i)]; exact hb
        | inr j' =>
          by_cases hj'Zs : j' ∈ Zs
          · left; simp only [WitnessHolds, ((hmemZs j').mp hj'Zs).2]
            refine ⟨his_t, ?_⟩
            by_cases hje : j' = ja
            · subst hje; exact hja_L
            · rcases hQinc _ hwQ _ hjaQ (by simp [hje]) with ha | ha
              · simp only [WitnessHolds, τs, if_pos hj'Zs, if_pos hjaZs] at ha
                linarith [hi₀ (τ ja), hL₁.2.2.1 ja ja, le_max_right (N j' j') (N ja ja)]
              · simp only [WitnessHolds] at ha
                have hle : N j' ja ≤ M i₀ i₀ + L :=
                  le_trans (hN.2.2 j' ja j₀) (max_le ((hmemZ' j').mp ((hmemZs j').mp hj'Zs).1)
                    (by rw [hN.1 j₀ ja]; exact hja0))
                linarith [le_max_left (N j' j') (N ja ja)]
          · by_cases hj'Z : j' ∈ Z
            · left; simp only [WitnessHolds]
              have hmin' : M i₀ is ≤ M i₀ (τ j') := hj₀min j' hj'Z
              refine ⟨lt_of_lt_of_le his_t hmin', ?_⟩
              rcases hQinc _ hjaQ _ hwQ
                (fun e => hj'Zs (Sum.inr.inj e ▸ hjaZs)) with ha | ha
              · simp only [WitnessHolds, τs, if_pos hjaZs, if_neg hj'Zs] at ha
                linarith [le_max_right (N ja ja) (N j' j')]
              · simp only [WitnessHolds] at ha
                have hle : N ja j' ≤ M i₀ i₀ + L :=
                  le_trans (hN.2.2 ja j' j₀)
                    (max_le hja0 (by rw [hN.1 j₀ j']; exact (hmemZ' j').mp hj'Z))
                linarith [le_max_right (N ja ja) (N j' j')]
            · have hgt0 : M i₀ i₀ + L < N j' j₀ := lt_of_not_ge (mt (hmemZ' j').mpr hj'Z)
              have hgt0' : M i₀ i₀ + L < N j₀ j' := by rwa [hN.1 j₀ j']
              by_cases hnw : N j' j' + 2 * (L - t) < N j₀ j'
              · right; simp only [WitnessHolds, hσ₁0]; exact ⟨hnw, hgt0'⟩
              · have hnj : N ja j' = N j' j₀ := coph_ultra_eq hN (by linarith)
                rcases hQinc _ hjaQ _ hwQ
                  (fun e => hj'Z (Sum.inr.inj e ▸ ((hmemZs ja).mp hjaZs).1))
                  with ha | ha
                · simp only [WitnessHolds, τs, if_pos hjaZs, if_neg hj'Zs] at ha
                  left; simp only [WitnessHolds]
                  exact ⟨by linarith [le_max_right (N ja ja) (N j' j')],
                    by linarith [le_max_right (N ja ja) (N j' j')]⟩
                · simp only [WitnessHolds] at ha
                  rw [hnj, ← hN.1 j₀ j'] at ha; linarith [le_max_right (N ja ja) (N j' j')]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact False.elim (huv rfl)
        · exact hpair0 v hv'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact (hinc_symm _ _).mp (hpair0 u hu')
        · rcases Finset.mem_erase.mp hu' with ⟨hune, huQ⟩
          rcases Finset.mem_erase.mp hv' with ⟨hvne, hvQ⟩
          by_contra hni
          rcases hkeep u v (hQinc u huQ v hvQ huv) hni with
            ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j, hj, j', _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hune (hBad_uniq _ ((hmemBad _).mpr
              ⟨huQ, j, Finset.mem_filter.mpr ⟨hj, hvQ⟩, huv, hni⟩) u₁ hu₁Bad)
          · exact hvne (hBad_uniq _ ((hmemBad _).mpr
              ⟨hvQ, j, Finset.mem_filter.mpr ⟨hj, huQ⟩, Ne.symm huv,
                fun h => hni ((hinc_symm _ _).mp h)⟩) u₁ hu₁Bad)
          · exact hvne (hBad_uniq _ ((hmemBad _).mpr
              ⟨hvQ, j, Finset.mem_filter.mpr ⟨hj, huQ⟩, Ne.symm huv,
                fun h => hni ((hinc_symm _ _).mp h)⟩) u₁ hu₁Bad)
          · exact hune (hBad_uniq _ ((hmemBad _).mpr
              ⟨huQ, j, Finset.mem_filter.mpr ⟨hj, hvQ⟩, huv, hni⟩) u₁ hu₁Bad)

private lemma comb_surgery_feasible {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ} {i₀ : Fin n}
    (hcomb : IsCanonicalCombAt M i₀) (hN : IsCophenetic N)
    {σ : Fin n → Fin m} {τ : Fin m → Fin n} {L : ℝ}
    (hL : EndpointCostLe M N σ τ L)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
      IsStrictAntichain (maxPathMat M N σ τ L t) Q → Q.card ≤ k) :
    ∃ (σ' : Fin n → Fin m) (τ' : Fin m → Fin n),
      τ' (σ' i₀) = i₀ ∧ capacityThreshold M N k σ' τ' ≤ L := by
  by_cases hex0 : ∃ j₁ : Fin m, N j₁ (σ i₀) ≤ M i₀ i₀ + L ∧ τ j₁ = i₀
  · rcases hex0 with ⟨j₁, hj₁, hτj₁⟩
    obtain ⟨hc1, _, ha1⟩ := redirectSource_feasible hcomb.1 hN hL hcomb.2.1 hj₁
    exact ⟨redirectSource σ i₀ j₁, τ, by simp [redirectSource, hτj₁],
      (capacityThreshold_le_iff hk hcomb.1 hN).mpr
        ⟨hc1, fun t ht Q hQ => hcap t ht Q (ha1 t ht Q hQ)⟩⟩
  · let Z := @Finset.filter (Fin m) (fun j => N j (σ i₀) ≤ M i₀ i₀ + L)
      (fun _ => Classical.propDecidable _) Finset.univ
    have hZne : Z.Nonempty := ⟨σ i₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by linarith [hL.2.1 i₀ i₀]⟩⟩
    obtain ⟨j₀, hj₀Z, hj₀min⟩ := Z.exists_min_image (fun j => M i₀ (τ j)) hZne
    have hres := comb_surgery_core hk hcomb hN hL hcap
      (fun j hj h => hex0 ⟨j, hj, h⟩) j₀ (Finset.mem_filter.mp hj₀Z).2
      (fun j hj => hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    exact ⟨_, _, hres.1, hres.2⟩

/-- Universal exact anchoring for canonical combs: whenever `M` is a canonical comb with essential
trunk lowest leaf `i₀`, `N` is ANY cophenetic matrix on `Fin m`, and `k ≥ max(n, m)`, lowest-leaf
anchoring at `i₀` preserves `d_k(T, S)` with zero distortion (`d_k^anch = d_k^img = d_k`). -/
theorem anchoredDist_eq_of_canonicalComb {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hcomb : IsCanonicalCombAt M i₀) (hN : IsCophenetic N) :
    anchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hcomb.1) (treeOfMatrix hm N hN) k ∧
    imageAnchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hcomb.1) (treeOfMatrix hm N hN) k := by
  have hM := hcomb.1
  obtain ⟨σ, τ, heq, _⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
  have hf := (capacityThreshold_le_iff hk hM hN).mp (le_rfl : capacityThreshold M N k σ τ ≤ _)
  obtain ⟨σ', τ', hfix, hle⟩ := comb_surgery_feasible hk hcomb hN hf.1 hf.2
  obtain ⟨_, _, _, _, hamin⟩ := anchoredDist_attained hm M N k i₀
  have hchain := intr_le_img_le_anch hn hm hk hM hN i₀
  have hub : anchoredDist M N k i₀ ≤
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k := by
    rw [heq]; exact le_trans (hamin σ' τ' hfix) hle
  exact ⟨le_antisymm hub (le_trans hchain.1 hchain.2),
    le_antisymm (le_trans hchain.2 hub) hchain.1⟩

/-- Exact preservation for `n ≤ 2`: whenever the source merge tree has at most two leaves (`n ≤ 2`),
lowest-leaf anchoring preserves `d_k(T, S)` identically for every target size `m ≥ 1`, every leaf
capacity `k ≥ max(n, m)`, and every globally lowest leaf `i₀` of `M`. -/
theorem anchoredDist_eq_of_two_leaves {n m k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀) :
    anchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ∧
    imageAnchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k := by
  have hcomb : IsCanonicalCombAt M i₀ := by
    refine ⟨hM, hi₀, fun i i' hi hi' hii' => False.elim ?_⟩
    have : i.1 < 2 ∧ i'.1 < 2 ∧ i₀.1 < 2 := ⟨by omega, by omega, by omega⟩
    have : i.1 ≠ i₀.1 := fun h => hi (Fin.ext h)
    have : i'.1 ≠ i₀.1 := fun h => hi' (Fin.ext h)
    have : i.1 ≠ i'.1 := fun h => hii' (Fin.ext h); omega
  exact anchoredDist_eq_of_canonicalComb hn hm hk M N i₀ hcomb hN

/-- Exact anchoring under deep lowest-leaf isolation: whenever every other leaf of `M` merges with
`i₀` strictly above `M i₀ i₀ + 2 d_k(T, S)`, every `d_k`-optimal leaf-map pair `(σ, τ)` is already
anchored at `i₀` (`τ(σ(i₀)) = i₀`), so `d_k^anch(M, N, i₀) = d_k(T, S)`. -/
theorem anchoredDist_eq_of_isolated_lowestLeaf {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (hiso : ∀ i : Fin n, i ≠ i₀ →
      M i₀ i₀ + 2 * intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k < M i₀ i) :
    (∀ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      capacityThreshold M N k σ τ =
        intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k →
      τ (σ i₀) = i₀) ∧
    anchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k := by
  have hauto : ∀ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      capacityThreshold M N k σ τ =
        intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k →
      τ (σ i₀) = i₀ := by
    intro σ τ heq
    have hL := ((capacityThreshold_le_iff hk hM hN).mp (le_of_eq heq)).1
    by_contra hne; linarith [hL.2.2.2.1 i₀, hiso (τ (σ i₀)) hne]
  refine ⟨hauto, ?_⟩
  obtain ⟨σ, τ, heq, _⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
  obtain ⟨_, _, _, _, hamin⟩ := anchoredDist_attained hm M N k i₀
  have hchain := intr_le_img_le_anch hn hm hk hM hN i₀
  refine le_antisymm ?_ (le_trans hchain.1 hchain.2)
  exact le_trans (hamin σ τ (hauto σ τ heq.symm)) (le_of_eq heq.symm)

/-- Adaptive half-radius lowest-leaf surgery theorem: for every `k ≥ max(n, m)`, every globally
lowest leaf `i₀` of `M`, and every leaf-map pair `(σ, τ)`, choosing `j₁` in the radius-`L` ball
`{j : N j (σ i₀) ≤ M i₀ i₀ + L}` (`L = Λ_k(σ, τ)`) minimizing `M i₀ (τ j)` yields an explicitly
anchored pair `(σ_♯, τ_♯)` with `τ_♯(σ_♯(i₀)) = i₀` and `Λ_k(σ_♯, τ_♯) ≤ (3 / 2) Λ_k(σ, τ)`. -/
theorem adaptive_surgery_three_halves_bound {n m k : ℕ} (hk : max n m ≤ k)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    let L := capacityThreshold M N k σ τ
    ∃ j₁ : Fin m, N j₁ (σ i₀) ≤ M i₀ i₀ + L ∧ let σs := redirectSource σ i₀ j₁
      let τs := adaptiveHalfRadiusTarget M N τ L i₀ j₁
      τs (σs i₀) = i₀ ∧ capacityThreshold M N k σs τs ≤ (3 / 2 : ℝ) * L := by
  intro L
  have hf := (capacityThreshold_le_iff hk hM hN).mp (le_rfl : L ≤ L)
  have hL := hf.1
  have hcap := hf.2
  let Z : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun j => N j (σ i₀) ≤ M i₀ i₀ + L)
      (fun _ => Classical.propDecidable _) Finset.univ
  have hmemZ : ∀ j, j ∈ Z ↔ N j (σ i₀) ≤ M i₀ i₀ + L := fun _ => Finset.mem_filter.trans
    ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hZne : Z.Nonempty := ⟨σ i₀, (hmemZ _).mpr (by linarith [hL.2.1 i₀ i₀])⟩
  obtain ⟨j₀, hj₀Z, hj₀min⟩ := Z.exists_min_image (fun j => M i₀ (τ j)) hZne
  have hj₀_le : N j₀ (σ i₀) ≤ M i₀ i₀ + L := (hmemZ j₀).mp hj₀Z
  refine ⟨j₀, hj₀_le, ?_⟩
  intro σ₁ τs
  have hσ₁0 : σ₁ i₀ = j₀ := by simp [σ₁, redirectSource]
  let P : Fin m → Prop := fun j =>
    j = j₀ ∨ (N j j₀ ≤ M i₀ i₀ + L / 2 ∧ M i₀ (τ j) = M i₀ (τ j₀))
  have hτs : ∀ j, τs j = @ite _ (P j) (Classical.propDecidable _) i₀ (τ j) := fun _ => rfl
  have hfix : τs (σ₁ i₀) = i₀ := by rw [hσ₁0, hτs]; exact if_pos (Or.inl rfl)
  refine ⟨hfix, ?_⟩
  obtain ⟨hL₁, hball, hanti₁⟩ := redirectSource_feasible hM hN hL hi₀ hj₀_le
  have hcap₁ : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
      IsStrictAntichain (maxPathMat M N σ₁ τ L t) Q → Q.card ≤ k :=
    fun t ht Q hQ => hcap t ht Q (hanti₁ t ht Q hQ)
  have hmemZ' : ∀ j, j ∈ Z ↔ N j j₀ ≤ M i₀ i₀ + L := fun j => (hmemZ j).trans (hball j).symm
  let is := τ j₀
  have his2L : M i₀ is ≤ M i₀ i₀ + 2 * L := by
    have h0 : M i₀ (τ (σ₁ i₀)) - M i₀ i₀ ≤ 2 * L := hL₁.2.2.2.1 i₀; rw [hσ₁0] at h0; linarith
  have hP_M : ∀ j, P j → M i₀ (τ j) = M i₀ is := by
    intro j hj
    rcases hj with rfl | ⟨_, h2⟩
    · rfl
    · exact h2
  have hP_Z : ∀ j, P j → N j j₀ ≤ M i₀ i₀ + L := by
    intro j hj
    rcases hj with rfl | ⟨h1, _⟩
    · exact (hmemZ' j).mp hj₀Z
    · linarith [hL.1]
  have hP_pair : ∀ j₁ j₂, P j₁ → P j₂ → j₁ ≠ j₂ → N j₁ j₂ ≤ M i₀ i₀ + L / 2 := by
    intro j₁ j₂ h1 h2 hne
    rcases h1 with rfl | ⟨ha, _⟩
    · rcases h2 with rfl | ⟨hb, _⟩
      · exact False.elim (hne rfl)
      · rw [hN.1 j₁ j₂]; exact hb
    · rcases h2 with rfl | ⟨hb, _⟩
      · exact ha
      · exact le_trans (hN.2.2 j₁ j₂ j₀) (max_le ha (by rw [hN.1 j₀ j₂]; exact hb))
  have hP_out : ∀ j j', P j → ¬ P j' →
      (M i₀ i₀ + L / 2 < N j₀ j' ∧ N j j' = N j₀ j') ∨
      (N j₀ j' ≤ M i₀ i₀ + L / 2 ∧ M i₀ is < M i₀ (τ j') ∧ M (τ j) (τ j') = M i₀ (τ j')) := by
    intro j j' hj hj'
    by_cases hgt : M i₀ i₀ + L / 2 < N j₀ j'
    · left
      refine ⟨hgt, ?_⟩
      rcases hj with rfl | ⟨ha, _⟩
      · rfl
      · rw [hN.1 j₀ j']; exact coph_ultra_eq hN (lt_of_le_of_lt ha (by rwa [hN.1 j' j₀]))
    · right
      have hle : N j₀ j' ≤ M i₀ i₀ + L / 2 := le_of_not_gt hgt
      have hle' : N j' j₀ ≤ M i₀ i₀ + L / 2 := by rwa [hN.1 j' j₀]
      have hj'Z : j' ∈ Z := (hmemZ' j').mpr (by linarith [hL.1])
      have hmin' : M i₀ is ≤ M i₀ (τ j') := hj₀min j' hj'Z
      have hneM : M i₀ (τ j') ≠ M i₀ is := fun he => hj' (Or.inr ⟨hle', he⟩)
      have hltM : M i₀ is < M i₀ (τ j') := lt_of_le_of_ne hmin' hneM.symm
      refine ⟨hle, hltM, ?_⟩
      rw [hM.1 i₀ (τ j')]
      exact coph_ultra_eq hM (by
        have h1 : M (τ j) i₀ = M i₀ is := (hM.1 (τ j) i₀).trans (hP_M j hj)
        have h2 : M (τ j') i₀ = M i₀ (τ j') := hM.1 (τ j') i₀; linarith)
  by_cases hdeg : M i₀ is ≤ M i₀ i₀
  · have hMeq : ∀ x j, M x (τs j) = M x (τ j) := by
      intro x j; rw [hτs]
      split_ifs with hj
      · have h0 : M i₀ (τ j) ≤ M i₀ i₀ := by rw [hP_M j hj]; exact hdeg
        apply le_antisymm
        · refine le_trans (hM.2.2 x i₀ (τ j)) (max_le le_rfl ?_)
          rw [hM.1 (τ j) i₀]; exact le_trans h0 (le_trans (hi₀ x) (coph_diag_le_left hM x (τ j)))
        · refine le_trans (hM.2.2 x (τ j) i₀) (max_le le_rfl ?_)
          exact le_trans h0 (le_trans (hi₀ x) (coph_diag_le_left hM x i₀))
      · rfl
    have hMeq2 : ∀ j j', M (τs j) (τs j') = M (τ j) (τ j') := fun j j' => by
      rw [hMeq (τs j) j', hM.1 (τs j) (τ j'), hMeq (τ j') j, hM.1 (τ j') (τ j)]
    have hcost0 : EndpointCostLe M N σ₁ τs L :=
      ⟨hL₁.1, hL₁.2.1, fun j j' => by rw [hMeq2]; exact hL₁.2.2.1 j j',
        fun i => by rw [hMeq]; exact hL₁.2.2.2.1 i,
        fun j => by
          rw [hτs]
          split_ifs with hj
          · rw [hσ₁0]; linarith [hP_Z j hj, hi₀ (τ j), hL₁.2.2.1 j j]
          · exact hL₁.2.2.2.2 j⟩
    have hmat_eq : ∀ t u v, maxPathMat M N σ₁ τs L t u v = maxPathMat M N σ₁ τ L t u v := by
      intro t u v
      unfold maxPathMat; congr 2
      cases u <;> cases v <;> simp only [pairedLeft]
      · rw [hMeq]
      · rename_i j i; simp only [hMeq i j]
      · rw [hMeq2]
    have hleL : capacityThreshold M N k σ₁ τs ≤ L := by
      rw [capacityThreshold_le_iff hk hM hN]
      refine ⟨hcost0, fun t ht Q hQ => hcap₁ t ht Q (fun u hu v hv huv => ?_)⟩
      simpa only [← hmat_eq t] using hQ u hu v hv huv
    linarith [hL.1]
  · have his_gt : M i₀ i₀ < M i₀ is := lt_of_not_ge hdeg
    have hLpos : 0 < L := by linarith
    let L' := (3 / 2 : ℝ) * L
    have hL'eq : L' = (3 / 2 : ℝ) * L := rfl
    have hLs : EndpointCostLe M N σ₁ τs L' := by
      refine ⟨by linarith, fun i i' => by linarith [hL₁.2.1 i i'], ?_, ?_, ?_⟩
      · have hrev1 : ∀ j j', P j → ¬ P j' → M i₀ (τ j') - N j j' ≤ L' := by
          intro j j' hj hj'
          rcases hP_out j j' hj hj' with ⟨hgt, hnj⟩ | ⟨_, _, hmj⟩
          · rw [hnj]
            rcases le_max_iff.mp (hM.2.2 i₀ (τ j') is) with hc | hc
            · linarith
            · linarith [hL₁.2.2.1 j₀ j']
          · rw [← hmj]; linarith [hL₁.2.2.1 j j']
        intro j j'; rw [hτs j, hτs j']
        split_ifs with hj hj' hj'
        · linarith [hi₀ (τ j), hL₁.2.2.1 j j, coph_diag_le_left hN j j']
        · exact hrev1 j j' hj hj'
        · rw [hM.1 (τ j) i₀, hN.1 j j']; exact hrev1 j' j hj' hj
        · linarith [hL₁.2.2.1 j j']
      · intro i; rw [hτs (σ₁ i)]
        split_ifs with hs
        · have htri := hM.2.2 i i₀ (τ (σ₁ i)); rw [hM.1 (τ (σ₁ i)) i₀, hP_M _ hs] at htri
          rcases le_max_iff.mp htri with hc | hc
          · linarith [hL₁.2.2.2.1 i]
          · linarith [hi₀ i]
        · linarith [hL₁.2.2.2.1 i]
      · intro j; rw [hτs j]
        split_ifs with hj
        · rw [hσ₁0]; linarith [hP_Z j hj, hi₀ (τ j), hL₁.2.2.1 j j]
        · linarith [hL₁.2.2.2.2 j]
    rw [capacityThreshold_le_iff hk hM hN]
    refine ⟨hLs, fun s hs Q hQ => ?_⟩
    let sb := L' - s
    let incs : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop := fun u v =>
      WitnessHolds M N σ₁ τs false u v L' s ∨ WitnessHolds M N σ₁ τs true u v L' s
    let incAt : ℝ → Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop := fun t u v =>
      WitnessHolds M N σ₁ τ false u v L t ∨ WitnessHolds M N σ₁ τ true u v L t
    have hQinc : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → incs u v := fun u hu v hv huv =>
      (maxPathMat_incomp_iff hM hN hLs hs u v).mp (hQ u hu v hv huv)
    have hincAt_symm : ∀ t u v, incAt t u v ↔ incAt t v u := fun t u v =>
      or_congr (witnessHolds_symm hM hN σ₁ τ false u v L t)
        (witnessHolds_symm hM hN σ₁ τ true u v L t)
    have hnotP : ∀ u : Fin n ⊕ Fin m, (∀ j, P j → u ≠ Sum.inr j) →
        ∀ j, u = Sum.inr j → τs j = τ j := by
      intro u hu j hje; rw [hτs j]; exact if_neg (fun hp => hu j hp hje)
    have hmono_out : ∀ t : ℝ, t ≤ s → L - t ≤ sb →
        ∀ u v, (∀ j, P j → u ≠ Sum.inr j) → (∀ j, P j → v ≠ Sum.inr j) →
          incs u v → incAt t u v := by
      intro t hts htb u v hu hv h1
      rcases h1 with hf | htr
      · left
        cases u <;> cases v <;> simp only [WitnessHolds] at hf ⊢
        · linarith
        · rename_i i j
          rw [hnotP _ hv j rfl] at hf; exact ⟨by linarith [hf.1], by linarith [hf.2]⟩
        · rename_i j i
          rw [hnotP _ hu j rfl] at hf; exact ⟨by linarith [hf.1], by linarith [hf.2]⟩
        · rename_i j j'; rw [hnotP _ hu j rfl, hnotP _ hv j' rfl] at hf; linarith
      · right
        cases u <;> cases v <;> simp only [WitnessHolds] at htr ⊢
        · linarith
        · exact ⟨by linarith [htr.1], by linarith [htr.2]⟩
        · exact ⟨by linarith [htr.1], by linarith [htr.2]⟩
        · linarith
    let QW := @Finset.filter (Fin m) (fun j => P j ∧ Sum.inr j ∈ Q)
      (fun _ => Classical.propDecidable _) Finset.univ
    have hmemQW : ∀ j, j ∈ QW ↔ P j ∧ Sum.inr j ∈ Q := fun j =>
      (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) Finset.univ j).trans
        ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    by_cases hQWem : QW = ∅
    · have hno : ∀ u ∈ Q, ∀ j, P j → u ≠ Sum.inr j := by
        intro u hu j hp hje; rw [hje] at hu
        have : j ∈ QW := (hmemQW j).mpr ⟨hp, hu⟩
        rw [hQWem] at this; exact Finset.notMem_empty j this
      let t := min L s
      have ht : t ∈ Set.Icc (0 : ℝ) L := ⟨le_min (le_of_lt hLpos) hs.1, min_le_left _ _⟩
      have htb : L - t ≤ sb := by
        dsimp only [t]; rcases min_choice L s with hm1 | hm1 <;> rw [hm1] <;> linarith [hs.2]
      refine hcap₁ t ht Q (fun u hu v hv huv => ?_)
      rw [maxPathMat_incomp_iff hM hN hL₁ ht]
      exact hmono_out t (min_le_right _ _) htb u v (hno u hu) (hno v hv) (hQinc u hu v hv huv)
    · have hQWne : QW.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQWem
      have hi₀_not : Sum.inl i₀ ∉ Q := by
        intro hi0Q
        obtain ⟨j, hj⟩ := hQWne
        rcases (hmemQW j).mp hj with ⟨hpj, hjQ⟩
        rcases hQinc _ hi0Q _ hjQ (by simp) with ⟨ha, _⟩ | ⟨_, hb⟩
        · rw [hτs j, if_pos hpj] at ha; linarith [hs.1]
        · rw [hσ₁0, hN.1 j₀ j] at hb; linarith [hP_Z j hpj]
      have hswap_card : ∀ w ∈ Q, (insert (Sum.inl i₀) (Q.erase w)).card = Q.card := by
        intro w hw
        have hnot : Sum.inl i₀ ∉ Q.erase w := fun h => hi₀_not (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hw]
        have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨w, hw⟩; omega
      have hQW_no_M : ∀ j₁ j₂, P j₁ → P j₂ →
          ¬ WitnessHolds M N σ₁ τs false (Sum.inr j₁) (Sum.inr j₂) L' s := by
        intro j₁ j₂ h1 h2 hf; simp only [WitnessHolds, hτs j₁, hτs j₂, if_pos h1, if_pos h2] at hf
        linarith [hi₀ (τ j₁), hL₁.2.2.1 j₁ j₁, le_max_left (N j₁ j₁) (N j₂ j₂)]
      by_cases hsL : L ≤ s
      · have ht : L ∈ Set.Icc (0 : ℝ) L := ⟨le_of_lt hLpos, le_rfl⟩
        have hsb0 : 0 ≤ sb := by linarith [hs.2]
        refine hcap₁ L ht Q (fun u hu v hv huv => ?_)
        rw [maxPathMat_incomp_iff hM hN hL₁ ht]
        have hstepL : ∀ a b, a ≠ b → incs a b → incAt L a b := by
          have hone : ∀ (j : Fin m) (x : Fin n ⊕ Fin m), P j → Sum.inr j ≠ x →
              incs (Sum.inr j) x → incAt L (Sum.inr j) x := by
            intro j x hpj hne h1
            cases x with
            | inl i =>
              rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [hτs j, if_pos hpj] at ha hb
                have hgt : M i₀ (τ j) < M i i₀ := by rw [hP_M j hpj]; linarith [hi₀ i]
                have heq : M i (τ j) = M i i₀ := by
                  have h1 : M (τ j) i₀ < M i i₀ := by rw [hM.1 (τ j) i₀]; exact hgt
                  rw [hM.1 i (τ j)]; exact coph_ultra_eq hM h1
                exact Or.inl ⟨by rw [heq]; linarith, by rw [heq]; linarith⟩
              · exact Or.inr ⟨by linarith, by linarith⟩
            | inr j' =>
              by_cases hpj' : P j'
              · have htr := h1.resolve_left (hQW_no_M j j' hpj hpj')
                simp only [WitnessHolds] at htr
                exact Or.inr (by simp only [WitnessHolds]; linarith)
              · rcases h1 with hf | htr
                · simp only [WitnessHolds, hτs j, hτs j', if_pos hpj, if_neg hpj'] at hf
                  rcases hP_out j j' hpj hpj' with ⟨hgt, hnj⟩ | ⟨_, _, hmj⟩
                  · by_cases hnw : max (N j j) (N j' j') < N j j'
                    · exact Or.inr (by simp only [WitnessHolds]; linarith)
                    · have hltM : M i₀ (τ j) < M i₀ (τ j') := by
                        rw [hP_M j hpj]; linarith
                      have hmj : M (τ j) (τ j') = M i₀ (τ j') := by
                        have h1 : M (τ j) i₀ < M (τ j') i₀ := by
                          rw [hM.1 (τ j) i₀, hM.1 (τ j') i₀]; exact hltM
                        exact (coph_ultra_eq hM h1).trans (hM.1 (τ j') i₀)
                      exact Or.inl (by simp only [WitnessHolds, hmj]; linarith)
                  · exact Or.inl (by simp only [WitnessHolds, hmj]; linarith)
                · simp only [WitnessHolds] at htr
                  exact Or.inr (by simp only [WitnessHolds]; linarith)
          intro a b hab h1
          by_cases ha : ∃ j, P j ∧ a = Sum.inr j
          · rcases ha with ⟨j, hpj, rfl⟩; exact hone j b hpj hab h1
          · by_cases hb : ∃ j, P j ∧ b = Sum.inr j
            · rcases hb with ⟨j, hpj, rfl⟩
              have h1' : incs (Sum.inr j) a := (or_congr
                (witnessHolds_symm hM hN σ₁ τs false a (Sum.inr j) L' s)
                (witnessHolds_symm hM hN σ₁ τs true a (Sum.inr j) L' s)).mp h1
              exact (hincAt_symm L _ _).mp (hone j a hpj (Ne.symm hab) h1')
            · exact hmono_out L hsL (by linarith) a b
                (fun j hp h => ha ⟨j, hp, h⟩) (fun j hp h => hb ⟨j, hp, h⟩) h1
        exact hstepL u v huv (hQinc u hu v hv huv)
      · by_cases hshalf : s ≤ L / 2
        · have hsbL : L ≤ sb := by linarith
          obtain ⟨ja, hjaQW⟩ := hQWne
          rcases (hmemQW ja).mp hjaQW with ⟨hpja, hjaQ⟩
          have hQWuniq : ∀ j₂ ∈ QW, j₂ = ja := by
            intro j₂ hj₂
            by_contra hne
            rcases (hmemQW j₂).mp hj₂ with ⟨hp2, hj₂Q⟩
            have htr := (hQinc _ hjaQ _ hj₂Q (by simp [Ne.symm hne])).resolve_left
              (hQW_no_M ja j₂ hpja hp2)
            simp only [WitnessHolds] at htr
            linarith [hP_pair ja j₂ hpja hp2 (Ne.symm hne), hi₀ (τ ja), hL₁.2.2.1 ja ja,
              le_max_left (N ja ja) (N j₂ j₂)]
          let Q' := insert (Sum.inl i₀) (Q.erase (Sum.inr ja))
          have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, le_of_lt hLpos⟩
          rw [← hswap_card _ hjaQ]
          refine hcap₁ 0 ht0 Q' (fun u hu v hv huv => ?_)
          rw [maxPathMat_incomp_iff hM hN hL₁ ht0]
          have hno : ∀ x ∈ Q.erase (Sum.inr ja), ∀ j, P j → x ≠ Sum.inr j := by
            intro x hx j hp hxe
            rcases Finset.mem_erase.mp hx with ⟨hxne, hxQ⟩; rw [hxe] at hxne hxQ
            exact hxne (congrArg Sum.inr (hQWuniq j ((hmemQW j).mpr ⟨hp, hxQ⟩)))
          have hpair0 : ∀ w ∈ Q.erase (Sum.inr ja), incAt 0 (Sum.inl i₀) w := by
            intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwne, hwQ⟩
            have h1w := hQinc _ hjaQ _ hwQ (Ne.symm hwne)
            cases w with
            | inl i =>
              rcases h1w with ⟨ha, _⟩ | ⟨_, hb⟩
              · rw [hτs ja, if_pos hpja] at ha
                left; dsimp only [WitnessHolds]
                rw [hM.1 i₀ i, max_eq_right (hi₀ i)]; linarith [hs.1]
              · right; dsimp only [WitnessHolds]
                have h1 : N j₀ ja ≤ M i₀ i₀ + L := by rw [hN.1 j₀ ja]; exact hP_Z ja hpja
                have h2 : M i₀ i₀ + L < N (σ₁ i) ja := by linarith [hi₀ i, hb, hLpos, hL'eq]
                have heq := coph_ultra_eq hN (lt_of_le_of_lt h1 h2)
                rw [hσ₁0, heq, max_eq_right (hi₀ i)]; linarith
            | inr j' =>
              have hnp : ¬ P j' := fun hp => hno (Sum.inr j') hw j' hp rfl
              rcases h1w with hf | htr
              · simp only [WitnessHolds, hτs ja, hτs j', if_pos hpja, if_neg hnp] at hf
                left; simp only [WitnessHolds]
                exact ⟨by linarith [hi₀ (τ ja), hL₁.2.2.1 ja ja, le_max_left (N ja ja) (N j' j')],
                  by linarith [le_max_right (N ja ja) (N j' j')]⟩
              · simp only [WitnessHolds] at htr
                right; simp only [WitnessHolds, hσ₁0]
                have hgt1 : M i₀ i₀ + L < N ja j' :=
                  by linarith [hi₀ (τ ja), hL₁.2.2.1 ja ja, le_max_left (N ja ja) (N j' j')]
                have heq : N j₀ j' = N ja j' := by
                  have h1 : N j₀ ja ≤ M i₀ i₀ + L := by rw [hN.1 j₀ ja]; exact hP_Z ja hpja
                  have h2 : M i₀ i₀ + L < N j' ja := by rw [hN.1 j' ja]; exact hgt1
                  exact (coph_ultra_eq hN (lt_of_le_of_lt h1 h2)).trans (hN.1 j' ja)
                rw [heq]; exact ⟨by linarith [le_max_right (N ja ja) (N j' j')], hgt1⟩
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact False.elim (huv rfl)
            · exact hpair0 v hv'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact (hincAt_symm 0 _ _).mp (hpair0 u hu')
            · exact hmono_out 0 hs.1 (by linarith) u v (hno u hu') (hno v hv')
                (hQinc u (Finset.mem_of_mem_erase hu') v (Finset.mem_of_mem_erase hv') huv)
        · have hs_gt : L / 2 < s := lt_of_not_ge hshalf
          have hs_lt : s < L := lt_of_not_ge hsL
          have hts : s ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, le_of_lt hs_lt⟩
          let tb := L - s
          have hsb_eq : sb = tb + L / 2 := by dsimp [sb, tb, L']; ring
          by_cases hcase3A : ∃ ja ∈ QW, M i₀ i₀ + L / 2 < N ja ja + 2 * tb
          · rcases hcase3A with ⟨ja, hjaQW, hjagt⟩
            rcases (hmemQW ja).mp hjaQW with ⟨hpja, hjaQ⟩
            have hQWuniq : ∀ j₂ ∈ QW, j₂ = ja := by
              intro j₂ hj₂
              by_contra hne
              rcases (hmemQW j₂).mp hj₂ with ⟨hp2, hj₂Q⟩
              have htr := (hQinc _ hjaQ _ hj₂Q (by simp [Ne.symm hne])).resolve_left
                (hQW_no_M ja j₂ hpja hp2)
              simp only [WitnessHolds] at htr
              linarith [hP_pair ja j₂ hpja hp2 (Ne.symm hne), le_max_left (N ja ja) (N j₂ j₂)]
            have hno : ∀ x ∈ Q.erase (Sum.inr ja), ∀ j, P j → x ≠ Sum.inr j := by
              intro x hx j hp hxe
              rcases Finset.mem_erase.mp hx with ⟨hxne, hxQ⟩; rw [hxe] at hxne hxQ
              exact hxne (congrArg Sum.inr (hQWuniq j ((hmemQW j).mpr ⟨hp, hxQ⟩)))
            let Q' := insert (Sum.inl i₀) (Q.erase (Sum.inr ja))
            rw [← hswap_card _ hjaQ]
            refine hcap₁ s hts Q' (fun u hu v hv huv => ?_)
            rw [maxPathMat_incomp_iff hM hN hL₁ hts]
            have hpair0 : ∀ w ∈ Q.erase (Sum.inr ja), incAt s (Sum.inl i₀) w := by
              intro w hw
              rcases Finset.mem_erase.mp hw with ⟨hwne, hwQ⟩
              have h1w := hQinc _ hjaQ _ hwQ (Ne.symm hwne)
              cases w with
              | inl i =>
                rcases h1w with ⟨ha, _⟩ | ⟨ha, hb⟩
                · rw [hτs ja, if_pos hpja] at ha
                  left; dsimp only [WitnessHolds]
                  rw [hM.1 i₀ i, max_eq_right (hi₀ i)]; exact ha
                · right; dsimp only [WitnessHolds]
                  have h1 : N j₀ ja ≤ M i₀ i₀ + L := by rw [hN.1 j₀ ja]; exact hP_Z ja hpja
                  have h2 : M i₀ i₀ + L < N (σ₁ i) ja := by linarith [hi₀ i, hb, hLpos, hL'eq]
                  have heq := coph_ultra_eq hN (lt_of_le_of_lt h1 h2)
                  rw [hσ₁0, heq, max_eq_right (hi₀ i)]; linarith
              | inr j' =>
                have hnp : ¬ P j' := fun hp => hno (Sum.inr j') hw j' hp rfl
                rcases h1w with hf | htr
                · simp only [WitnessHolds, hτs ja, hτs j', if_pos hpja, if_neg hnp] at hf
                  left; simp only [WitnessHolds]
                  exact ⟨by linarith [le_max_left (N ja ja) (N j' j')],
                    by linarith [le_max_right (N ja ja) (N j' j')]⟩
                · simp only [WitnessHolds] at htr
                  right; simp only [WitnessHolds, hσ₁0]
                  have hgt1 : M i₀ i₀ + L < N ja j' :=
                    by linarith [le_max_left (N ja ja) (N j' j')]
                  have heq : N j₀ j' = N ja j' := by
                    have h1 : N j₀ ja ≤ M i₀ i₀ + L := by rw [hN.1 j₀ ja]; exact hP_Z ja hpja
                    have h2 : M i₀ i₀ + L < N j' ja := by rw [hN.1 j' ja]; exact hgt1
                    exact (coph_ultra_eq hN (lt_of_le_of_lt h1 h2)).trans (hN.1 j' ja)
                  rw [heq]; exact ⟨by linarith [le_max_right (N ja ja) (N j' j')], hgt1⟩
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact False.elim (huv rfl)
              · exact hpair0 v hv'
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (hincAt_symm s _ _).mp (hpair0 u hu')
              · exact hmono_out s le_rfl (by linarith) u v (hno u hu') (hno v hv')
                  (hQinc u (Finset.mem_of_mem_erase hu') v (Finset.mem_of_mem_erase hv') huv)
          · have hQWle : ∀ j ∈ QW, N j j + 2 * tb ≤ M i₀ i₀ + L / 2 :=
              fun j hj => le_of_not_gt (fun h => hcase3A ⟨j, hj, h⟩)
            have hQW_half : ∀ j ∈ QW, N j j₀ ≤ M i₀ i₀ + L / 2 := by
              intro j hj
              rcases ((hmemQW j).mp hj).1 with rfl | ⟨ha, _⟩
              · linarith [hQWle j hj]
              · exact ha
            have hQW_Llt : ∀ j ∈ QW, N j j + L < M i₀ i₀ + 2 * s := fun j hj => by
              linarith [hQWle j hj]
            have hQW_two_s : ∀ j₁ ∈ QW, ∀ j₂ ∈ QW, j₁ ≠ j₂ →
                M (τ j₁) (τ j₂) < M i₀ i₀ + 2 * s := by
              intro j₁ hj₁ j₂ hj₂ hne
              rcases (hmemQW j₁).mp hj₁ with ⟨hp1, hj₁Q⟩
              rcases (hmemQW j₂).mp hj₂ with ⟨hp2, hj₂Q⟩
              have htr := (hQinc _ hj₁Q _ hj₂Q (by simp [hne])).resolve_left
                (hQW_no_M j₁ j₂ hp1 hp2)
              simp only [WitnessHolds] at htr
              have h12 : N j₁ j₂ ≤ M i₀ i₀ + L / 2 := hP_pair j₁ j₂ hp1 hp2 hne
              have h34 : (3 / 2 : ℝ) * L < 2 * s := by
                linarith [hi₀ (τ j₁), hL₁.2.2.1 j₁ j₁, le_max_left (N j₁ j₁) (N j₂ j₂)]
              linarith [hL₁.2.2.1 j₁ j₂]
            by_cases hall : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → incAt s u v
            · refine hcap₁ s hts Q (fun u hu v hv huv => ?_)
              rw [maxPathMat_incomp_iff hM hN hL₁ hts]; exact hall u hu v hv huv
            · let Bad := @Finset.filter (Fin n ⊕ Fin m)
                (fun u => (∀ j, P j → u ≠ Sum.inr j) ∧ ∃ j ∈ QW, ¬ incAt s u (Sum.inr j))
                (fun _ => Classical.propDecidable _) Q
              have hmemBad : ∀ u, u ∈ Bad ↔
                  u ∈ Q ∧ (∀ j, P j → u ≠ Sum.inr j) ∧ ∃ j ∈ QW, ¬ incAt s u (Sum.inr j) :=
                fun u => @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) Q u
              have hpair_fail : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ incAt s u v →
                  u ∈ Bad ∨ v ∈ Bad := by
                intro u hu v hv huv hni
                have h1 := hQinc u hu v hv huv
                by_cases huP : ∃ j, P j ∧ u = Sum.inr j
                · rcases huP with ⟨j₁, hp1, rfl⟩
                  have hj₁QW : j₁ ∈ QW := (hmemQW j₁).mpr ⟨hp1, hu⟩
                  by_cases hvP : ∃ j, P j ∧ v = Sum.inr j
                  · rcases hvP with ⟨j₂, hp2, rfl⟩
                    have htr := h1.resolve_left (hQW_no_M j₁ j₂ hp1 hp2)
                    simp only [WitnessHolds] at htr
                    exact False.elim (hni (Or.inr (by simp only [WitnessHolds]; linarith)))
                  · exact Or.inr ((hmemBad v).mpr ⟨hv, fun j hp h => hvP ⟨j, hp, h⟩,
                      j₁, hj₁QW, fun h => hni ((hincAt_symm s _ _).mp h)⟩)
                · by_cases hvP : ∃ j, P j ∧ v = Sum.inr j
                  · rcases hvP with ⟨j₂, hp2, rfl⟩
                    exact Or.inl ((hmemBad u).mpr ⟨hu, fun j hp h => huP ⟨j, hp, h⟩,
                      j₂, (hmemQW j₂).mpr ⟨hp2, hv⟩, hni⟩)
                  · exact False.elim (hni (hmono_out s le_rfl (by linarith) u v
                      (fun j hp h => huP ⟨j, hp, h⟩) (fun j hp h => hvP ⟨j, hp, h⟩) h1))
              have hBad_ne : Bad.Nonempty := by
                by_contra hem
                apply hall
                intro u hu v hv huv
                by_contra hni
                rcases hpair_fail u hu v hv huv hni with h | h <;>
                  (rw [Finset.not_nonempty_iff_eq_empty.mp hem] at h; exact Finset.notMem_empty _ h)
              have hBad_form : ∀ u ∈ Bad,
                  (∃ i : Fin n, u = Sum.inl i ∧ M i₀ i₀ + 2 * s < M i₀ is ∧
                    N (σ₁ i) j₀ ≤ M i i + L ∧
                    ∃ j ∈ QW, M i (τ j) ≤ M i i + 2 * s) ∨
                  (∃ j' : Fin m, u = Sum.inr j' ∧ ¬ P j' ∧ M i₀ i₀ + 2 * s < M i₀ is ∧
                    M i₀ i₀ + L / 2 < N j₀ j' ∧ N j₀ j' ≤ N j' j' + 2 * tb ∧
                    ∃ j ∈ QW, M (τ j) (τ j') ≤ N j' j' + L) := by
                intro u hu
                rcases (hmemBad u).mp hu with ⟨huQ, huno, j, hjQW, hni⟩
                rcases (hmemQW j).mp hjQW with ⟨hpj, hjQ⟩
                have h1 := hQinc u huQ _ hjQ (huno j hpj)
                cases u with
                | inl i =>
                  left
                  have hmf := h1.resolve_right (fun h =>
                    hni (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩))
                  simp only [WitnessHolds, hτs j, if_pos hpj] at hmf
                  have hmlt : M i (τ j) ≤ M i i + 2 * s := by
                    by_contra hgt
                    have hgt' : M i i + 2 * s < M i (τ j) := lt_of_not_ge hgt
                    exact hni (Or.inl ⟨hgt', lt_trans
                      (lt_of_lt_of_le (hQW_Llt j hjQW) (by linarith [hi₀ i])) hgt'⟩)
                  have heqM : M i i₀ = M i₀ is := by
                    have h1 : M (τ j) i < M i₀ i := by
                      rw [hM.1 (τ j) i, hM.1 i₀ i]; exact lt_of_le_of_lt hmlt hmf.1
                    have he := coph_ultra_eq hM h1
                    rw [hM.1 (τ j) i₀, hP_M j hpj, hM.1 i₀ i] at he; exact he.symm
                  have hnj : N (σ₁ i) j ≤ M i i + L := by
                    by_contra hgt
                    have h2 : N (σ₁ i) j ≤ N j j + 2 * tb := le_of_not_gt
                      (fun h => hni (Or.inr ⟨h, lt_of_not_ge hgt⟩))
                    linarith [hQWle j hjQW, hi₀ i]
                  have hn0 : N (σ₁ i) j₀ ≤ M i i + L :=
                    le_trans (hN.2.2 (σ₁ i) j₀ j)
                      (max_le hnj (by linarith [hQW_half j hjQW, hi₀ i]))
                  exact ⟨i, rfl, by linarith [hi₀ i, hmf.1], hn0, j, hjQW, hmlt⟩
                | inr j' =>
                  right
                  have hnp : ¬ P j' := fun hp => huno j' hp rfl
                  have hmf := h1.resolve_right (fun h => by
                    simp only [WitnessHolds] at h
                    exact hni (Or.inr (by simp only [WitnessHolds]; linarith)))
                  simp only [WitnessHolds, hτs j', hτs j, if_neg hnp, if_pos hpj] at hmf
                  rw [hM.1 (τ j') i₀] at hmf
                  rcases hP_out j j' hpj hnp with ⟨hgt0, hnj⟩ | ⟨_, _, hmj⟩
                  · have hnf : N j' j ≤ max (N j' j') (N j j) + 2 * tb :=
                      le_of_not_gt (fun h => hni (Or.inr h))
                    rw [hN.1 j' j, hnj] at hnf
                    have hnle : N j₀ j' ≤ N j' j' + 2 * tb := by
                      rcases max_choice (N j' j') (N j j) with hm1 | hm1 <;> rw [hm1] at hnf
                      · exact hnf
                      · linarith [hQWle j hjQW]
                    have hbj : N j j < N j' j' := by linarith [hQWle j hjQW]
                    have hmle : M (τ j) (τ j') ≤ N j' j' + L := by
                      have h2 : M (τ j') (τ j) ≤ max (N j' j') (N j j) + L :=
                        le_of_not_gt (fun h => hni (Or.inl h))
                      rw [hM.1 (τ j') (τ j), max_eq_left (le_of_lt hbj)] at h2; exact h2
                    have heqM : M i₀ (τ j') = M i₀ is := by
                      have hlt : M (τ j) (τ j') < M i₀ (τ j') :=
                        by linarith [le_max_left (N j' j') (N j j)]
                      have he := coph_ultra_eq hM hlt
                      rw [← hP_M j hpj, hM.1 i₀ (τ j), he]
                    exact ⟨j', rfl, hnp,
                      by linarith [le_max_left (N j' j') (N j j)], hgt0, hnle, j, hjQW, hmle⟩
                  · exact False.elim (hni (Or.inl (by
                      simp only [WitnessHolds]; rw [hM.1 (τ j') (τ j), hmj]; linarith)))
              have hBad_uniq : ∀ u₁ ∈ Bad, ∀ u₂ ∈ Bad, u₁ = u₂ := by
                intro u₁ hu₁ u₂ hu₂
                by_contra hne
                have h12 := hQinc u₁ ((hmemBad u₁).mp hu₁).1 u₂ ((hmemBad u₂).mp hu₂).1 hne
                rcases hBad_form u₁ hu₁ with
                  ⟨i₁, rfl, _, hn1, j₁, hj₁, hm1⟩ |
                  ⟨j₁', rfl, hnp1, _, hg1, hn1, j₁, hj₁, hm1⟩ <;>
                rcases hBad_form u₂ hu₂ with
                  ⟨i₂, rfl, _, hn2, j₂, hj₂, hm2⟩ |
                  ⟨j₂', rfl, hnp2, _, hg2, hn2, j₂, hj₂, hm2⟩
                · rcases h12 with hf | htr
                  · simp only [WitnessHolds] at hf
                    have hch := coph_chain4 hM i₁ (τ j₁) (τ j₂) i₂
                    have hmid : M (τ j₁) (τ j₂) ≤ max (M i₁ i₁) (M i₂ i₂) + 2 * s := by
                      by_cases hje : j₁ = j₂
                      · subst hje
                        linarith [coph_diag_le_right hM i₁ (τ j₁), le_max_left (M i₁ i₁) (M i₂ i₂)]
                      · linarith [hQW_two_s j₁ hj₁ j₂ hj₂ hje, hi₀ i₁,
                          le_max_left (M i₁ i₁) (M i₂ i₂)]
                    rw [hM.1 (τ j₂) i₂] at hch
                    have hub : M i₁ i₂ ≤ max (M i₁ i₁) (M i₂ i₂) + 2 * s :=
                      le_trans hch (max_le (by linarith [le_max_left (M i₁ i₁) (M i₂ i₂)])
                        (max_le hmid (by linarith [le_max_right (M i₁ i₁) (M i₂ i₂)])))
                    linarith
                  · simp only [WitnessHolds] at htr
                    rcases le_max_iff.mp (hN.2.2 (σ₁ i₁) (σ₁ i₂) j₀) with hc | hc
                    · linarith [le_max_left (M i₁ i₁) (M i₂ i₂)]
                    · rw [hN.1 j₀ (σ₁ i₂)] at hc; linarith [le_max_right (M i₁ i₁) (M i₂ i₂)]
                · rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · rw [hτs j₂', if_neg hnp2] at ha hb
                    have hch := coph_chain4 hM i₁ (τ j₁) (τ j₂) (τ j₂')
                    have hmid : M (τ j₁) (τ j₂) ≤ M i₁ i₁ + 2 * s := by
                      by_cases hje : j₁ = j₂
                      · subst hje; linarith [coph_diag_le_right hM i₁ (τ j₁)]
                      · linarith [hQW_two_s j₁ hj₁ j₂ hj₂ hje, hi₀ i₁]
                    rcases le_max_iff.mp hch with hc | hc
                    · linarith
                    · rcases le_max_iff.mp hc with hc | hc <;> linarith
                  · rcases le_max_iff.mp (hN.2.2 (σ₁ i₁) j₂' j₀) with hc | hc <;> linarith
                · rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · rw [hτs j₁', if_neg hnp1] at ha hb
                    have hch := coph_chain4 hM i₂ (τ j₂) (τ j₁) (τ j₁')
                    have hmid : M (τ j₂) (τ j₁) ≤ M i₂ i₂ + 2 * s := by
                      by_cases hje : j₂ = j₁
                      · subst hje; linarith [coph_diag_le_right hM i₂ (τ j₂)]
                      · linarith [hQW_two_s j₂ hj₂ j₁ hj₁ hje, hi₀ i₂]
                    rcases le_max_iff.mp hch with hc | hc
                    · linarith
                    · rcases le_max_iff.mp hc with hc | hc <;> linarith
                  · rcases le_max_iff.mp (hN.2.2 (σ₁ i₂) j₁' j₀) with hc | hc <;> linarith
                · rcases h12 with hf | htr
                  · simp only [WitnessHolds, hτs j₁', hτs j₂', if_neg hnp1, if_neg hnp2] at hf
                    have hch := coph_chain4 hM (τ j₁') (τ j₁) (τ j₂) (τ j₂')
                    rw [hM.1 (τ j₁') (τ j₁)] at hch
                    have hmid : M (τ j₁) (τ j₂) < N j₁' j₁' + L' := by
                      by_cases hje : j₁ = j₂
                      · subst hje; linarith [coph_diag_le_left hM (τ j₁) (τ j₁')]
                      · linarith [hQW_two_s j₁ hj₁ j₂ hj₂ hje]
                    rcases le_max_iff.mp hch with hc | hc
                    · linarith [le_max_left (N j₁' j₁') (N j₂' j₂')]
                    · rcases le_max_iff.mp hc with hc | hc
                      · linarith [le_max_left (N j₁' j₁') (N j₂' j₂')]
                      · linarith [le_max_right (N j₁' j₁') (N j₂' j₂')]
                  · simp only [WitnessHolds] at htr
                    have htri := hN.2.2 j₁' j₂' j₀; rw [hN.1 j₁' j₀] at htri
                    rcases le_max_iff.mp htri with hc | hc
                    · linarith [le_max_left (N j₁' j₁') (N j₂' j₂')]
                    · linarith [le_max_right (N j₁' j₁') (N j₂' j₂')]
              obtain ⟨u₁, hu₁Bad⟩ := hBad_ne
              have hu₁Q : u₁ ∈ Q := ((hmemBad u₁).mp hu₁Bad).1
              have his_s : M i₀ i₀ + 2 * s < M i₀ is := by
                rcases hBad_form u₁ hu₁Bad with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> exact h
              obtain ⟨ja, hjaQW⟩ := hQWne
              rcases (hmemQW ja).mp hjaQW with ⟨hpja, hjaQ⟩
              let Q' := insert (Sum.inl i₀) (Q.erase u₁)
              rw [← hswap_card u₁ hu₁Q]
              refine hcap₁ s hts Q' (fun u hu v hv huv => ?_)
              rw [maxPathMat_incomp_iff hM hN hL₁ hts]
              have hpair0 : ∀ w ∈ Q.erase u₁, incAt s (Sum.inl i₀) w := by
                intro w hw
                rcases Finset.mem_erase.mp hw with ⟨_, hwQ⟩
                cases w with
                | inl i =>
                  rcases hQinc _ hwQ _ hjaQ (by simp) with ⟨ha, _⟩ | ⟨_, hb⟩
                  · rw [hτs ja, if_pos hpja] at ha
                    left; dsimp only [WitnessHolds]
                    rw [hM.1 i₀ i, max_eq_right (hi₀ i)]; exact ha
                  · right; dsimp only [WitnessHolds]
                    have h1 : N j₀ ja ≤ M i₀ i₀ + L := by rw [hN.1 j₀ ja]; exact hP_Z ja hpja
                    have h2 : M i₀ i₀ + L < N (σ₁ i) ja := by linarith [hi₀ i, hb, hLpos, hL'eq]
                    have heq := coph_ultra_eq hN (lt_of_le_of_lt h1 h2)
                    rw [hσ₁0, heq, max_eq_right (hi₀ i)]; linarith
                | inr j' =>
                  by_cases hpj' : P j'
                  · left; simp only [WitnessHolds, hP_M j' hpj']
                    exact ⟨his_s, lt_trans (hQW_Llt j' ((hmemQW j').mpr ⟨hpj', hwQ⟩)) his_s⟩
                  · have h1w := hQinc _ hjaQ _ hwQ (fun e => hpj' (Sum.inr.inj e ▸ hpja))
                    rcases hP_out ja j' hpja hpj' with ⟨hgt0, hnj⟩ | ⟨hle0, hltM, _⟩
                    · by_cases hnw1 : N j' j' + 2 * tb < N j₀ j'
                      · by_cases hnw2 : M i₀ i₀ + L < N j₀ j'
                        · exact Or.inr ⟨by simp only [hσ₁0]; exact hnw1,
                            by simp only [hσ₁0]; exact hnw2⟩
                        · have hj'Z : j' ∈ Z :=
                            (hmemZ' j').mpr (by rw [hN.1 j' j₀]; exact le_of_not_gt hnw2)
                          have hmin' : M i₀ is ≤ M i₀ (τ j') := hj₀min j' hj'Z
                          left; simp only [WitnessHolds]
                          refine ⟨lt_of_lt_of_le his_s hmin', ?_⟩
                          rcases h1w with hf | htr
                          · simp only [WitnessHolds, hτs ja, hτs j', if_pos hpja,
                              if_neg hpj'] at hf
                            linarith [le_max_right (N ja ja) (N j' j')]
                          · simp only [WitnessHolds] at htr; rw [hnj] at htr
                            linarith [le_max_right (N ja ja) (N j' j'), lt_of_lt_of_le his_s hmin']
                      · rcases h1w with hf | htr
                        · simp only [WitnessHolds, hτs ja, hτs j', if_pos hpja, if_neg hpj'] at hf
                          left; simp only [WitnessHolds]
                          exact ⟨by linarith [le_max_right (N ja ja) (N j' j')],
                            by linarith [le_max_right (N ja ja) (N j' j')]⟩
                        · simp only [WitnessHolds] at htr
                          rw [hnj] at htr; linarith [le_max_right (N ja ja) (N j' j')]
                    · left; simp only [WitnessHolds]
                      refine ⟨lt_trans his_s hltM, ?_⟩
                      rcases h1w with hf | htr
                      · simp only [WitnessHolds, hτs ja, hτs j', if_pos hpja, if_neg hpj'] at hf
                        linarith [le_max_right (N ja ja) (N j' j')]
                      · simp only [WitnessHolds] at htr
                        have hle12 : N ja j' ≤ M i₀ i₀ + L / 2 :=
                          le_trans (hN.2.2 ja j' j₀) (max_le (hQW_half ja hjaQW) hle0)
                        linarith [le_max_right (N ja ja) (N j' j'), lt_trans his_s hltM]
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact False.elim (huv rfl)
                · exact hpair0 v hv'
              · rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact (hincAt_symm s _ _).mp (hpair0 u hu')
                · rcases Finset.mem_erase.mp hu' with ⟨hune, huQ⟩
                  rcases Finset.mem_erase.mp hv' with ⟨hvne, hvQ⟩
                  by_contra hni
                  rcases hpair_fail u huQ v hvQ huv hni with hb | hb
                  · exact hune (hBad_uniq u hb u₁ hu₁Bad)
                  · exact hvne (hBad_uniq v hb u₁ hu₁Bad)

/-- Sharp universal `3 / 2` multiplicative anchoring distortion bound: for all nonempty finite
merge trees `T, S`, every prescribed leaf capacity `k ≥ max(n, m)`, and every globally lowest leaf
`i₀` of `M`, `d_k(T, S) ≤ d_k^img(M, N, i₀) ≤ d_k^anch(M, N, i₀) ≤ (3 / 2) d_k(T, S)`. -/
theorem anchoredDist_le_three_halves_intrinsicDist {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀) :
    let T := treeOfMatrix hn M hM
    let S := treeOfMatrix hm N hN
    intrinsicDist T S k ≤ imageAnchoredDist M N k i₀ ∧
      imageAnchoredDist M N k i₀ ≤ anchoredDist M N k i₀ ∧
      anchoredDist M N k i₀ ≤ (3 / 2 : ℝ) * intrinsicDist T S k := by
  intro T S
  have hchain := intr_le_img_le_anch hn hm hk hM hN i₀
  refine ⟨hchain.1, hchain.2, ?_⟩
  obtain ⟨σ, τ, heq, _⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
  obtain ⟨j₁, _, hfix, hle⟩ := adaptive_surgery_three_halves_bound hk M N i₀ hM hN hi₀ σ τ
  obtain ⟨_, _, _, _, hamin⟩ := anchoredDist_attained hm M N k i₀
  rw [heq]; exact le_trans (hamin _ _ hfix) hle

private lemma capacityThreshold_symm {n m k : ℕ} (hk : max n m ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ}
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    capacityThreshold N M k τ σ = capacityThreshold M N k σ τ := by
  have hk' : max m n ≤ k := by rwa [max_comm]
  have hcost_symm : ∀ {A : Fin n → Fin n → ℝ} {B : Fin m → Fin m → ℝ}
      {f : Fin n → Fin m} {g : Fin m → Fin n} {L : ℝ},
      EndpointCostLe A B f g L → EndpointCostLe B A g f L :=
    fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
  have hle : ∀ {n' m' : ℕ} (hkn : max n' m' ≤ k) (hkm : max m' n' ≤ k)
      {A : Fin n' → Fin n' → ℝ} {B : Fin m' → Fin m' → ℝ}
      (hA : IsCophenetic A) (hB : IsCophenetic B)
      (f : Fin n' → Fin m') (g : Fin m' → Fin n') (L : ℝ),
      capacityThreshold A B k f g ≤ L → capacityThreshold B A k g f ≤ L := by
    intro n' m' hkn hkm A B hA hB f g L h
    rcases (capacityThreshold_le_iff hkn hA hB).mp h with ⟨hL, hcap⟩
    have hL' : EndpointCostLe B A g f L := ⟨hL.1, hL.2.2.1, hL.2.1, hL.2.2.2.2, hL.2.2.2.1⟩
    rw [capacityThreshold_le_iff hkm hB hA]
    refine ⟨hL', fun t ht Q hQ => ?_⟩
    have ht' : L - t ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    let swap : Fin m' ⊕ Fin n' → Fin n' ⊕ Fin m' := Sum.swap
    have hinj : Function.Injective swap := fun a b h => by
      cases a <;> cases b <;> cases h <;> rfl
    rw [← Finset.card_image_of_injective Q hinj]
    refine hcap (L - t) ht' (Q.image swap) (fun u hu v hv huv => ?_)
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hinc := (maxPathMat_incomp_iff hB hA hL' ht a b).mp
      (hQ a ha b hb (fun hab => huv (congrArg swap hab)))
    rw [maxPathMat_incomp_iff hA hB hL ht']
    have hcancel : L - (L - t) = t := by ring
    rcases hinc with hf | htr
    · right
      cases a with
      | inl j =>
        cases b with
        | inl j' => dsimp only [swap, Sum.swap, WitnessHolds] at hf ⊢; rwa [hcancel]
        | inr i =>
          dsimp only [swap, Sum.swap, WitnessHolds] at hf ⊢
          have hs := hB.1 (f i) j; exact ⟨by linarith, by linarith⟩
      | inr i =>
        cases b with
        | inl j =>
          dsimp only [swap, Sum.swap, WitnessHolds] at hf ⊢
          have hs := hB.1 (f i) j; exact ⟨by linarith, by linarith⟩
        | inr i' => dsimp only [swap, Sum.swap, WitnessHolds] at hf ⊢; exact hf
    · left
      cases a with
      | inl j =>
        cases b with
        | inl j' => dsimp only [swap, Sum.swap, WitnessHolds] at htr ⊢; exact htr
        | inr i =>
          dsimp only [swap, Sum.swap, WitnessHolds] at htr ⊢
          have hs := hA.1 i (g j); exact ⟨by linarith, by linarith⟩
      | inr i =>
        cases b with
        | inl j =>
          dsimp only [swap, Sum.swap, WitnessHolds] at htr ⊢
          have hs := hA.1 i (g j); exact ⟨by linarith, by linarith⟩
        | inr i' => dsimp only [swap, Sum.swap, WitnessHolds] at htr ⊢; rwa [hcancel]
  exact le_antisymm (hle hk hk' hM hN σ τ _ le_rfl) (hle hk' hk hN hM τ σ _ le_rfl)

private lemma minCounterexample_reduced :
    IsReducedCophenetic minCounterexampleM ∧ IsReducedCophenetic minCounterexampleN := by
  constructor
  · refine ⟨⟨fun i i' => ?_, fun i i' => ?_, fun i i' w => ?_⟩, fun i i' hne => ?_⟩
    · unfold minCounterexampleM
      by_cases h : i = i'
      · subst h; rfl
      · have h' : i' ≠ i := Ne.symm h; simp only [if_neg h, if_neg h']
        by_cases h0 : i.1 = 0 ∨ i'.1 = 0
        · rw [if_pos h0, if_pos h0.symm]
        · rw [if_neg h0, if_neg (fun hc => h0 hc.symm)]
    · unfold minCounterexampleM
      by_cases h : i = i' <;> simp only [h, ↓reduceIte]
      · norm_num
      · split_ifs <;> norm_num
    · unfold minCounterexampleM
      by_cases h1 : i = i'
      · simp only [if_pos h1]
        split_ifs <;> norm_num
      · simp only [if_neg h1]
        by_cases h2 : i = w
        · subst h2; simp [if_neg h1]
        · by_cases h3 : w = i'
          · subst h3; simp [if_neg h1]
          · have h12 : i.1 ≠ w.1 := fun e => h2 (Fin.ext e)
            have h23 : w.1 ≠ i'.1 := fun e => h3 (Fin.ext e)
            have h13 : i.1 ≠ i'.1 := fun e => h1 (Fin.ext e)
            rw [if_neg h2, if_neg h3]; split_ifs <;>
              first | omega | norm_num
    · unfold minCounterexampleM; simp only [if_neg hne, ↓reduceIte]
      split_ifs <;> norm_num
  · refine ⟨⟨fun j j' => ?_, fun j j' => ?_, fun j j' w => ?_⟩, fun j j' hne => ?_⟩
    · unfold minCounterexampleN
      by_cases h : j = j'
      · subst h; rfl
      · simp [if_neg h, if_neg (Ne.symm h)]
    · unfold minCounterexampleN
      by_cases h : j = j'
      · rw [h, if_pos rfl, max_self]
      · rw [if_neg h, if_pos rfl, if_pos rfl]; norm_num
    · unfold minCounterexampleN
      by_cases h1 : j = j'
      · simp only [if_pos h1]; split_ifs <;> norm_num
      · by_cases h2 : j = w
        · subst h2; simp [if_neg h1]
        · simp only [if_neg h1, if_neg h2]; split_ifs <;> norm_num
    · unfold minCounterexampleN; simp only [if_neg hne, ↓reduceIte]; norm_num

/-- Minimal `(n, m, k) = (3, 2, 3)` counterexample `(M_*, N_*)` and canonical-comb trunk sharpness:
`M_* = [[2, 6, 6], [6, 2, 5], [6, 5, 2]]` and `N_* = [[0, 3], [3, 0]]` are reduced cophenetic
matrices attaining the sharp `3 / 2` anchoring distortion `d_I = d_3 = 2 < 3 = d_3^img = d_3^anch`
at lowest leaf `0` (which is not a canonical-comb trunk), while the tied lowest leaves `1` and `2`
are canonical-comb trunks of `M_*` and satisfy `d_3^anch(M_*, N_*, 1) = d_3^anch(M_*, N_*, 2) = 2`.
-/
theorem minimal_counterexample_three_two_three :
    ∃ (hM : IsReducedCophenetic minCounterexampleM)
      (hN : IsReducedCophenetic minCounterexampleN),
      let T := treeOfMatrix (Nat.le_add_left 1 2) minCounterexampleM hM.1
      let S := treeOfMatrix (Nat.le_add_left 1 1) minCounterexampleN hN.1
      IsLowestLeaf minCounterexampleM 0 ∧
      IsLowestLeaf minCounterexampleN 0 ∧
      interleavingDist T S = 2 ∧
      intrinsicDist T S 3 = 2 ∧
      imageAnchoredDist minCounterexampleM minCounterexampleN 3 0 = 3 ∧
      anchoredDist minCounterexampleM minCounterexampleN 3 0 = 3 ∧
      ¬ IsCanonicalCombAt minCounterexampleM 0 ∧
      IsCanonicalCombAt minCounterexampleM 1 ∧
      IsCanonicalCombAt minCounterexampleM 2 ∧
      anchoredDist minCounterexampleM minCounterexampleN 3 1 = 2 ∧
      anchoredDist minCounterexampleM minCounterexampleN 3 2 = 2 := by
  obtain ⟨hM, hN⟩ := minCounterexample_reduced
  refine ⟨hM, hN, ?_⟩
  intro T S
  have hk : max 3 2 ≤ 3 := by omega
  have hlowM : ∀ i₀ : Fin 3, IsLowestLeaf minCounterexampleM i₀ :=
    fun i₀ i => by simp [minCounterexampleM]
  have hlowN : IsLowestLeaf minCounterexampleN 0 := fun j => by simp [minCounterexampleN]
  have hdI_ge : 2 ≤ interleavingDist T S := by
    obtain ⟨σ, τ, heq, _⟩ := (interleavingDist_eq_min_endpointCost
      (by omega) (by omega) minCounterexampleM minCounterexampleN hM.1 hN.1).2.2.1
    rw [heq]
    have h := (endpointCost_self minCounterexampleM minCounterexampleN σ τ).2.2.1 0 0
    simp only [minCounterexampleM, minCounterexampleN, ↓reduceIte] at h; linarith
  let σu : Fin 3 → Fin 2 := fun i => if i.1 = 2 then 1 else 0
  let τu : Fin 2 → Fin 3 := fun j => if j.1 = 0 then 1 else 2
  have hcostu : EndpointCostLe minCounterexampleM minCounterexampleN σu τu 2 := by
    refine ⟨by norm_num, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [minCounterexampleM, minCounterexampleN, σu]
      split_ifs <;> norm_num
    · have h1 : j.1 = 0 ∨ j.1 = 1 := by omega
      have h2 : j'.1 = 0 ∨ j'.1 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        (simp only [minCounterexampleM, minCounterexampleN, τu, Fin.ext_iff, h1, h2]; norm_num)
    · have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases this with h | h | h <;>
        (have he : i = ⟨i.1, i.2⟩ := rfl; simp only [minCounterexampleM, σu, τu, h] at *;
          split_ifs <;> norm_num)
    · have : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases this with h | h <;>
        (simp only [minCounterexampleN, σu, τu, h];
          split_ifs <;> norm_num)
  have hcapu : capacityThreshold minCounterexampleM minCounterexampleN 3 σu τu ≤ 2 := by
    have hmut := cap_eq_cost_of_mutual hk hM.1 hN.1
      ({1, 2} : Finset (Fin 3))
      (show ∀ i ∈ ({1, 2} : Finset (Fin 3)), τu (σu i) = i from fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rfl
        · rw [Finset.mem_singleton.mp hi]; rfl)
      (by
        have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
        omega)
    rw [hmut]; exact endpointCost_le_iff.mpr hcostu
  have hd3_le : intrinsicDist T S 3 ≤ 2 :=
    le_trans ((intrinsicDist_eq_min_cap (by omega) (by omega) hk hM.1 hN.1
      ).choose_spec.choose_spec.2
      σu τu) hcapu
  have hdIle3 : interleavingDist T S ≤ intrinsicDist T S 3 :=
    (normal_form_and_intrinsicDist_formula (by omega) (by omega) hk _ _ hM.1 hN.1).2.2.1
  have hdI_eq : interleavingDist T S = 2 := le_antisymm (le_trans hdIle3 hd3_le) hdI_ge
  have hd3_eq : intrinsicDist T S 3 = 2 := le_antisymm hd3_le (le_trans hdI_ge hdIle3)
  have himg_ge : 3 ≤ imageAnchoredDist minCounterexampleM minCounterexampleN 3 0 := by
    obtain ⟨σ, τ, ⟨j₀, hj₀⟩, heq, _⟩ :=
      imageAnchoredDist_attained (by omega) minCounterexampleM minCounterexampleN 3 0
    rw [heq]
    by_contra hlt
    have hLlt : capacityThreshold minCounterexampleM minCounterexampleN 3 σ τ < 3 :=
      lt_of_not_ge hlt
    let L := capacityThreshold minCounterexampleM minCounterexampleN 3 σ τ
    obtain ⟨hL, hcap⟩ := (capacityThreshold_le_iff hk hM.1 hN.1).mp (le_rfl : L ≤ L)
    have hτ0 : ∀ j : Fin 2, τ j = 0 := by
      intro j
      by_cases hje : j = j₀
      · rw [hje, hj₀]
      · by_contra hne
        have hrev := hL.2.2.1 j₀ j
        have h0j : (τ j).1 ≠ 0 := fun h => hne (Fin.ext h)
        have hne' : (0 : Fin 3) ≠ τ j := Ne.symm hne
        have hm6 : minCounterexampleM 0 (τ j) = 6 := by
          unfold minCounterexampleM; rw [if_neg hne', if_pos (by left; rfl)]
        have hn3 : minCounterexampleN j₀ j = 3 := by
          unfold minCounterexampleN; rw [if_neg (Ne.symm hje)]
        rw [hj₀, hm6, hn3] at hrev; linarith
    have ht : L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [hL.1], by linarith [hL.1]⟩
    let Q : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1}
    have hQc : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    have hanti : IsStrictAntichain
        (maxPathMat minCounterexampleM minCounterexampleN σ τ L (L / 2)) Q := by
      intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (huv rfl)
        | (left; simp only [WitnessHolds, hτ0, minCounterexampleM, minCounterexampleN,
            Fin.ext_iff]; norm_num; constructor <;> linarith)
        | (left; simp only [WitnessHolds, minCounterexampleM, Fin.ext_iff]; norm_num; linarith)
        | (right; simp only [WitnessHolds, minCounterexampleN, Fin.ext_iff]; norm_num; linarith)
    have := hcap (L / 2) ht Q hanti; omega
  have hchain := anchoredDist_le_three_halves_intrinsicDist
    (by omega) (by omega) hk minCounterexampleM minCounterexampleN 0 hM.1 hN.1 (hlowM 0)
  have hanch_le : anchoredDist minCounterexampleM minCounterexampleN 3 0 ≤ 3 := by
    have := hchain.2.2; rw [hd3_eq] at this; linarith
  have himg_eq : imageAnchoredDist minCounterexampleM minCounterexampleN 3 0 = 3 :=
    le_antisymm (le_trans hchain.2.1 hanch_le) himg_ge
  have hanch_eq : anchoredDist minCounterexampleM minCounterexampleN 3 0 = 3 :=
    le_antisymm hanch_le (le_trans himg_ge hchain.2.1)
  have hncomb0 : ¬ IsCanonicalCombAt minCounterexampleM 0 := by
    intro hc
    have h := hc.2.2 1 2 (fun e => by cases congrArg Fin.val e)
      (fun e => by cases congrArg Fin.val e) (fun e => by cases congrArg Fin.val e)
    simp only [minCounterexampleM, Fin.ext_iff] at h; norm_num at h
  have hcomb1 : IsCanonicalCombAt minCounterexampleM 1 := by
    refine ⟨hM.1, hlowM 1, fun i i' hi hi' hii' => ?_⟩
    have hi1 : i.1 = 0 ∨ i.1 = 2 := by
      have : i.1 ≠ 1 := fun h => hi (Fin.ext h); omega
    have hi'1 : i'.1 = 0 ∨ i'.1 = 2 := by
      have : i'.1 ≠ 1 := fun h => hi' (Fin.ext h); omega
    have hne1 : i.1 ≠ i'.1 := fun h => hii' (Fin.ext h)
    simp only [minCounterexampleM, if_neg hii', if_neg (Ne.symm hi), if_neg (Ne.symm hi')]
    rcases hi1 with h1 | h1 <;> rcases hi'1 with h2 | h2 <;>
      first | omega | (simp [h1, h2]; norm_num)
  have hcomb2 : IsCanonicalCombAt minCounterexampleM 2 := by
    refine ⟨hM.1, hlowM 2, fun i i' hi hi' hii' => ?_⟩
    have hi1 : i.1 = 0 ∨ i.1 = 1 := by
      have : i.1 ≠ 2 := fun h => hi (Fin.ext h); omega
    have hi'1 : i'.1 = 0 ∨ i'.1 = 1 := by
      have : i'.1 ≠ 2 := fun h => hi' (Fin.ext h); omega
    have hne1 : i.1 ≠ i'.1 := fun h => hii' (Fin.ext h)
    simp only [minCounterexampleM, if_neg hii', if_neg (Ne.symm hi), if_neg (Ne.symm hi')]
    rcases hi1 with h1 | h1 <;> rcases hi'1 with h2 | h2 <;>
      first | omega | (simp [h1, h2]; norm_num)
  have ha1 : anchoredDist minCounterexampleM minCounterexampleN 3 1 = 2 :=
    ((anchoredDist_eq_of_canonicalComb (by omega) (by omega) hk _ _ 1 hcomb1 hN.1).1).trans hd3_eq
  have ha2 : anchoredDist minCounterexampleM minCounterexampleN 3 2 = 2 :=
    ((anchoredDist_eq_of_canonicalComb (by omega) (by omega) hk _ _ 2 hcomb2 hN.1).1).trans hd3_eq
  exact ⟨hlowM 0, hlowN, hdI_eq, hd3_eq, himg_eq, hanch_eq, hncomb0, hcomb1, hcomb2, ha1, ha2⟩

/-- Strict-lowest-leaf distinct-heights `(3, 2, 3)` counterexample family `(M_q, N_q)` (`q ≥ 3`):
both trees are reduced with strictly unique globally lowest leaves `0` and pairwise distinct leaf
birth heights, exhibit the strict three-way separation
`d_I(T_q, S_q) = 2q < d_3(T_q, S_q) = 2q + 1 < d_3^img = d_3^anch = 3q - 3 / 2`, and have distortion
ratio `d_3^anch / d_3 = (6q - 3) / (4q + 2) → 3 / 2` as `q → ∞`. -/
theorem strict_lowest_leaf_family_three_two_three (q : ℕ) (hq : 3 ≤ q) :
    ∃ (hM : IsReducedCophenetic (strictFamilyM q))
      (hN : IsReducedCophenetic (strictFamilyN q)),
      let T := treeOfMatrix (Nat.le_add_left 1 2) (strictFamilyM q) hM.1
      let S := treeOfMatrix (Nat.le_add_left 1 1) (strictFamilyN q) hN.1
      IsStrictLowestLeaf (strictFamilyM q) 0 ∧
      IsStrictLowestLeaf (strictFamilyN q) 0 ∧
      Function.Injective (fun i : Fin 3 => strictFamilyM q i i) ∧
      Function.Injective (fun j : Fin 2 => strictFamilyN q j j) ∧
      interleavingDist T S = 2 * (q : ℝ) ∧
      intrinsicDist T S 3 = 2 * (q : ℝ) + 1 ∧
      imageAnchoredDist (strictFamilyM q) (strictFamilyN q) 3 0 = 3 * (q : ℝ) - 3 / 2 ∧
      anchoredDist (strictFamilyM q) (strictFamilyN q) 3 0 = 3 * (q : ℝ) - 3 / 2 := by
  have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hM : IsReducedCophenetic (strictFamilyM q) := by
    refine ⟨⟨fun i i' => ?_, fun i i' => ?_, fun i i' w => ?_⟩, fun i i' hne => ?_⟩
    · unfold strictFamilyM
      by_cases h : i = i'
      · subst h; rfl
      · simp only [if_neg h, if_neg (Ne.symm h)]
        by_cases h0 : i.1 = 0 ∨ i'.1 = 0
        · rw [if_pos h0, if_pos h0.symm]
        · rw [if_neg h0, if_neg (fun hc => h0 hc.symm)]
    · unfold strictFamilyM
      by_cases h : i = i'
      · subst h; simp
      · simp only [if_neg h, ↓reduceIte, max_le_iff]
        constructor <;> (split_ifs <;> linarith)
    · unfold strictFamilyM
      by_cases h1 : i = i'
      · subst h1; rw [if_pos rfl]; refine le_max_of_le_left ?_; split_ifs <;> linarith
      · by_cases h2 : i = w
        · subst h2; simp [if_neg h1]
        · by_cases h3 : w = i'
          · subst h3; simp [if_neg h1]
          · simp only [if_neg h1, if_neg h2, if_neg h3]
            by_cases hw0 : w.1 = 0
            · rw [if_pos (Or.inr hw0)]; exact le_max_of_le_left (by split_ifs <;> linarith)
            · by_cases hi0 : i.1 = 0
              · rw [if_pos (Or.inl hi0), if_pos (Or.inl hi0)]; exact le_max_left _ _
              · by_cases hi'0 : i'.1 = 0
                · rw [if_pos (Or.inr hi'0), if_pos (Or.inr hi'0)]; exact le_max_right _ _
                · simp [hi0, hi'0, hw0]
    · unfold strictFamilyM; simp only [if_neg hne, ↓reduceIte, max_lt_iff]
      constructor <;> (split_ifs <;> linarith)
  have hN : IsReducedCophenetic (strictFamilyN q) := by
    refine ⟨⟨fun j j' => ?_, fun j j' => ?_, fun j j' w => ?_⟩, fun j j' hne => ?_⟩
    · unfold strictFamilyN
      by_cases h : j = j'
      · subst h; rfl
      · simp [if_neg h, if_neg (Ne.symm h)]
    · unfold strictFamilyN
      by_cases h : j = j'
      · subst h; simp
      · simp only [if_neg h, ↓reduceIte, max_le_iff]
        constructor <;> (split_ifs <;> linarith)
    · unfold strictFamilyN
      by_cases h1 : j = j'
      · subst h1; rw [if_pos rfl]; refine le_max_of_le_left ?_; split_ifs <;> linarith
      · by_cases h2 : j = w
        · subst h2; simp [if_neg h1]
        · simp only [if_neg h1, if_neg h2]; exact le_max_left _ _
    · unfold strictFamilyN; simp only [if_neg hne, ↓reduceIte, max_lt_iff]
      constructor <;> (split_ifs <;> linarith)
  refine ⟨hM, hN, ?_⟩
  intro T S
  have hk : max 3 2 ≤ 3 := by omega
  have hstrM : IsStrictLowestLeaf (strictFamilyM q) 0 := by
    intro i hi
    have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h); simp only [strictFamilyM, ↓reduceIte, if_neg h0]
    change 2 * (q : ℝ) < _
    split_ifs <;> linarith
  have hstrN : IsStrictLowestLeaf (strictFamilyN q) 0 := by
    intro j hj
    have h0 : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp only [strictFamilyN, ↓reduceIte, if_neg h0]
    change (0 : ℝ) < 1
    norm_num
  have hinjM : Function.Injective (fun i : Fin 3 => strictFamilyM q i i) := by
    intro i i' he; simp only [strictFamilyM, ↓reduceIte] at he; apply Fin.ext
    split_ifs at he <;> first | omega | linarith
  have hinjN : Function.Injective (fun j : Fin 2 => strictFamilyN q j j) := by
    intro j j' he; simp only [strictFamilyN, ↓reduceIte] at he; apply Fin.ext
    split_ifs at he <;> first | omega | linarith
  let σ₀ : Fin 3 → Fin 2 := fun _ => 0
  let τ₀ : Fin 2 → Fin 3 := fun _ => 0
  have hcost0 : EndpointCostLe (strictFamilyM q) (strictFamilyN q) σ₀ τ₀ (2 * (q : ℝ)) := by
    refine ⟨by linarith, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [strictFamilyM, strictFamilyN, σ₀, ↓reduceIte]
      change 0 - _ ≤ _
      split_ifs <;> linarith
    · simp only [strictFamilyM, strictFamilyN, τ₀, ↓reduceIte]
      change 2 * (q : ℝ) - _ ≤ _
      split_ifs <;> linarith
    · simp only [strictFamilyM, σ₀, τ₀, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [strictFamilyN, σ₀, τ₀, ↓reduceIte]
      split_ifs <;> linarith
  have hdI_eq : interleavingDist T S = 2 * (q : ℝ) := by
    obtain ⟨σ, τ, heq, hmin⟩ := (interleavingDist_eq_min_endpointCost
      (by omega) (by omega) _ _ hM.1 hN.1).2.2.1
    apply le_antisymm
    · exact le_trans (hmin σ₀ τ₀) (endpointCost_le_iff.mpr hcost0)
    · rw [heq]
      have h1 := (endpointCost_self (strictFamilyM q) (strictFamilyN q) σ τ).2.2.1 0 0
      have hge : 2 * (q : ℝ) ≤ strictFamilyM q (τ 0) (τ 0) := by
        simp only [strictFamilyM, ↓reduceIte]; split_ifs <;> linarith
      have hz : strictFamilyN q 0 0 = 0 := by simp [strictFamilyN]
      linarith
  have himg_ge : 3 * (q : ℝ) - 3 / 2 ≤
      imageAnchoredDist (strictFamilyM q) (strictFamilyN q) 3 0 := by
    obtain ⟨σ, τ, ⟨j₀, hj₀⟩, heq, _⟩ :=
      imageAnchoredDist_attained (by omega) (strictFamilyM q) (strictFamilyN q) 3 0
    rw [heq]
    by_contra hlt
    let L := capacityThreshold (strictFamilyM q) (strictFamilyN q) 3 σ τ
    have hLlt : L < 3 * (q : ℝ) - 3 / 2 := lt_of_not_ge hlt
    obtain ⟨hL, hcap⟩ := (capacityThreshold_le_iff hk hM.1 hN.1).mp (le_rfl : L ≤ L)
    have hLge : 2 * (q : ℝ) ≤ L := by
      have h1 := hL.2.2.1 0 0
      have hge : 2 * (q : ℝ) ≤ strictFamilyM q (τ 0) (τ 0) := by
        simp only [strictFamilyM, ↓reduceIte]; split_ifs <;> linarith
      have hz : strictFamilyN q 0 0 = 0 := by simp [strictFamilyN]
      linarith
    have hτ0 : ∀ j : Fin 2, τ j = 0 := by
      intro j
      by_cases hje : j = j₀
      · rw [hje, hj₀]
      · by_contra hne
        have hrev := hL.2.2.1 j₀ j; rw [hj₀] at hrev
        have hm1 : strictFamilyM q 0 (τ j) = 6 * (q : ℝ) := by
          unfold strictFamilyM; rw [if_neg (Ne.symm hne), if_pos (by left; rfl)]
        have hn1 : strictFamilyN q j₀ j = 3 * (q : ℝ) := by
          unfold strictFamilyN; rw [if_neg (Ne.symm hje)]
        linarith
    let t := (L - 1 / 2) / 2
    have ht : t ∈ Set.Icc (0 : ℝ) L := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    let Q : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1}
    have hQc : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hanti : IsStrictAntichain
        (maxPathMat (strictFamilyM q) (strictFamilyN q) σ τ L t) Q := by
      intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hm12 : strictFamilyM q 1 2 = 5 * (q : ℝ) := by simp [strictFamilyM, Fin.ext_iff]
      have hm21 : strictFamilyM q 2 1 = 5 * (q : ℝ) := by simp [strictFamilyM, Fin.ext_iff]
      have hm10 : strictFamilyM q 1 0 = 6 * (q : ℝ) := by simp [strictFamilyM]
      have hm20 : strictFamilyM q 2 0 = 6 * (q : ℝ) := by simp [strictFamilyM, Fin.ext_iff]
      have hm11 : strictFamilyM q 1 1 = 2 * (q : ℝ) + 1 := by simp [strictFamilyM]
      have hm22 : strictFamilyM q 2 2 = 2 * (q : ℝ) + 2 := by simp [strictFamilyM]
      have hn00 : strictFamilyN q 0 0 = 0 := by simp [strictFamilyN]
      have hn11 : strictFamilyN q 1 1 = 1 := by simp [strictFamilyN]
      have hn01 : strictFamilyN q 0 1 = 3 * (q : ℝ) := by simp [strictFamilyN]
      have hn10 : strictFamilyN q 1 0 = 3 * (q : ℝ) := by simp [strictFamilyN]
      have hmxM : max (2 * (q : ℝ) + 1) (2 * (q : ℝ) + 2) = 2 * (q : ℝ) + 2 :=
        max_eq_right (by linarith)
      have hmxM' : max (2 * (q : ℝ) + 2) (2 * (q : ℝ) + 1) = 2 * (q : ℝ) + 2 :=
        max_eq_left (by linarith)
      have hmxN : max (0 : ℝ) 1 = 1 := by norm_num
      have hmxN' : max (1 : ℝ) 0 = 1 := by norm_num
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (huv rfl)
        | (left; simp only [WitnessHolds, hτ0, hm12, hm21, hm10, hm20, hm11, hm22, hn00, hn11,
            hmxM, hmxM']; dsimp [t]; first | linarith | (constructor <;> linarith))
        | (right; simp only [WitnessHolds, hn00, hn11, hn01, hn10, hmxN, hmxN'];
            dsimp [t]; linarith)
    have := hcap t ht Q hanti; omega
  have hanch_le : anchoredDist (strictFamilyM q) (strictFamilyN q) 3 0 ≤ 3 * (q : ℝ) - 3 / 2 := by
    let La := 3 * (q : ℝ) - 3 / 2
    obtain ⟨_, _, _, _, hamin⟩ :=
      anchoredDist_attained (by omega) (strictFamilyM q) (strictFamilyN q) 3 0
    refine le_trans (hamin σ₀ τ₀ rfl) ((capacityThreshold_le_iff hk hM.1 hN.1).mpr ?_)
    have hLa : EndpointCostLe (strictFamilyM q) (strictFamilyN q) σ₀ τ₀ La :=
      endpointCostLe_mono hcost0 (by dsimp [La]; linarith)
    refine ⟨hLa, fun t ht Q hQ => ?_⟩
    by_cases h0Q : (Sum.inl 0 : Fin 3 ⊕ Fin 2) ∈ Q
    · have hnr : ∀ j : Fin 2, (Sum.inr j : Fin 3 ⊕ Fin 2) ∉ Q := by
        intro j hjQ
        rcases (maxPathMat_incomp_iff hM.1 hN.1 hLa ht _ _).mp (hQ _ h0Q _ hjQ (by simp)) with
          ⟨ha, _⟩ | ⟨_, hb⟩
        · simp only [τ₀, strictFamilyM, ↓reduceIte] at ha; linarith [ht.1]
        · have hnle : strictFamilyN q 0 j ≤ 3 * (q : ℝ) := by
            unfold strictFamilyN; split_ifs <;> linarith
          have hm00 : strictFamilyM q 0 0 = 2 * (q : ℝ) := by simp [strictFamilyM]
          simp only [σ₀] at hb; dsimp [La] at hb; linarith
      have hsub : Q ⊆ {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
        intro u hu
        cases u with
        | inl i =>
          have : i = 0 ∨ i = 1 ∨ i = 2 := by
            have := i.2; simp only [Fin.ext_iff]; change i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2; omega
          rcases this with rfl | rfl | rfl <;> simp
        | inr j => exact False.elim (hnr j hu)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) (by simp)))
    · by_contra hgt
      have hsub : Q ⊆ {Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1} := by
        intro u hu
        cases u with
        | inl i =>
          have : i = 0 ∨ i = 1 ∨ i = 2 := by
            have := i.2; simp only [Fin.ext_iff]; change i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2; omega
          rcases this with rfl | rfl | rfl
          · exact False.elim (h0Q hu)
          · simp
          · simp
        | inr j =>
          have : j = 0 ∨ j = 1 := by
            have := j.2; simp only [Fin.ext_iff]; change j.1 = 0 ∨ j.1 = 1; omega
          rcases this with rfl | rfl <;> simp
      let U : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1}
      have hUc : U.card ≤ 4 := le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 2) (by simp)))
      have hQeq : Q = U := Finset.eq_of_subset_of_card_le hsub (by omega)
      have h12 := (maxPathMat_incomp_iff hM.1 hN.1 hLa ht _ _).mp
        (hQ (Sum.inl 1) (by simp [hQeq, U]) (Sum.inl 2) (by simp [hQeq, U])
          (by simp [Fin.ext_iff]))
      have h01 := (maxPathMat_incomp_iff hM.1 hN.1 hLa ht _ _).mp
        (hQ (Sum.inr 0) (by simp [hQeq, U]) (Sum.inr 1) (by simp [hQeq, U]) (by simp))
      have ht1 : 2 * t < 3 * (q : ℝ) - 2 := by
        rcases h12 with ha | ha
        · simp only [WitnessHolds, strictFamilyM, Fin.ext_iff] at ha; norm_num at ha
          linarith [le_max_right (2 * (q : ℝ) + 1) (2 * (q : ℝ) + 2)]
        · simp only [WitnessHolds, σ₀, strictFamilyM, strictFamilyN] at ha
          norm_num at ha; dsimp [La] at ha
          linarith [le_max_right (2 * (q : ℝ) + 1) (2 * (q : ℝ) + 2)]
      have ht2 : 2 * (La - t) < 3 * (q : ℝ) - 1 := by
        rcases h01 with hb | hb
        · simp only [WitnessHolds, τ₀, strictFamilyM, strictFamilyN] at hb
          norm_num at hb; dsimp [La] at hb; linarith
        · simp only [WitnessHolds, strictFamilyN, Fin.ext_iff] at hb; norm_num at hb; linarith
      dsimp [La] at ht2; linarith
  have hch := intr_le_img_le_anch (by omega) (by omega) hk hM.1 hN.1 0
  have himg_eq : imageAnchoredDist (strictFamilyM q) (strictFamilyN q) 3 0 =
      3 * (q : ℝ) - 3 / 2 := le_antisymm (le_trans hch.2 hanch_le) himg_ge
  have hanch_eq : anchoredDist (strictFamilyM q) (strictFamilyN q) 3 0 =
      3 * (q : ℝ) - 3 / 2 := le_antisymm hanch_le (le_trans himg_ge hch.2)
  have hd3_eq : intrinsicDist T S 3 = 2 * (q : ℝ) + 1 := by
    obtain ⟨σ, τ, heq, hmin⟩ := intrinsicDist_eq_min_cap (by omega) (by omega) hk hM.1 hN.1
    apply le_antisymm
    · let σu : Fin 3 → Fin 2 := fun i => if i.1 = 2 then 1 else 0
      let τu : Fin 2 → Fin 3 := fun j => if j.1 = 0 then 1 else 2
      have hmut := cap_eq_cost_of_mutual hk hM.1 hN.1 (σ := σu) (τ := τu)
        ({1, 2} : Finset (Fin 3))
        (fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rfl
          · rw [Finset.mem_singleton.mp hi]; rfl)
        (by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton])
      refine le_trans (hmin σu τu) (hmut.le.trans (endpointCost_le_iff.mpr
        ⟨by linarith, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩))
      · have hnle : strictFamilyN q (σu i) (σu i') ≤ 3 * (q : ℝ) := by
          unfold strictFamilyN; split_ifs <;> linarith
        by_cases h : i = i'
        · subst h
          have : strictFamilyN q (σu i) (σu i) ≤ 1 := by
            simp only [strictFamilyN, ↓reduceIte]; split_ifs <;> norm_num
          have : 2 * (q : ℝ) ≤ strictFamilyM q i i := by
            simp only [strictFamilyM, ↓reduceIte]; split_ifs <;> linarith
          linarith
        · have : 5 * (q : ℝ) ≤ strictFamilyM q i i' := by
            unfold strictFamilyM; rw [if_neg h]; split_ifs <;> linarith
          linarith
      · have hj1 : j = 0 ∨ j = 1 := by
          have := j.2; simp only [Fin.ext_iff]; change j.1 = 0 ∨ j.1 = 1; omega
        have hj2 : j' = 0 ∨ j' = 1 := by
          have := j'.2; simp only [Fin.ext_iff]; change j'.1 = 0 ∨ j'.1 = 1; omega
        have hτ0 : τu 0 = 1 := rfl
        have hτ1 : τu 1 = 2 := rfl
        rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
          simp only [hτ0, hτ1]
        · have a : strictFamilyM q 1 1 = 2 * q + 1 := by simp [strictFamilyM]
          have b : strictFamilyN q 0 0 = 0 := by simp [strictFamilyN]
          linarith
        · have a : strictFamilyM q 1 2 = 5 * q := by simp [strictFamilyM, Fin.ext_iff]
          have b : strictFamilyN q 0 1 = 3 * q := by simp [strictFamilyN]
          linarith
        · have a : strictFamilyM q 2 1 = 5 * q := by simp [strictFamilyM, Fin.ext_iff]
          have b : strictFamilyN q 1 0 = 3 * q := by simp [strictFamilyN]
          linarith
        · have a : strictFamilyM q 2 2 = 2 * q + 2 := by simp [strictFamilyM]
          have b : strictFamilyN q 1 1 = 1 := by simp [strictFamilyN]
          linarith
      · have hi1 : i = 0 ∨ i = 1 ∨ i = 2 := by
          have := i.2; simp only [Fin.ext_iff]; change i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2; omega
        rcases hi1 with rfl | rfl | rfl <;>
          (simp only [σu, τu, strictFamilyM, Fin.ext_iff]; norm_num; linarith)
      · have hj1 : j = 0 ∨ j = 1 := by
          have := j.2; simp only [Fin.ext_iff]; change j.1 = 0 ∨ j.1 = 1; omega
        rcases hj1 with rfl | rfl <;>
          (simp only [σu, τu, strictFamilyN, Fin.ext_iff]; norm_num; linarith)
    · rw [heq]
      by_cases h0 : τ 0 = 0
      · obtain ⟨_, _, _, _, himin⟩ :=
          imageAnchoredDist_attained (by omega) (strictFamilyM q) (strictFamilyN q) 3 0
        have := himin σ τ ⟨0, h0⟩; rw [himg_eq] at this; linarith
      · have hL := ((capacityThreshold_le_iff hk hM.1 hN.1).mp
          (le_rfl : capacityThreshold (strictFamilyM q) (strictFamilyN q) 3 σ τ ≤ _)).1
        have h1 := hL.2.2.1 0 0
        have h0v : (τ 0).1 ≠ 0 := fun h => h0 (Fin.ext h)
        have hge : 2 * (q : ℝ) + 1 ≤ strictFamilyM q (τ 0) (τ 0) := by
          simp only [strictFamilyM, ↓reduceIte, if_neg h0v]; split_ifs <;> linarith
        have hz : strictFamilyN q 0 0 = 0 := by simp [strictFamilyN]
        linarith
  exact ⟨hstrM, hstrN, hinjM, hinjN, hdI_eq, hd3_eq, himg_eq, hanch_eq⟩

private def regime1M (n n₀ : ℕ) (δ : ℝ) (i i' : Fin n) : ℝ :=
  if i = i' then
    if n₀ ≤ i.1 then 10 else if i.1 = 0 then 2 else 2 + δ
  else if n₀ ≤ i.1 ∨ n₀ ≤ i'.1 then 100
  else if i.1 = 0 ∨ i'.1 = 0 then 6 else 5

private def regime1N (m m₀ : ℕ) (δ : ℝ) (j j' : Fin m) : ℝ :=
  if j = j' then
    if m₀ ≤ j.1 then 10 else if j.1 = 0 then 0 else δ
  else if m₀ ≤ j.1 ∨ m₀ ≤ j'.1 then 100 else 3

private def regime2N (m m₀ : ℕ) (δ : ℝ) (j j' : Fin m) : ℝ :=
  if j = j' then
    if m₀ ≤ j.1 then 10 else if j.1 = 0 then 0 else δ
  else if m₀ ≤ j.1 ∨ m₀ ≤ j'.1 then 100
  else if m₀ - 2 ≤ j.1 ∧ m₀ - 2 ≤ j'.1 then 3 * δ else 3

private lemma regime1M_reduced {n n₀ : ℕ} {δ : ℝ} (_ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    IsReducedCophenetic (regime1M n n₀ δ) := by
  refine ⟨⟨fun i i' => ?_, fun i i' => ?_, fun i i' w => ?_⟩, fun i i' hne => ?_⟩
  · unfold regime1M
    by_cases h : i = i'
    · subst h; rfl
    · simp only [if_neg h, if_neg (Ne.symm h)]
      by_cases ht : n₀ ≤ i.1 ∨ n₀ ≤ i'.1
      · rw [if_pos ht, if_pos ht.symm]
      · have ht' : ¬ (n₀ ≤ i'.1 ∨ n₀ ≤ i.1) := fun hc => ht hc.symm; rw [if_neg ht, if_neg ht']
        by_cases h0 : i.1 = 0 ∨ i'.1 = 0
        · rw [if_pos h0, if_pos h0.symm]
        · have h0' : ¬ (i'.1 = 0 ∨ i.1 = 0) := fun hc => h0 hc.symm; rw [if_neg h0, if_neg h0']
  · unfold regime1M
    by_cases h : i = i'
    · subst h; simp
    · simp only [if_neg h, ↓reduceIte, max_le_iff]
      constructor <;> (split_ifs <;> first | omega | linarith)
  · unfold regime1M
    by_cases h1 : i = i'
    · subst h1
      refine le_max_of_le_left ?_
      by_cases h2 : i = w
      · subst h2; simp
      · simp only [if_neg h2]; split_ifs <;> first | omega | linarith
    · by_cases h2 : i = w
      · subst h2; simp [if_neg h1]
      · by_cases h3 : w = i'
        · subst h3; simp [if_neg h1]
        · simp only [if_neg h1, if_neg h2, if_neg h3]
          by_cases hwt : n₀ ≤ w.1
          · rw [if_pos (Or.inr hwt)]; exact le_max_of_le_left (by split_ifs <;> norm_num)
          · by_cases hit : n₀ ≤ i.1
            · rw [if_pos (Or.inl hit), if_pos (Or.inl hit)]; exact le_max_left _ _
            · by_cases hi't : n₀ ≤ i'.1
              · rw [if_pos (Or.inr hi't), if_pos (Or.inr hi't)]; exact le_max_right _ _
              · simp only [hit, hi't, hwt, or_self, ↓reduceIte]
                by_cases hw0 : w.1 = 0
                · rw [if_pos (Or.inr hw0)]; exact le_max_of_le_left (by split_ifs <;> norm_num)
                · by_cases hi0 : i.1 = 0
                  · rw [if_pos (Or.inl hi0), if_pos (Or.inl hi0)]; exact le_max_left _ _
                  · by_cases hi'0 : i'.1 = 0
                    · rw [if_pos (Or.inr hi'0), if_pos (Or.inr hi'0)]; exact le_max_right _ _
                    · simp [hi0, hi'0, hw0]
  · unfold regime1M; simp only [if_neg hne, ↓reduceIte, max_lt_iff]
    constructor <;> (split_ifs <;> first | omega | linarith)

private lemma regime1N_reduced {m m₀ : ℕ} {δ : ℝ} (_ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    IsReducedCophenetic (regime1N m m₀ δ) := by
  refine ⟨⟨fun j j' => ?_, fun j j' => ?_, fun j j' w => ?_⟩, fun j j' hne => ?_⟩
  · unfold regime1N
    by_cases h : j = j'
    · subst h; rfl
    · simp only [if_neg h, if_neg (Ne.symm h)]
      by_cases ht : m₀ ≤ j.1 ∨ m₀ ≤ j'.1
      · rw [if_pos ht, if_pos ht.symm]
      · rw [if_neg ht, if_neg (fun hc => ht hc.symm)]
  · unfold regime1N
    by_cases h : j = j'
    · subst h; simp
    · simp only [if_neg h, ↓reduceIte, max_le_iff]
      constructor <;> (split_ifs <;> first | omega | linarith)
  · unfold regime1N
    by_cases h1 : j = j'
    · subst h1
      refine le_max_of_le_left ?_
      by_cases h2 : j = w
      · subst h2; simp
      · simp only [if_neg h2]; split_ifs <;> first | omega | linarith
    · by_cases h2 : j = w
      · subst h2; simp [if_neg h1]
      · by_cases h3 : w = j'
        · subst h3; simp [if_neg h1]
        · simp only [if_neg h1, if_neg h2, if_neg h3]
          by_cases hwt : m₀ ≤ w.1
          · rw [if_pos (Or.inr hwt)]; exact le_max_of_le_left (by split_ifs <;> norm_num)
          · by_cases hjt : m₀ ≤ j.1
            · rw [if_pos (Or.inl hjt), if_pos (Or.inl hjt)]; exact le_max_left _ _
            · by_cases hj't : m₀ ≤ j'.1
              · rw [if_pos (Or.inr hj't), if_pos (Or.inr hj't)]; exact le_max_right _ _
              · simp [hjt, hj't, hwt]
  · unfold regime1N; simp only [if_neg hne, ↓reduceIte, max_lt_iff]
    constructor <;> (split_ifs <;> first | omega | linarith)

private lemma regime2N_reduced {m m₀ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    IsReducedCophenetic (regime2N m m₀ δ) := by
  have hle : ∀ j j' w : Fin m,
      regime2N m m₀ δ j j' ≤ max (regime2N m m₀ δ j w) (regime2N m m₀ δ w j') := by
    intro j j' w
    unfold regime2N
    by_cases h1 : j = j'
    · subst h1
      refine le_max_of_le_left ?_
      by_cases h2 : j = w
      · subst h2; simp
      · simp only [if_neg h2]; split_ifs <;> first | omega | linarith
    · by_cases h2 : j = w
      · subst h2; simp [if_neg h1]
      · by_cases h3 : w = j'
        · subst h3; simp [if_neg h1]
        · simp only [if_neg h1, if_neg h2, if_neg h3]
          by_cases hwt : m₀ ≤ w.1
          · rw [if_pos (Or.inr hwt)]; exact le_max_of_le_left (by split_ifs <;> linarith)
          · by_cases hjt : m₀ ≤ j.1
            · rw [if_pos (Or.inl hjt), if_pos (Or.inl hjt)]; exact le_max_left _ _
            · by_cases hj't : m₀ ≤ j'.1
              · rw [if_pos (Or.inr hj't), if_pos (Or.inr hj't)]; exact le_max_right _ _
              · simp only [hjt, hj't, hwt, or_self, ↓reduceIte]
                by_cases hdup : m₀ - 2 ≤ j.1 ∧ m₀ - 2 ≤ j'.1
                · rw [if_pos hdup]; exact le_max_of_le_left (by split_ifs <;> linarith)
                · rw [if_neg hdup]
                  by_cases hjd : m₀ - 2 ≤ j.1
                  · have hj'd : ¬ (m₀ - 2 ≤ j'.1) := fun h => hdup ⟨hjd, h⟩
                    rw [if_neg (fun h : m₀ - 2 ≤ w.1 ∧ m₀ - 2 ≤ j'.1 => hj'd h.2)]
                    exact le_max_right _ _
                  · rw [if_neg (fun h : m₀ - 2 ≤ j.1 ∧ m₀ - 2 ≤ w.1 => hjd h.1)]
                    exact le_max_left _ _
  have hlt : ∀ j j' : Fin m, j ≠ j' →
      max (regime2N m m₀ δ j j) (regime2N m m₀ δ j' j') < regime2N m m₀ δ j j' := by
    intro j j' hne
    unfold regime2N; simp only [if_neg hne, ↓reduceIte, max_lt_iff]
    constructor <;> (split_ifs <;> first | omega | linarith)
  refine ⟨⟨fun j j' => ?_, fun j j' => ?_, hle⟩, hlt⟩
  · unfold regime2N
    by_cases h : j = j'
    · subst h; rfl
    · simp only [if_neg h, if_neg (Ne.symm h)]
      by_cases ht : m₀ ≤ j.1 ∨ m₀ ≤ j'.1
      · rw [if_pos ht, if_pos ht.symm]
      · have ht' : ¬ (m₀ ≤ j'.1 ∨ m₀ ≤ j.1) := fun hc => ht hc.symm; rw [if_neg ht, if_neg ht']
        by_cases hd : m₀ - 2 ≤ j.1 ∧ m₀ - 2 ≤ j'.1
        · rw [if_pos hd, if_pos hd.symm]
        · have hd' : ¬ (m₀ - 2 ≤ j'.1 ∧ m₀ - 2 ≤ j.1) := fun hc => hd hc.symm
          rw [if_neg hd, if_neg hd']
  · by_cases h : j = j'
    · subst h; simp
    · exact le_of_lt (hlt j j' h)

private lemma r1M_d0 {n n₀ : ℕ} (hn₀ : 1 ≤ n₀) (δ : ℝ) {i : Fin n} (hi : i.1 = 0) :
    regime1M n n₀ δ i i = 2 := by
  unfold regime1M; rw [if_pos rfl, if_neg (by omega), if_pos hi]

private lemma r1M_dh {n n₀ : ℕ} (δ : ℝ) {i : Fin n} (hi : i.1 < n₀) (h0 : i.1 ≠ 0) :
    regime1M n n₀ δ i i = 2 + δ := by
  unfold regime1M; rw [if_pos rfl, if_neg (by omega), if_neg h0]

private lemma r1M_dt {n n₀ : ℕ} (δ : ℝ) {i : Fin n} (hi : n₀ ≤ i.1) :
    regime1M n n₀ δ i i = 10 := by
  unfold regime1M; rw [if_pos rfl, if_pos hi]

private lemma r1M_dge {n n₀ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (i : Fin n) :
    2 ≤ regime1M n n₀ δ i i := by
  unfold regime1M; rw [if_pos rfl]; split_ifs <;> linarith

private lemma r1M_dle {n n₀ : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1 / 4) (i : Fin n) :
    regime1M n n₀ δ i i ≤ 10 := by
  unfold regime1M; rw [if_pos rfl]; split_ifs <;> linarith

private lemma r1N_d0 {m m₀ : ℕ} (hm₀ : 1 ≤ m₀) (δ : ℝ) {j : Fin m} (hj : j.1 = 0) :
    regime1N m m₀ δ j j = 0 := by
  unfold regime1N; rw [if_pos rfl, if_neg (by omega), if_pos hj]

private lemma r1N_dh {m m₀ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) {j : Fin m} (hj : j.1 < m₀) :
    regime1N m m₀ δ j j ≤ δ := by
  unfold regime1N; rw [if_pos rfl, if_neg (by omega)]; split_ifs <;> linarith

private lemma r1N_dt {m m₀ : ℕ} (δ : ℝ) {j : Fin m} (hj : m₀ ≤ j.1) :
    regime1N m m₀ δ j j = 10 := by
  unfold regime1N; rw [if_pos rfl, if_pos hj]

private lemma r2N_d0 {m m₀ : ℕ} (hm₀ : 1 ≤ m₀) (δ : ℝ) {j : Fin m} (hj : j.1 = 0) :
    regime2N m m₀ δ j j = 0 := by
  unfold regime2N; rw [if_pos rfl, if_neg (by omega), if_pos hj]

private lemma r2N_dp {m m₀ : ℕ} (δ : ℝ) {j : Fin m} (hj : j.1 < m₀) (h0 : j.1 ≠ 0) :
    regime2N m m₀ δ j j = δ := by
  unfold regime2N; rw [if_pos rfl, if_neg (by omega), if_neg h0]

private lemma r2N_dh {m m₀ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) {j : Fin m} (hj : j.1 < m₀) :
    regime2N m m₀ δ j j ≤ δ := by
  unfold regime2N; rw [if_pos rfl, if_neg (by omega)]; split_ifs <;> linarith

private lemma r2N_dt {m m₀ : ℕ} (δ : ℝ) {j : Fin m} (hj : m₀ ≤ j.1) :
    regime2N m m₀ δ j j = 10 := by
  unfold regime2N; rw [if_pos rfl, if_pos hj]

private lemma r1M_hi {n n₀ : ℕ} {δ : ℝ} (h1 : δ ≤ 1 / 4) (i i' : Fin n) :
    regime1M n n₀ δ i i' ≤ 100 := by unfold regime1M; split_ifs <;> linarith

private lemma r1N_hi {m m₀ : ℕ} {δ : ℝ} (h1 : δ ≤ 1 / 4) (j j' : Fin m) :
    regime1N m m₀ δ j j' ≤ 100 := by unfold regime1N; split_ifs <;> linarith

private lemma r2N_hi {m m₀ : ℕ} {δ : ℝ} (h1 : δ ≤ 1 / 8) (j j' : Fin m) :
    regime2N m m₀ δ j j' ≤ 100 := by unfold regime2N; split_ifs <;> linarith

private lemma r1N_nn {m m₀ : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (j j' : Fin m) :
    0 ≤ regime1N m m₀ δ j j' := by unfold regime1N; split_ifs <;> linarith

private lemma r2N_nn {m m₀ : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (j j' : Fin m) :
    0 ≤ regime2N m m₀ δ j j' := by unfold regime2N; split_ifs <;> linarith

private lemma sumEraseHead_card {n m r : ℕ} (hr : r ≤ m) (i0 : Fin n) :
    ((Finset.univ.filter (fun i : Fin n => i ≠ i0)).image (Sum.inl : Fin n → Fin n ⊕ Fin m) ∪
      (Finset.univ.filter (fun j : Fin m => j.1 < r)).image Sum.inr).card = n - 1 + r := by
  have hd : Disjoint ((Finset.univ.filter (fun i : Fin n => i ≠ i0)).image
      (Sum.inl : Fin n → Fin n ⊕ Fin m))
      ((Finset.univ.filter (fun j : Fin m => j.1 < r)).image Sum.inr) :=
    Finset.disjoint_left.mpr (fun _ u v => by
      rcases Finset.mem_image.mp u with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp v with ⟨_, _, h⟩; cases h)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  have hL : Finset.univ.filter (fun i : Fin n => i ≠ i0) = Finset.univ.erase i0 := by ext; simp
  let e : Fin r → Fin m := fun x => ⟨x.1, by omega⟩
  have hR : Finset.univ.filter (fun j : Fin m => j.1 < r) = Finset.univ.image e := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  have heinj : Function.Injective e := fun a b h => Fin.ext (congrArg (fun z : Fin m => z.1) h)
  rw [hL, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin, hR,
    Finset.card_image_of_injective Finset.univ heinj, Finset.card_univ, Fintype.card_fin]

private lemma regime1_aux {n m k n₀ m₀ : ℕ} (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) (hk : max n m ≤ k)
    (hn₀3 : 3 ≤ n₀) (hm₀2 : 2 ≤ m₀) (hnn₀ : n₀ ≤ n) (hmm₀ : m₀ ≤ m)
    (htail_eq : n - n₀ = m - m₀) (hk_eq : n + m₀ = k + 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    let hM := regime1M_reduced (n := n) (n₀ := n₀) hδ0 hδ1
    let hN := regime1N_reduced (m := m) (m₀ := m₀) hδ0 hδ1
    2 ≤ interleavingDist (treeOfMatrix (by omega) (regime1M n n₀ δ) hM.1)
          (treeOfMatrix (by omega) (regime1N m m₀ δ) hN.1) ∧
      intrinsicDist (treeOfMatrix (by omega) (regime1M n n₀ δ) hM.1)
        (treeOfMatrix (by omega) (regime1N m m₀ δ) hN.1) k ≤ 2 + δ ∧
      3 - δ ≤ imageAnchoredDist (regime1M n n₀ δ) (regime1N m m₀ δ) k ⟨0, by omega⟩ := by
  intro hM hN
  have hdI_ge : 2 ≤ interleavingDist (treeOfMatrix (by omega) (regime1M n n₀ δ) hM.1)
      (treeOfMatrix (by omega) (regime1N m m₀ δ) hN.1) := by
    obtain ⟨σ, τ, heq, _⟩ := (interleavingDist_eq_min_endpointCost (by omega) (by omega)
      (regime1M n n₀ δ) (regime1N m m₀ δ) hM.1 hN.1).2.2.1
    rw [heq]
    have h1 := (endpointCost_self (regime1M n n₀ δ) (regime1N m m₀ δ) σ τ).2.2.1
      ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [r1N_d0 (by omega) δ rfl] at h1
    linarith [r1M_dge (n₀ := n₀) hδ0 (τ ⟨0, by omega⟩)]
  have hdk_le : intrinsicDist (treeOfMatrix (by omega) (regime1M n n₀ δ) hM.1)
      (treeOfMatrix (by omega) (regime1N m m₀ δ) hN.1) k ≤ 2 + δ := by
    let σu : Fin n → Fin m := fun i =>
      if h : i.1 < n₀ then (if i.1 = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      else ⟨m₀ + (i.1 - n₀), by omega⟩
    let τu : Fin m → Fin n := fun j =>
      if h : j.1 < m₀ then (if j.1 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
      else ⟨n₀ + (j.1 - m₀), by omega⟩
    let P : Finset (Fin n) := Finset.univ.filter (fun i => i.1 = 1 ∨ i.1 = 2 ∨ n₀ ≤ i.1)
    have hPmut : ∀ i ∈ P, τu (σu i) = i := by
      intro i hi; apply Fin.ext
      rcases (Finset.mem_filter.mp hi).2 with h1 | h2 | h3
      · simp [σu, τu, h1, show 1 < n₀ by omega, show 0 < m₀ by omega]
      · simp [σu, τu, h2, show 2 < n₀ by omega, show 1 < m₀ by omega]
      · dsimp only [σu, τu]; rw [dif_neg (by omega : ¬ i.1 < n₀), dif_neg (by dsimp only; omega)]
        dsimp only; omega
    have hPcard : n + m - P.card ≤ k := by
      have hcompl : Pᶜ = Finset.univ.filter
          (fun i : Fin n => i.1 = 0 ∨ (3 ≤ i.1 ∧ i.1 < n₀)) := by
        ext i; simp only [P, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hsum : P.card + Pᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hcc : Pᶜ.card ≤ n₀ - 2 := by
        let f : Fin (n₀ - 2) → Fin n := fun r =>
          if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 + 2, by omega⟩
        have hsub : Pᶜ ⊆ Finset.univ.image f := fun i hi => by
          rw [hcompl, Finset.mem_filter] at hi
          rcases hi.2 with h0 | ⟨_, _⟩
          · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              Fin.ext (by simp [f, h0])⟩
          · exact Finset.mem_image.mpr ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _,
              Fin.ext (by simp [f, show i.1 - 2 ≠ 0 by omega]; omega)⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      omega
    have hcost : EndpointCostLe (regime1M n n₀ δ) (regime1N m m₀ δ) σu τu (2 + δ) := by
      refine ⟨by linarith, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
      · by_cases hi : i.1 < n₀ <;> by_cases hi' : i'.1 < n₀
        · have hn1' : (σu i).1 < m₀ := by
            dsimp only [σu]; rw [dif_pos hi]; split_ifs <;> (dsimp only; omega)
          by_cases he : i = i'
          · subst he; linarith [r1N_dh hδ0 hn1', r1M_dge (n₀ := n₀) hδ0 i]
          · have hnle : regime1N m m₀ δ (σu i) (σu i') ≤ 3 := by
              have hn2' : (σu i').1 < m₀ := by
                dsimp only [σu]; rw [dif_pos hi']; split_ifs <;> (dsimp only; omega)
              unfold regime1N; split_ifs <;> first | omega | linarith
            have hmge : 5 ≤ regime1M n n₀ δ i i' := by
              unfold regime1M; rw [if_neg he]; split_ifs <;> linarith
            linarith
        · have hme : regime1M n n₀ δ i i' = 100 := by
            unfold regime1M; rw [if_neg (by rintro rfl; exact hi' hi), if_pos (Or.inr (by omega))]
          have hne' := r1N_hi (m₀ := m₀) hδ1 (σu i) (σu i')
          linarith
        · have hme : regime1M n n₀ δ i i' = 100 := by
            unfold regime1M; rw [if_neg (by rintro rfl; exact hi hi'), if_pos (Or.inl (by omega))]
          have hne' := r1N_hi (m₀ := m₀) hδ1 (σu i) (σu i')
          linarith
        · by_cases he : i = i'
          · subst he
            have hs : m₀ ≤ (σu i).1 := by dsimp only [σu]; rw [dif_neg hi]; dsimp only; omega
            rw [r1M_dt δ (by omega), r1N_dt δ hs]; linarith
          · have hme : regime1M n n₀ δ i i' = 100 := by
              unfold regime1M; rw [if_neg he, if_pos (Or.inl (by omega))]
            have hne' := r1N_hi (m₀ := m₀) hδ1 (σu i) (σu i')
            linarith
      · by_cases hj : j.1 < m₀ <;> by_cases hj' : j'.1 < m₀
        · have hm1 : (τu j).1 < n₀ ∧ (τu j).1 ≠ 0 := by
            dsimp only [τu]; rw [dif_pos hj]; split_ifs <;> (dsimp only; omega)
          have hm2 : (τu j').1 < n₀ ∧ (τu j').1 ≠ 0 := by
            dsimp only [τu]; rw [dif_pos hj']; split_ifs <;> (dsimp only; omega)
          by_cases he : j = j'
          · subst he; rw [r1M_dh δ hm1.1 hm1.2]
            have hnn := r1N_nn (m₀ := m₀) hδ0 j j
            linarith
          · have hmle : regime1M n n₀ δ (τu j) (τu j') ≤ 5 := by
              unfold regime1M; split_ifs <;> first | omega | linarith
            have hne1 : regime1N m m₀ δ j j' = 3 := by
              unfold regime1N; rw [if_neg he, if_neg (by omega)]
            linarith
        · have hne1 : regime1N m m₀ δ j j' = 100 := by
            unfold regime1N; rw [if_neg (by rintro rfl; exact hj' hj), if_pos (Or.inr (by omega))]
          have hmle := r1M_hi (n₀ := n₀) hδ1 (τu j) (τu j')
          linarith
        · have hne1 : regime1N m m₀ δ j j' = 100 := by
            unfold regime1N; rw [if_neg (by rintro rfl; exact hj hj'), if_pos (Or.inl (by omega))]
          have hmle := r1M_hi (n₀ := n₀) hδ1 (τu j) (τu j')
          linarith
        · by_cases he : j = j'
          · subst he
            have hs : n₀ ≤ (τu j).1 := by dsimp only [τu]; rw [dif_neg hj]; dsimp only; omega
            rw [r1M_dt δ hs, r1N_dt δ (by omega)]; linarith
          · have hne1 : regime1N m m₀ δ j j' = 100 := by
              unfold regime1N; rw [if_neg he, if_pos (Or.inl (by omega))]
            have hmle := r1M_hi (n₀ := n₀) hδ1 (τu j) (τu j')
            linarith
      · by_cases hiP : i ∈ P
        · rw [hPmut i hiP]; linarith
        · have hilt : i.1 < n₀ := by
            by_contra h
            exact hiP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (by omega))⟩)
          have hi2 : i.1 ≠ 2 := fun h =>
            hiP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩)
          have hts : (τu (σu i)).1 = 1 := by
            dsimp only [σu, τu]
            rw [dif_pos hilt, if_neg hi2, dif_pos (by dsimp only; omega), if_pos rfl]
          have hle1 : regime1M n n₀ δ i (τu (σu i)) ≤ 6 := by
            unfold regime1M; split_ifs <;> first | omega | linarith
          linarith [r1M_dge (n₀ := n₀) hδ0 i]
      · by_cases hj : j.1 < m₀
        · by_cases hj0 : j.1 = 0
          · have he : σu (τu j) = j := Fin.ext (by
              dsimp only [τu, σu]
              rw [dif_pos hj, if_pos hj0, dif_pos (by dsimp only; omega),
                if_neg (by dsimp only; omega)]
              exact hj0.symm)
            rw [he]; linarith
          · have hst : (σu (τu j)).1 = 1 := by
              simp [τu, σu, hj, hj0, show 2 < n₀ by omega]
            have hle1 : regime1N m m₀ δ j (σu (τu j)) ≤ 3 := by
              unfold regime1N; split_ifs <;> first | omega | linarith
            have hnn := r1N_nn (m₀ := m₀) hδ0 j j
            linarith
        · have he : σu (τu j) = j := Fin.ext (by
            dsimp only [τu, σu]
            rw [dif_neg hj, dif_neg (by dsimp only; omega)]; dsimp only; omega)
          rw [he]; linarith
    obtain ⟨_, _, _, hmin⟩ := intrinsicDist_eq_min_cap (by omega) (by omega) hk hM.1 hN.1
    refine le_trans (hmin σu τu) ?_
    rw [cap_eq_cost_of_mutual hk hM.1 hN.1 P hPmut hPcard]
    exact endpointCost_le_iff.mpr hcost
  have himg_ge : 3 - δ ≤
      imageAnchoredDist (regime1M n n₀ δ) (regime1N m m₀ δ) k ⟨0, by omega⟩ := by
    let i0 : Fin n := ⟨0, by omega⟩
    obtain ⟨σ, τ, ⟨j₀, hj₀⟩, heq, _⟩ :=
      imageAnchoredDist_attained (by omega) (regime1M n n₀ δ) (regime1N m m₀ δ) k i0
    rw [heq]
    by_contra hlt
    have hcap0 := (capacityThreshold_le_iff hk hM.1 hN.1).mp
      (le_rfl : capacityThreshold (regime1M n n₀ δ) (regime1N m m₀ δ) k σ τ ≤ _)
    generalize capacityThreshold (regime1M n n₀ δ) (regime1N m m₀ δ) k σ τ = L at hlt hcap0
    rcases hcap0 with ⟨hL, hcap⟩
    have hLlt : L < 3 - δ := lt_of_not_ge hlt
    have hj₀lt : j₀.1 < m₀ := by
      by_contra hge
      have hsc := hL.2.2.2.2 j₀
      have hnj₀ : regime1N m m₀ δ j₀ j₀ = 10 := r1N_dt δ (by omega)
      rw [hj₀, hnj₀] at hsc
      have hseq : σ i0 = j₀ := by
        by_contra hne
        have h100 : regime1N m m₀ δ j₀ (σ i0) = 100 := by
          unfold regime1N; rw [if_neg (Ne.symm hne), if_pos (Or.inl (by omega))]
        linarith
      have hfw := hL.2.1 i0 i0
      rw [hseq, hnj₀, r1M_d0 (by omega) δ rfl] at hfw; linarith
    have hτhead : ∀ j : Fin m, j.1 < m₀ → τ j = i0 := by
      intro j hj
      by_cases hje : j = j₀
      · rw [hje, hj₀]
      · have hτlt : (τ j).1 < n₀ := by
          by_contra hge
          have hrev := hL.2.2.1 j j
          rw [r1M_dt δ (by omega)] at hrev; linarith [r1N_dh hδ0 hj]
        by_contra hne
        have hrev := hL.2.2.1 j₀ j
        have hm6 : regime1M n n₀ δ i0 (τ j) = 6 := by
          unfold regime1M
          rw [if_neg (Ne.symm hne), if_neg (by dsimp only [i0]; omega), if_pos (Or.inl rfl)]
        have hn3' : regime1N m m₀ δ j₀ j = 3 := by
          unfold regime1N; rw [if_neg (Ne.symm hje), if_neg (by omega)]
        rw [hj₀, hm6, hn3'] at hrev; linarith
    let QL : Finset (Fin n) := Finset.univ.filter (fun i => i ≠ i0)
    let QR : Finset (Fin m) := Finset.univ.filter (fun j => j.1 < m₀)
    let Q : Finset (Fin n ⊕ Fin m) := QL.image Sum.inl ∪ QR.image Sum.inr
    have hQc : Q.card = k + 1 := (sumEraseHead_card hmm₀ i0).trans (by omega)
    have ht : L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [hL.1], by linarith [hL.1]⟩
    have hanti : IsStrictAntichain
        (maxPathMat (regime1M n n₀ δ) (regime1N m m₀ δ) σ τ L (L / 2)) Q := by
      have hll : ∀ i₁ ∈ QL, ∀ i₂ ∈ QL, i₁ ≠ i₂ →
          WitnessHolds (regime1M n n₀ δ) (regime1N m m₀ δ) σ τ false
            (Sum.inl i₁) (Sum.inl i₂) L (L / 2) := by
        intro i₁ hi₁ i₂ hi₂ hne
        have h10 : i₁.1 ≠ 0 := fun h => (Finset.mem_filter.mp hi₁).2 (Fin.ext h)
        have h20 : i₂.1 ≠ 0 := fun h => (Finset.mem_filter.mp hi₂).2 (Fin.ext h)
        dsimp only [WitnessHolds]
        by_cases htail : n₀ ≤ i₁.1 ∨ n₀ ≤ i₂.1
        · have hm : regime1M n n₀ δ i₁ i₂ = 100 := by
            unfold regime1M; rw [if_neg hne, if_pos htail]
          have hd : max (regime1M n n₀ δ i₁ i₁) (regime1M n n₀ δ i₂ i₂) ≤ 10 :=
            max_le (r1M_dle hδ1 i₁) (r1M_dle hδ1 i₂)
          linarith
        · have hm : regime1M n n₀ δ i₁ i₂ = 5 := by
            unfold regime1M; rw [if_neg hne, if_neg htail, if_neg (by omega)]
          rw [hm, r1M_dh δ (by omega) h10, r1M_dh δ (by omega) h20,
            max_self]; linarith
      have hlr : ∀ i ∈ QL, ∀ j ∈ QR,
          WitnessHolds (regime1M n n₀ δ) (regime1N m m₀ δ) σ τ false
            (Sum.inl i) (Sum.inr j) L (L / 2) := by
        intro i hi j hj
        have hi0 : i ≠ i0 := (Finset.mem_filter.mp hi).2
        have hjlt : j.1 < m₀ := (Finset.mem_filter.mp hj).2
        dsimp only [WitnessHolds]; rw [hτhead j hjlt]
        have hnj := r1N_dh hδ0 hjlt
        by_cases hit : n₀ ≤ i.1
        · have hm : regime1M n n₀ δ i i0 = 100 := by
            unfold regime1M; rw [if_neg hi0, if_pos (Or.inl hit)]
          rw [hm, r1M_dt δ hit]; constructor <;> linarith
        · have hm : regime1M n n₀ δ i i0 = 6 := by
            unfold regime1M
            rw [if_neg hi0, if_neg (by dsimp only [i0]; omega), if_pos (Or.inr rfl)]
          have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          rw [hm, r1M_dh δ (by omega) h0]; constructor <;> linarith
      have hrr : ∀ j₁ ∈ QR, ∀ j₂ ∈ QR, j₁ ≠ j₂ →
          WitnessHolds (regime1M n n₀ δ) (regime1N m m₀ δ) σ τ true
            (Sum.inr j₁) (Sum.inr j₂) L (L / 2) := by
        intro j₁ hj₁ j₂ hj₂ hne
        have h1 : j₁.1 < m₀ := (Finset.mem_filter.mp hj₁).2
        have h2 : j₂.1 < m₀ := (Finset.mem_filter.mp hj₂).2; dsimp only [WitnessHolds]
        have hn : regime1N m m₀ δ j₁ j₂ = 3 := by
          unfold regime1N; rw [if_neg hne, if_neg (by omega)]
        have hd : max (regime1N m m₀ δ j₁ j₁) (regime1N m m₀ δ j₂ j₂) ≤ δ :=
          max_le (r1N_dh hδ0 h1) (r1N_dh hδ0 h2)
        linarith
      intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_image.mp hu with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨i₂, hi₂, rfl⟩
        exact Or.inl (hll i₁ hi₁ i₂ hi₂ (fun h => huv (congrArg Sum.inl h)))
      · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact Or.inl (hlr i hi j hj)
      · rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact Or.inl (hlr i hi j hj)
      · rcases Finset.mem_image.mp hu with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j₂, hj₂, rfl⟩
        exact Or.inr (hrr j₁ hj₁ j₂ hj₂ (fun h => huv (congrArg Sum.inr h)))
    have hle := hcap (L / 2) ht Q hanti; omega
  exact ⟨hdI_ge, hdk_le, himg_ge⟩

private lemma regime1_core {n m k : ℕ} (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) (hk : max n m ≤ k)
    (hkm1 : m + 1 ≤ k) (hktop : k ≤ n + m - 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    let p := n + m - 2 - k
    let M := regime1M n (n - p) δ
    let N := regime1N m (m - p) δ
    let hM := regime1M_reduced (n := n) (n₀ := n - p) hδ0 hδ1
    let hN := regime1N_reduced (m := m) (m₀ := m - p) hδ0 hδ1
    let T := treeOfMatrix (by omega : 1 ≤ n) M hM.1
    let S := treeOfMatrix (by omega : 1 ≤ m) N hN.1
    2 ≤ interleavingDist T S ∧ intrinsicDist T S k ≤ 2 + δ ∧
      3 - δ ≤ imageAnchoredDist M N k ⟨0, by omega⟩ := by
  have hnk : n ≤ k := le_trans (le_max_left n m) hk
  exact regime1_aux hn3 hm2 hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hδ0 hδ1

private lemma regime2_lower {n m m₀ : ℕ} (hn3 : 3 ≤ n) (hnm : n ≤ m)
    (_ : 3 ≤ m₀) (_ : m₀ ≤ m) (hm_eq : n + m₀ = m + 3)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    3 - δ ≤ imageAnchoredDist (regime1M n 3 δ) (regime2N m m₀ δ) m ⟨0, by omega⟩ := by
  have hk : max n m ≤ m := max_le hnm le_rfl
  have hδnn : 0 ≤ δ := le_of_lt hδ0
  let hM := regime1M_reduced (n := n) (n₀ := 3) hδnn (by linarith)
  let hN := regime2N_reduced (m := m) (m₀ := m₀) hδ0 (by linarith)
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨σ, τ, ⟨j₀, hj₀⟩, heq, _⟩ :=
    imageAnchoredDist_attained (by omega) (regime1M n 3 δ) (regime2N m m₀ δ) m i0
  rw [heq]
  by_contra hlt
  have hcap0 := (capacityThreshold_le_iff hk hM.1 hN.1).mp
    (le_rfl : capacityThreshold (regime1M n 3 δ) (regime2N m m₀ δ) m σ τ ≤ _)
  generalize capacityThreshold (regime1M n 3 δ) (regime2N m m₀ δ) m σ τ = L at hlt hcap0
  rcases hcap0 with ⟨hL, hcap⟩
  have hLlt : L < 3 - δ := lt_of_not_ge hlt
  have hj₀lt : j₀.1 < m₀ := by
    by_contra hge
    have hsc := hL.2.2.2.2 j₀
    have hnj₀ : regime2N m m₀ δ j₀ j₀ = 10 := r2N_dt δ (by omega)
    rw [hj₀, hnj₀] at hsc
    have hseq : σ i0 = j₀ := by
      by_contra hne
      have h100 : regime2N m m₀ δ j₀ (σ i0) = 100 := by
        unfold regime2N; rw [if_neg (Ne.symm hne), if_pos (Or.inl (by omega))]
      linarith
    have hfw := hL.2.1 i0 i0
    rw [hseq, hnj₀, r1M_d0 (by omega) δ rfl] at hfw; linarith
  have hstep0 : ∀ a b : Fin m, a.1 < m₀ → b.1 < m₀ → a ≠ b →
      ¬ (m₀ - 2 ≤ a.1 ∧ m₀ - 2 ≤ b.1) → τ a = i0 → τ b = i0 := by
    intro a b ha hb hab hnd hta
    have hblt : (τ b).1 < 3 := by
      by_contra hge
      have hrev := hL.2.2.1 b b
      rw [r1M_dt δ (by omega)] at hrev; linarith [r2N_dh hδnn hb]
    by_contra hne
    have hrev := hL.2.2.1 a b
    have hm6 : regime1M n 3 δ i0 (τ b) = 6 := by
      unfold regime1M
      rw [if_neg (Ne.symm hne), if_neg (by dsimp only [i0]; omega), if_pos (Or.inl rfl)]
    have hn3' : regime2N m m₀ δ a b = 3 := by
      unfold regime2N; rw [if_neg hab, if_neg (by omega), if_neg hnd]
    rw [hta, hm6, hn3'] at hrev; linarith
  have hτ00 : τ ⟨0, by omega⟩ = i0 := by
    by_cases h0 : j₀ = ⟨0, by omega⟩
    · rwa [← h0]
    · have h0v : j₀.1 ≠ 0 := fun e => h0 (Fin.ext e)
      exact hstep0 j₀ ⟨0, by omega⟩ hj₀lt (by dsimp only; omega) h0
        (fun ⟨_, c⟩ => by dsimp only at c; omega) hj₀
  have hτhead : ∀ j : Fin m, j.1 < m₀ - 1 → τ j = i0 := by
    intro j hj
    by_cases h0 : j = ⟨0, by omega⟩
    · rwa [h0]
    · have h0v : j.1 ≠ 0 := fun e => h0 (Fin.ext e)
      exact hstep0 ⟨0, by omega⟩ j (by dsimp only; omega) (by omega) (Ne.symm h0)
        (fun ⟨c, _⟩ => by dsimp only at c; omega) hτ00
  let QL : Finset (Fin n) := Finset.univ.filter (fun i => i ≠ i0)
  let QR : Finset (Fin m) := Finset.univ.filter (fun j => j.1 < m₀ - 1)
  let Q : Finset (Fin n ⊕ Fin m) := QL.image Sum.inl ∪ QR.image Sum.inr
  have hQc : Q.card = m + 1 := (sumEraseHead_card (by omega : m₀ - 1 ≤ m) i0).trans (by omega)
  have ht : L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [hL.1], by linarith [hL.1]⟩
  have hanti : IsStrictAntichain
      (maxPathMat (regime1M n 3 δ) (regime2N m m₀ δ) σ τ L (L / 2)) Q := by
    have hll : ∀ i₁ ∈ QL, ∀ i₂ ∈ QL, i₁ ≠ i₂ →
        WitnessHolds (regime1M n 3 δ) (regime2N m m₀ δ) σ τ false
          (Sum.inl i₁) (Sum.inl i₂) L (L / 2) := by
      intro i₁ hi₁ i₂ hi₂ hne
      have h10 : i₁.1 ≠ 0 := fun h => (Finset.mem_filter.mp hi₁).2 (Fin.ext h)
      have h20 : i₂.1 ≠ 0 := fun h => (Finset.mem_filter.mp hi₂).2 (Fin.ext h)
      dsimp only [WitnessHolds]
      by_cases htail : 3 ≤ i₁.1 ∨ 3 ≤ i₂.1
      · have hm : regime1M n 3 δ i₁ i₂ = 100 := by
          unfold regime1M; rw [if_neg hne, if_pos htail]
        have hd : max (regime1M n 3 δ i₁ i₁) (regime1M n 3 δ i₂ i₂) ≤ 10 :=
          max_le (r1M_dle (by linarith) i₁) (r1M_dle (by linarith) i₂)
        linarith
      · have hm : regime1M n 3 δ i₁ i₂ = 5 := by
          unfold regime1M; rw [if_neg hne, if_neg htail, if_neg (by omega)]
        rw [hm, r1M_dh δ (by omega) h10, r1M_dh δ (by omega) h20,
          max_self]; linarith
    have hlr : ∀ i ∈ QL, ∀ j ∈ QR,
        WitnessHolds (regime1M n 3 δ) (regime2N m m₀ δ) σ τ false
          (Sum.inl i) (Sum.inr j) L (L / 2) := by
      intro i hi j hj
      have hi0 : i ≠ i0 := (Finset.mem_filter.mp hi).2
      have hjlt : j.1 < m₀ - 1 := (Finset.mem_filter.mp hj).2
      dsimp only [WitnessHolds]; rw [hτhead j hjlt]
      have hnj := r2N_dh hδnn (by omega : j.1 < m₀)
      by_cases hit : 3 ≤ i.1
      · have hm : regime1M n 3 δ i i0 = 100 := by
          unfold regime1M; rw [if_neg hi0, if_pos (Or.inl hit)]
        rw [hm, r1M_dt δ hit]; constructor <;> linarith
      · have hm : regime1M n 3 δ i i0 = 6 := by
          unfold regime1M
          rw [if_neg hi0, if_neg (by dsimp only [i0]; omega), if_pos (Or.inr rfl)]
        have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        rw [hm, r1M_dh δ (by omega) h0]; constructor <;> linarith
    have hrr : ∀ j₁ ∈ QR, ∀ j₂ ∈ QR, j₁ ≠ j₂ →
        WitnessHolds (regime1M n 3 δ) (regime2N m m₀ δ) σ τ true
          (Sum.inr j₁) (Sum.inr j₂) L (L / 2) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have h1 : j₁.1 < m₀ - 1 := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂.1 < m₀ - 1 := (Finset.mem_filter.mp hj₂).2
      have h12 : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h); dsimp only [WitnessHolds]
      have hn : regime2N m m₀ δ j₁ j₂ = 3 := by
        unfold regime2N; rw [if_neg hne, if_neg (by omega), if_neg (by omega)]
      have hd : max (regime2N m m₀ δ j₁ j₁) (regime2N m m₀ δ j₂ j₂) ≤ δ :=
        max_le (r2N_dh hδnn (by omega)) (r2N_dh hδnn (by omega))
      linarith
    intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_image.mp hu with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨i₂, hi₂, rfl⟩
      exact Or.inl (hll i₁ hi₁ i₂ hi₂ (fun h => huv (congrArg Sum.inl h)))
    · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact Or.inl (hlr i hi j hj)
    · rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact Or.inl (hlr i hi j hj)
    · rcases Finset.mem_image.mp hu with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j₂, hj₂, rfl⟩
      exact Or.inr (hrr j₁ hj₁ j₂ hj₂ (fun h => huv (congrArg Sum.inr h)))
  have hle := hcap (L / 2) ht Q hanti
  omega

private lemma regime2_aux {n m m₀ : ℕ} (hn3 : 3 ≤ n) (hnm : n ≤ m)
    (hm₀3 : 3 ≤ m₀) (hmm₀ : m₀ ≤ m) (hm_eq : n + m₀ = m + 3)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let hM := regime1M_reduced (n := n) (n₀ := 3) (le_of_lt hδ0) (by linarith)
    let hN := regime2N_reduced (m := m) (m₀ := m₀) hδ0 (by linarith)
    2 ≤ interleavingDist (treeOfMatrix (by omega) (regime1M n 3 δ) hM.1)
          (treeOfMatrix (by omega) (regime2N m m₀ δ) hN.1) ∧
      intrinsicDist (treeOfMatrix (by omega) (regime1M n 3 δ) hM.1)
        (treeOfMatrix (by omega) (regime2N m m₀ δ) hN.1) m ≤ 2 + 2 * δ ∧
      3 - δ ≤ imageAnchoredDist (regime1M n 3 δ) (regime2N m m₀ δ) m ⟨0, by omega⟩ := by
  intro hM hN
  have hk : max n m ≤ m := max_le hnm le_rfl
  have hδnn : 0 ≤ δ := le_of_lt hδ0
  have hdI_ge : 2 ≤ interleavingDist (treeOfMatrix (by omega) (regime1M n 3 δ) hM.1)
      (treeOfMatrix (by omega) (regime2N m m₀ δ) hN.1) := by
    obtain ⟨σ, τ, heq, _⟩ := (interleavingDist_eq_min_endpointCost (by omega) (by omega)
      (regime1M n 3 δ) (regime2N m m₀ δ) hM.1 hN.1).2.2.1
    rw [heq]
    have h1 := (endpointCost_self (regime1M n 3 δ) (regime2N m m₀ δ) σ τ).2.2.1
      ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [r2N_d0 (by omega) δ rfl] at h1
    linarith [r1M_dge (n₀ := 3) hδnn (τ ⟨0, by omega⟩)]
  have hdm_le : intrinsicDist (treeOfMatrix (by omega) (regime1M n 3 δ) hM.1)
      (treeOfMatrix (by omega) (regime2N m m₀ δ) hN.1) m ≤ 2 + 2 * δ := by
    let L₀ : ℝ := 2 + 2 * δ
    have hL₀ : L₀ = 2 + 2 * δ := rfl
    let σu : Fin n → Fin m := fun i =>
      if h : i.1 < 3 then (if i.1 = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      else ⟨m₀ + (i.1 - 3), by omega⟩
    let τu : Fin m → Fin n := fun j =>
      if h : j.1 < m₀ then (if j.1 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
      else ⟨3 + (j.1 - m₀), by omega⟩
    have hcost : EndpointCostLe (regime1M n 3 δ) (regime2N m m₀ δ) σu τu L₀ := by
      refine ⟨by linarith, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
      · by_cases hi : i.1 < 3 <;> by_cases hi' : i'.1 < 3
        · have hn1 : (σu i).1 < m₀ := by
            dsimp only [σu]; rw [dif_pos hi]; split_ifs <;> (dsimp only; omega)
          by_cases he : i = i'
          · subst he; linarith [r2N_dh hδnn hn1, r1M_dge (n₀ := 3) hδnn i]
          · have hn2 : (σu i').1 < m₀ := by
              dsimp only [σu]; rw [dif_pos hi']; split_ifs <;> (dsimp only; omega)
            have hnle : regime2N m m₀ δ (σu i) (σu i') ≤ 3 := by
              unfold regime2N; split_ifs <;> first | omega | linarith
            have hmge : 5 ≤ regime1M n 3 δ i i' := by
              unfold regime1M; rw [if_neg he]; split_ifs <;> linarith
            linarith
        · have hme : regime1M n 3 δ i i' = 100 := by
            unfold regime1M; rw [if_neg (by rintro rfl; exact hi' hi), if_pos (Or.inr (by omega))]
          have hnle := r2N_hi (m₀ := m₀) hδ1 (σu i) (σu i')
          linarith
        · have hme : regime1M n 3 δ i i' = 100 := by
            unfold regime1M; rw [if_neg (by rintro rfl; exact hi hi'), if_pos (Or.inl (by omega))]
          have hnle := r2N_hi (m₀ := m₀) hδ1 (σu i) (σu i')
          linarith
        · by_cases he : i = i'
          · subst he
            have hs : m₀ ≤ (σu i).1 := by dsimp only [σu]; rw [dif_neg hi]; dsimp only; omega
            rw [r1M_dt δ (by omega), r2N_dt δ hs]; linarith
          · have hme : regime1M n 3 δ i i' = 100 := by
              unfold regime1M; rw [if_neg he, if_pos (Or.inl (by omega))]
            have hnle := r2N_hi (m₀ := m₀) hδ1 (σu i) (σu i')
            linarith
      · by_cases hj : j.1 < m₀ <;> by_cases hj' : j'.1 < m₀
        · by_cases he : j = j'
          · subst he
            have hm1 : (τu j).1 < 3 ∧ (τu j).1 ≠ 0 := by
              dsimp only [τu]; rw [dif_pos hj]; split_ifs <;> (dsimp only; omega)
            rw [r1M_dh δ hm1.1 hm1.2]
            have hnn := r2N_nn (m₀ := m₀) hδ0.le j j
            linarith
          · by_cases hj0 : j.1 = 0
            · have hj'0 : j'.1 ≠ 0 := fun h => he (Fin.ext (by omega))
              have h1 : τu j = ⟨1, by omega⟩ := by dsimp only [τu]; rw [dif_pos hj, if_pos hj0]
              have h2 : τu j' = ⟨2, by omega⟩ := by dsimp only [τu]; rw [dif_pos hj', if_neg hj'0]
              have hm5 : regime1M n 3 δ (τu j) (τu j') = 5 := by
                rw [h1, h2]; unfold regime1M
                rw [if_neg (fun e => by cases congrArg Fin.val e),
                  if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
              have hn3' : regime2N m m₀ δ j j' = 3 := by
                unfold regime2N; rw [if_neg he, if_neg (by omega), if_neg (by omega)]
              linarith
            · by_cases hj'0 : j'.1 = 0
              · have h1 : τu j = ⟨2, by omega⟩ := by dsimp only [τu]; rw [dif_pos hj, if_neg hj0]
                have h2 : τu j' = ⟨1, by omega⟩ := by dsimp only [τu]; rw [dif_pos hj', if_pos hj'0]
                have hm5 : regime1M n 3 δ (τu j) (τu j') = 5 := by
                  rw [h1, h2]; unfold regime1M
                  rw [if_neg (fun e => by cases congrArg Fin.val e),
                    if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
                have hn3' : regime2N m m₀ δ j j' = 3 := by
                  unfold regime2N; rw [if_neg he, if_neg (by omega), if_neg (by omega)]
                linarith
              · have h1 : τu j = ⟨2, by omega⟩ := by dsimp only [τu]; rw [dif_pos hj, if_neg hj0]
                have h2 : τu j' = ⟨2, by omega⟩ := by dsimp only [τu]; rw [dif_pos hj', if_neg hj'0]
                rw [h1, h2, r1M_dh δ (by dsimp only; omega) (by dsimp only; omega)]
                have hnn := r2N_nn (m₀ := m₀) hδ0.le j j'
                linarith
        · have hn1 : regime2N m m₀ δ j j' = 100 := by
            unfold regime2N; rw [if_neg (by rintro rfl; exact hj' hj), if_pos (Or.inr (by omega))]
          have hm1 := r1M_hi (n₀ := 3) (le_trans hδ1 (by norm_num)) (τu j) (τu j')
          linarith
        · have hn1 : regime2N m m₀ δ j j' = 100 := by
            unfold regime2N; rw [if_neg (by rintro rfl; exact hj hj'), if_pos (Or.inl (by omega))]
          have hm1 := r1M_hi (n₀ := 3) (le_trans hδ1 (by norm_num)) (τu j) (τu j')
          linarith
        · by_cases he : j = j'
          · subst he
            have hs : 3 ≤ (τu j).1 := by dsimp only [τu]; rw [dif_neg hj]; dsimp only; omega
            rw [r1M_dt δ hs, r2N_dt δ (by omega)]; linarith
          · have hn1 : regime2N m m₀ δ j j' = 100 := by
              unfold regime2N; rw [if_neg he, if_pos (Or.inl (by omega))]
            have hm1 := r1M_hi (n₀ := 3) (le_trans hδ1 (by norm_num)) (τu j) (τu j')
            linarith
      · by_cases hi0 : i.1 = 0
        · have hts : (τu (σu i)).1 = 1 := by
            dsimp only [σu, τu]
            rw [dif_pos (by omega : i.1 < 3), if_neg (by omega : i.1 ≠ 2),
              dif_pos (by dsimp only; omega), if_pos rfl]
          have hm6 : regime1M n 3 δ i (τu (σu i)) = 6 := by
            unfold regime1M
            rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
              if_neg (by omega), if_pos (Or.inl hi0)]
          rw [hm6, r1M_d0 (by omega) δ hi0]; linarith
        · have hmut : τu (σu i) = i := by
            apply Fin.ext
            by_cases hi : i.1 < 3
            · have h12 : i.1 = 1 ∨ i.1 = 2 := by omega
              rcases h12 with h | h <;>
                simp [σu, τu, h, show 0 < m₀ by omega, show 1 < m₀ by omega]
            · dsimp only [σu, τu]
              rw [dif_neg hi, dif_neg (by dsimp only; omega)]; dsimp only; omega
          rw [hmut]; linarith
      · by_cases hj : j.1 < m₀
        · by_cases hj0 : j.1 = 0
          · have he : σu (τu j) = j := Fin.ext (by
              dsimp only [τu, σu]
              rw [dif_pos hj, if_pos hj0, dif_pos (by dsimp only; omega),
                if_neg (by dsimp only; omega)]
              exact hj0.symm)
            rw [he]; linarith
          · have hst : (σu (τu j)).1 = 1 := by simp [τu, σu, hj, hj0]
            have hle1 : regime2N m m₀ δ j (σu (τu j)) ≤ 3 := by
              unfold regime2N; split_ifs <;> first | omega | linarith
            have hnn := r2N_nn (m₀ := m₀) hδ0.le j j
            linarith
        · have he : σu (τu j) = j := Fin.ext (by
            dsimp only [τu, σu]; rw [dif_neg hj, dif_neg (by dsimp only; omega)]; dsimp only; omega)
          rw [he]; linarith
    obtain ⟨_, _, _, hmin⟩ := intrinsicDist_eq_min_cap (by omega) (by omega) hk hM.1 hN.1
    refine le_trans (hmin σu τu) ((capacityThreshold_le_iff hk hM.1 hN.1).mpr ⟨hcost, ?_⟩)
    intro t ht Q hQ
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    let ja : Fin m := ⟨m₀ - 2, by omega⟩
    let jb : Fin m := ⟨m₀ - 1, by omega⟩
    have hnot_both : ∀ u v : Fin n ⊕ Fin m, u ≠ v →
        ¬ (WitnessHolds (regime1M n 3 δ) (regime2N m m₀ δ) σu τu false u v L₀ t ∨
            WitnessHolds (regime1M n 3 δ) (regime2N m m₀ δ) σu τu true u v L₀ t) →
        ¬ (u ∈ Q ∧ v ∈ Q) := fun u v huv hnw ⟨hu, hv⟩ =>
      hnw ((maxPathMat_incomp_iff hM.1 hN.1 hcost ht u v).mp (hQ u hu v hv huv))
    have hmut1 : ¬ (Sum.inl i1 ∈ Q ∧ Sum.inr j0 ∈ Q) := fun ⟨h1, h2⟩ =>
      mutual_not_incomp hM.1 hN.1 hcost ht rfl
        (Fin.ext (by change (τu j0).1 = 1; dsimp only [τu, j0]
                     rw [dif_pos (by omega), if_pos rfl])) (hQ _ h1 _ h2 (by simp))
    have hmut2 : ¬ (Sum.inl i2 ∈ Q ∧ Sum.inr j1 ∈ Q) := fun ⟨h1, h2⟩ =>
      mutual_not_incomp hM.1 hN.1 hcost ht rfl
        (Fin.ext (by change (τu j1).1 = 2; dsimp only [τu, j1]
                     rw [dif_pos (by omega), if_neg (by omega)]))
        (hQ _ h1 _ h2 (by simp))
    have htail_mut : ∀ i : Fin n, 3 ≤ i.1 →
        ¬ (Sum.inl i ∈ Q ∧ Sum.inr (σu i) ∈ Q) := fun i hi ⟨h1, h2⟩ =>
      mutual_not_incomp hM.1 hN.1 hcost ht rfl
        (Fin.ext (by
          dsimp only [σu, τu]; rw [dif_neg (by omega : ¬ i.1 < 3), dif_neg (by dsimp only; omega)]
          dsimp only; omega))
        (hQ _ h1 _ h2 (by simp))
    let tag : Fin n ⊕ Fin m → ℕ := fun u => match u with
      | Sum.inl i => i.1
      | Sum.inr j =>
        if m₀ ≤ j.1 then 3 + (j.1 - m₀)
        else if j.1 = 0 then 1
        else if j.1 = 1 then 2
        else 0
    have htag_tail : ∀ i : Fin n, 3 ≤ i.1 → tag (Sum.inr (σu i)) = i.1 := fun i hi => by
      dsimp only [tag, σu]; rw [dif_neg (by omega : ¬ i.1 < 3), if_pos (by dsimp only; omega)]
      dsimp only; omega
    have hdrop_bound : ∀ (f : Fin n → Fin n ⊕ Fin m),
        Function.Injective f → (∀ i : Fin n, f i ∉ Q) → Q.card ≤ m := by
      intro f hinj hdisj
      let D := Finset.univ.image f
      have hDc : D.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hQD : Disjoint Q D := Finset.disjoint_right.mpr (fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hdisj i)
      have hcard : (Q ∪ D).card ≤ n + m := by
        simpa [Fintype.card_sum] using Finset.card_le_univ (Q ∪ D)
      rw [Finset.card_union_of_disjoint hQD, hDc] at hcard; omega
    have hta : τu ja = i2 := Fin.ext (by
      simp [τu, ja, i2, show m₀ - 2 < m₀ by omega, show m₀ - 2 ≠ 0 by omega])
    have htb : τu jb = i2 := Fin.ext (by
      simp [τu, jb, i2, show m₀ - 1 < m₀ by omega, show m₀ - 1 ≠ 0 by omega])
    have hna : regime2N m m₀ δ ja ja = δ :=
      r2N_dp δ (by dsimp only [ja]; omega) (by dsimp only [ja]; omega)
    have hnb : regime2N m m₀ δ jb jb = δ :=
      r2N_dp δ (by dsimp only [jb]; omega) (by dsimp only [jb]; omega)
    have hm2d : regime1M n 3 δ i2 i2 = 2 + δ :=
      r1M_dh δ (by dsimp only [i2]; omega) (by dsimp only [i2]; omega)
    have hm1d : regime1M n 3 δ i1 i1 = 2 + δ :=
      r1M_dh δ (by dsimp only [i1]; omega) (by dsimp only [i1]; omega)
    have hm0d : regime1M n 3 δ i0 i0 = 2 := r1M_d0 (by omega) δ rfl
    by_cases htle : t ≤ 2 + δ
    · have hab_not : ¬ (Sum.inr ja ∈ Q ∧ Sum.inr jb ∈ Q) := by
        refine hnot_both _ _ (fun e => by
          have := congrArg Fin.val (Sum.inr.inj e); dsimp only [ja, jb] at this; omega) ?_
        rintro (hf | htr)
        · dsimp only [WitnessHolds] at hf; rw [hta, htb, hna, hnb, max_self, hm2d] at hf; linarith
        · dsimp only [WitnessHolds] at htr
          have hnab : regime2N m m₀ δ ja jb = 3 * δ := by
            unfold regime2N
            rw [if_neg (fun e => by have := congrArg Fin.val e; dsimp only [ja, jb] at this; omega),
              if_neg (by dsimp only [ja, jb]; omega), if_pos (by dsimp only [ja, jb]; omega)]
          rw [hnab, hna, hnb, max_self] at htr; linarith
      by_cases hm3 : m₀ = 3
      · have hjb_not_of_i2 : Sum.inl i2 ∈ Q → Sum.inr jb ∉ Q := fun hi2Q hjbQ =>
          hnot_both (Sum.inl i2) (Sum.inr jb) (by simp) (by
            rintro (⟨ha, _⟩ | ⟨_, hb⟩)
            · rw [htb] at ha; linarith [ht.1]
            · have hn12 : regime2N m m₀ δ (σu i2) jb = 3 * δ := by
                change regime2N m m₀ δ j1 jb = 3 * δ
                unfold regime2N
                rw [if_neg (fun e => by
                    have := congrArg Fin.val e; dsimp only [j1, jb] at this; omega),
                  if_neg (by dsimp only [j1, jb]; omega), if_pos (by dsimp only [j1, jb]; omega)]
              rw [hn12, hm2d] at hb; linarith) ⟨hi2Q, hjbQ⟩
        let g : Fin n → Fin n ⊕ Fin m := fun i => if i.1 = 0 then
            (if Sum.inl i2 ∈ Q then Sum.inr jb
             else if Sum.inr jb ∈ Q then Sum.inr j1 else Sum.inr jb)
          else if i.1 = 1 then (if Sum.inl i1 ∈ Q then Sum.inr j0 else Sum.inl i1)
          else if i.1 = 2 then (if Sum.inl i2 ∈ Q then Sum.inr j1 else Sum.inl i2)
          else (if Sum.inl i ∈ Q then Sum.inr (σu i) else Sum.inl i)
        have htag_pos : ∀ i : Fin n, i.1 ≠ 0 → tag (g i) = i.1 := fun i hi => by
          dsimp only [g]; rw [if_neg hi]
          by_cases h1 : i.1 = 1
          · rw [if_pos h1]; split_ifs <;>
              simp [tag, i1, j0, h1, show ¬ m₀ ≤ 0 by omega]
          · rw [if_neg h1]
            by_cases h2 : i.1 = 2
            · rw [if_pos h2]; split_ifs <;>
                simp [tag, i2, j1, h2, show ¬ m₀ ≤ 1 by omega]
            · rw [if_neg h2]; split_ifs
              · exact htag_tail i (by omega)
              · rfl
        have hg0 : ∀ i : Fin n, i.1 = 0 → ∀ b : Fin n, b.1 ≠ 0 → g i ≠ g b := by
          intro i hi b hb heq
          by_cases hc : Sum.inl i2 ∈ Q
          · have hgi : tag (g i) = 0 := by
              dsimp only [g]; rw [if_pos hi, if_pos hc]; simp [tag, jb, hm3]
            have := hgi.symm.trans ((congrArg tag heq).trans (htag_pos b hb)); omega
          · by_cases hjb : Sum.inr jb ∈ Q
            · have hgi : g i = Sum.inr j1 := by
                dsimp only [g]; rw [if_pos hi, if_neg hc, if_pos hjb]
              have hb2 : b.1 = 2 := by
                have := (congrArg tag hgi).symm.trans ((congrArg tag heq).trans (htag_pos b hb))
                simp [tag, j1, hm3] at this; omega
              have hgb : g b = Sum.inl i2 := by
                dsimp only [g]; rw [if_neg hb, if_neg (by omega), if_pos hb2, if_neg hc]
              cases hgi.symm.trans (heq.trans hgb)
            · have hgi : tag (g i) = 0 := by
                dsimp only [g]; rw [if_pos hi, if_neg hc, if_neg hjb]; simp [tag, jb, hm3]
              have := hgi.symm.trans ((congrArg tag heq).trans (htag_pos b hb)); omega
        refine hdrop_bound g (fun a b hab => ?_) (fun i => ?_)
        · by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · exact False.elim (hg0 a ha b hb hab)
          · exact False.elim (hg0 b hb a ha hab.symm)
          · exact Fin.ext (by rw [← htag_pos a ha, ← htag_pos b hb, hab])
        · have hja1 : ja = j1 := Fin.ext (by dsimp only [ja, j1]; omega); dsimp only [g]
          split_ifs with c0 c1 c2 c3 c4 c5 c6 c7
          · exact hjb_not_of_i2 c1
          · exact fun h => hab_not ⟨hja1 ▸ h, c2⟩
          · exact c2
          · exact fun h => hmut1 ⟨c4, h⟩
          · exact c4
          · exact fun h => hmut2 ⟨c6, h⟩
          · exact c6
          · exact fun h => htail_mut i (by omega) ⟨c7, h⟩
          · exact c7
      · let g : Fin n → Fin n ⊕ Fin m := fun i =>
          if i.1 = 0 then (if Sum.inr jb ∈ Q then Sum.inr ja else Sum.inr jb)
          else if i.1 = 1 then (if Sum.inl i1 ∈ Q then Sum.inr j0 else Sum.inl i1)
          else if i.1 = 2 then (if Sum.inl i2 ∈ Q then Sum.inr j1 else Sum.inl i2)
          else (if Sum.inl i ∈ Q then Sum.inr (σu i) else Sum.inl i)
        have htag_g : ∀ i : Fin n, tag (g i) = i.1 := fun i => by
          dsimp only [g]
          split_ifs with c0 c1 c2 c3 c4 c5 c6
          · simp [tag, ja, c0, show ¬ m₀ ≤ m₀ - 2 by omega, show m₀ - 2 ≠ 0 by omega,
              show m₀ - 2 ≠ 1 by omega]
          · simp [tag, jb, c0, show ¬ m₀ ≤ m₀ - 1 by omega, show m₀ - 1 ≠ 0 by omega,
              show m₀ - 1 ≠ 1 by omega]
          · simp [tag, j0, c2, show ¬ m₀ ≤ 0 by omega]
          · exact c2.symm
          · simp [tag, j1, c4, show ¬ m₀ ≤ 1 by omega]
          · exact c4.symm
          · exact htag_tail i (by omega)
          · rfl
        refine hdrop_bound g (fun a b hab => Fin.ext (by rw [← htag_g a, ← htag_g b, hab]))
          (fun i => ?_)
        dsimp only [g]
        split_ifs with c0 c1 c2 c3 c4 c5 c6
        · exact fun h => hab_not ⟨h, c1⟩
        · exact c1
        · exact fun h => hmut1 ⟨c3, h⟩
        · exact c3
        · exact fun h => hmut2 ⟨c5, h⟩
        · exact c5
        · exact fun h => htail_mut i (by omega) ⟨c6, h⟩
        · exact c6
    · have htgt : 2 + δ < t := lt_of_not_ge htle
      by_cases hi0Q : Sum.inl i0 ∈ Q
      · have hm01 : regime1M n 3 δ i0 i1 = 6 := by
          unfold regime1M
          rw [if_neg (fun e => by cases congrArg Fin.val e),
            if_neg (by dsimp only [i0, i1]; omega), if_pos (Or.inl rfl)]
        have hm02 : regime1M n 3 δ i0 i2 = 6 := by
          unfold regime1M
          rw [if_neg (fun e => by cases congrArg Fin.val e),
            if_neg (by dsimp only [i0, i2]; omega), if_pos (Or.inl rfl)]
        have h01 : Sum.inl i1 ∉ Q := fun h => hnot_both (Sum.inl i0) (Sum.inl i1)
          (fun e => by cases congrArg Fin.val (Sum.inl.inj e)) (by
            rintro (hf | htr)
            · dsimp only [WitnessHolds] at hf
              rw [hm01, hm0d, hm1d, max_eq_right (by linarith)] at hf; linarith
            · dsimp only [WitnessHolds] at htr
              have hn0 : regime2N m m₀ δ (σu i0) (σu i1) = 0 :=
                r2N_d0 (by omega) δ rfl
              rw [hn0, hm0d, hm1d, max_eq_right (by linarith)] at htr; linarith) ⟨hi0Q, h⟩
        have h02 : Sum.inl i2 ∉ Q := fun h => hnot_both (Sum.inl i0) (Sum.inl i2)
          (fun e => by cases congrArg Fin.val (Sum.inl.inj e)) (by
            rintro (hf | htr)
            · dsimp only [WitnessHolds] at hf
              rw [hm02, hm0d, hm2d, max_eq_right (by linarith)] at hf; linarith
            · dsimp only [WitnessHolds] at htr
              have hn3' : regime2N m m₀ δ (σu i0) (σu i2) ≤ 3 := by
                change regime2N m m₀ δ j0 j1 ≤ 3
                unfold regime2N
                rw [if_neg (fun e => by cases congrArg Fin.val e),
                  if_neg (by dsimp only [j0, j1]; omega),
                  if_neg (by dsimp only [j0, j1]; omega)]
              rw [hm0d, hm2d, max_eq_right (by linarith)] at htr; linarith) ⟨hi0Q, h⟩
        have h0j0 : Sum.inr j0 ∉ Q := fun h => hnot_both (Sum.inl i0) (Sum.inr j0)
          (by simp) (by
            rintro (⟨ha, _⟩ | ⟨_, hb⟩)
            · have ht0 : τu j0 = i1 := Fin.ext (by simp [τu, j0, i1, show 0 < m₀ by omega])
              rw [ht0, hm01, hm0d] at ha; linarith
            · have hn0 : regime2N m m₀ δ (σu i0) j0 = 0 :=
                r2N_d0 (by omega) δ rfl
              rw [hn0, hm0d] at hb; linarith) ⟨hi0Q, h⟩
        let g : Fin n → Fin n ⊕ Fin m := fun i => if i.1 = 0 then Sum.inr j0
          else if i.1 = 1 then Sum.inl i1
          else if i.1 = 2 then Sum.inl i2
          else (if Sum.inl i ∈ Q then Sum.inr (σu i) else Sum.inl i)
        let tag2 : Fin n ⊕ Fin m → ℕ := fun u => match u with
          | Sum.inl i => i.1
          | Sum.inr j => if m₀ ≤ j.1 then 3 + (j.1 - m₀) else 0
        have htag2 : ∀ i : Fin n, tag2 (g i) = i.1 := fun i => by
          dsimp only [g]
          split_ifs with c0 c1 c2 c3
          · simp [tag2, j0, c0, show ¬ m₀ ≤ 0 by omega]
          · exact c1.symm
          · exact c2.symm
          · dsimp only [tag2, σu]
            rw [dif_neg (by omega : ¬ i.1 < 3), if_pos (by dsimp only; omega)]
            dsimp only; omega
          · rfl
        refine hdrop_bound g (fun a b hab => Fin.ext (by rw [← htag2 a, ← htag2 b, hab]))
          (fun i => ?_)
        dsimp only [g]
        split_ifs with c0 c1 c2 c3
        · exact h0j0
        · exact h01
        · exact h02
        · exact fun h => htail_mut i (by omega) ⟨c3, h⟩
        · exact c3
      · let g : Fin n → Fin n ⊕ Fin m := fun i =>
          if i.1 = 0 then Sum.inl i0
          else if i.1 = 1 then (if Sum.inl i1 ∈ Q then Sum.inr j0 else Sum.inl i1)
          else if i.1 = 2 then (if Sum.inl i2 ∈ Q then Sum.inr j1 else Sum.inl i2)
          else (if Sum.inl i ∈ Q then Sum.inr (σu i) else Sum.inl i)
        have htag_g : ∀ i : Fin n, tag (g i) = i.1 := fun i => by
          dsimp only [g]
          split_ifs with c0 c1 c2 c3 c4 c5
          · exact c0.symm
          · simp [tag, j0, c1, show ¬ m₀ ≤ 0 by omega]
          · exact c1.symm
          · simp [tag, j1, c3, show ¬ m₀ ≤ 1 by omega]
          · exact c3.symm
          · exact htag_tail i (by omega)
          · rfl
        refine hdrop_bound g (fun a b hab => Fin.ext (by rw [← htag_g a, ← htag_g b, hab]))
          (fun i => ?_)
        dsimp only [g]
        split_ifs with c0 c1 c2 c3 c4 c5
        · exact hi0Q
        · exact fun h => hmut1 ⟨c2, h⟩
        · exact c2
        · exact fun h => hmut2 ⟨c4, h⟩
        · exact c4
        · exact fun h => htail_mut i (by omega) ⟨c5, h⟩
        · exact c5
  exact ⟨hdI_ge, hdm_le, regime2_lower hn3 hnm hm₀3 hmm₀ hm_eq hδ0 hδ1⟩

private lemma regime2_core {n m : ℕ} (hn3 : 3 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let p := n - 3
    let M := regime1M n 3 δ
    let N := regime2N m (m - p) δ
    let hM := regime1M_reduced (n := n) (n₀ := 3) (le_of_lt hδ0) (by linarith)
    let hN := regime2N_reduced (m := m) (m₀ := m - p) hδ0 (by linarith)
    let T := treeOfMatrix (by omega : 1 ≤ n) M hM.1
    let S := treeOfMatrix (by omega : 1 ≤ m) N hN.1
    2 ≤ interleavingDist T S ∧ intrinsicDist T S m ≤ 2 + 2 * δ ∧
      3 - δ ≤ imageAnchoredDist M N m ⟨0, by omega⟩ :=
  regime2_aux hn3 hnm (by omega) (by omega) (by omega) hδ0 hδ1

/-- Universal counterexamples across every non-exact triple `(n, m, k)` (`n ≥ 3, m ≥ 2,
max(n, m) ≤ k ≤ n + m - 2`): for every `ε > 0` there exist reduced trees with strictly unique
globally lowest leaves achieving `(3 / 2 - ε) d_k < d_k^img ≤ d_k^anch`, and whenever `m + 1 ≤ k`
there exist reduced trees attaining the exact sharp distortion `d_I = d_k = 2 < 3 = d_k^img =
d_k^anch`. -/
theorem universal_counterexample_all_regimes {n m k : ℕ} (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (hk : max n m ≤ k) (hktop : k ≤ n + m - 2) :
    (∀ ε : ℝ, 0 < ε → ∃ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
        (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
        let T := treeOfMatrix (Nat.le_trans (Nat.le_add_left 1 2) hn3) M hM.1
        let S := treeOfMatrix (Nat.le_trans (Nat.le_add_left 1 1) hm2) N hN.1
        IsStrictLowestLeaf M i₀ ∧ IsStrictLowestLeaf N j₀ ∧
        0 < intrinsicDist T S k ∧
        (3 / 2 - ε) * intrinsicDist T S k < imageAnchoredDist M N k i₀ ∧
        imageAnchoredDist M N k i₀ ≤ anchoredDist M N k i₀) ∧
    (m + 1 ≤ k → ∃ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
        (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
        let T := treeOfMatrix (Nat.le_trans (Nat.le_add_left 1 2) hn3) M hM.1
        let S := treeOfMatrix (Nat.le_trans (Nat.le_add_left 1 1) hm2) N hN.1
        IsLowestLeaf M i₀ ∧ IsLowestLeaf N j₀ ∧
        interleavingDist T S = 2 ∧
        intrinsicDist T S k = 2 ∧
        imageAnchoredDist M N k i₀ = 3 ∧
        anchoredDist M N k i₀ = 3) := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro ε hε
    let δ := min (1 / 8 : ℝ) (ε / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
    have hδε : δ ≤ ε / 4 := min_le_right _ _
    have hratio : ∀ d a : ℝ, 0 < d → d ≤ 2 + 2 * δ → 3 - δ ≤ a → (3 / 2 - ε) * d < a := by
      intro d a hd hdu hal
      by_cases hpos : 0 ≤ 3 / 2 - ε
      · have h1 : (3 / 2 - ε) * d ≤ (3 / 2 - ε) * (2 + 2 * δ) :=
          mul_le_mul_of_nonneg_left hdu hpos
        nlinarith
      · nlinarith
    by_cases hkm1 : m + 1 ≤ k
    · let p := n + m - 2 - k
      have hcore := regime1_core hn3 hm2 hk hkm1 hktop (le_of_lt hδ0) (by linarith)
      let M := regime1M n (n - p) δ
      let N := regime1N m (m - p) δ
      let hM := regime1M_reduced (n := n) (n₀ := n - p) (le_of_lt hδ0) (by linarith)
      let hN := regime1N_reduced (m := m) (m₀ := m - p) (le_of_lt hδ0) (by linarith)
      have hstrM : IsStrictLowestLeaf M ⟨0, by omega⟩ := by
        intro i hi
        have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hm0 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := by
          simp [M, regime1M, show ¬ n - p ≤ 0 by omega]
        rw [hm0]; simp only [M, regime1M, ↓reduceIte, if_neg h0]; split_ifs <;> linarith
      have hstrN : IsStrictLowestLeaf N ⟨0, by omega⟩ := by
        intro j hj
        have h0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hn0 : N ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
          simp [N, regime1N, show ¬ m - p ≤ 0 by omega]
        rw [hn0]; simp only [N, regime1N, ↓reduceIte, if_neg h0]; split_ifs <;> linarith
      have hdIle := (normal_form_and_intrinsicDist_formula hn1 hm1 hk M N hM.1 hN.1).2.2.1
      have hdpos : 0 < intrinsicDist (treeOfMatrix hn1 M hM.1) (treeOfMatrix hm1 N hN.1) k :=
        by linarith [hcore.1]
      refine ⟨M, N, ⟨0, by omega⟩, ⟨0, by omega⟩, hM, hN, hstrM, hstrN, hdpos,
        hratio _ _ hdpos (by linarith [hcore.2.1]) hcore.2.2,
        (intr_le_img_le_anch hn1 hm1 hk hM.1 hN.1 _).2⟩
    · have hkeq : m = k := by have := le_trans (le_max_right n m) hk; omega
      subst hkeq
      have hnm : n ≤ m := le_trans (le_max_left n m) hk
      let p := n - 3
      have hcore := regime2_core hn3 hnm hδ0 hδ8
      let M := regime1M n 3 δ
      let N := regime2N m (m - p) δ
      let hM := regime1M_reduced (n := n) (n₀ := 3) (le_of_lt hδ0) (by linarith)
      let hN := regime2N_reduced (m := m) (m₀ := m - p) hδ0 (by linarith)
      have hstrM : IsStrictLowestLeaf M ⟨0, by omega⟩ := by
        intro i hi
        have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hm0 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := by simp [M, regime1M]
        rw [hm0]; simp only [M, regime1M, ↓reduceIte, if_neg h0]; split_ifs <;> linarith
      have hstrN : IsStrictLowestLeaf N ⟨0, by omega⟩ := by
        intro j hj
        have h0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hn0 : N ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := r2N_d0 (by omega) δ rfl
        rw [hn0]; simp only [N, regime2N, ↓reduceIte, if_neg h0]; split_ifs <;> linarith
      have hdIle := (normal_form_and_intrinsicDist_formula hn1 hm1 hk M N hM.1 hN.1).2.2.1
      have hdpos : 0 < intrinsicDist (treeOfMatrix hn1 M hM.1) (treeOfMatrix hm1 N hN.1) m :=
        by linarith [hcore.1]
      refine ⟨M, N, ⟨0, by omega⟩, ⟨0, by omega⟩, hM, hN, hstrM, hstrN, hdpos,
        hratio _ _ hdpos hcore.2.1 hcore.2.2,
        (intr_le_img_le_anch hn1 hm1 hk hM.1 hN.1 _).2⟩
  · intro hkm1
    let p := n + m - 2 - k
    have hcore := regime1_core hn3 hm2 hk hkm1 hktop (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
    let M := regime1M n (n - p) 0
    let N := regime1N m (m - p) 0
    let hM := regime1M_reduced (n := n) (n₀ := n - p) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
    let hN := regime1N_reduced (m := m) (m₀ := m - p) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
    have hlowM : IsLowestLeaf M ⟨0, by omega⟩ := by
      intro i
      have hm0 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := by
        simp [M, regime1M, show ¬ n - p ≤ 0 by omega]
      rw [hm0]; simp only [M, regime1M, ↓reduceIte]; split_ifs <;> norm_num
    have hlowN : IsLowestLeaf N ⟨0, by omega⟩ := by
      intro j
      have hn0 : N ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
        simp [N, regime1N, show ¬ m - p ≤ 0 by omega]
      rw [hn0]; simp only [N, regime1N, ↓reduceIte]; split_ifs <;> norm_num
    have hdIle := (normal_form_and_intrinsicDist_formula hn1 hm1 hk M N hM.1 hN.1).2.2.1
    have hdI_eq : interleavingDist (treeOfMatrix hn1 M hM.1) (treeOfMatrix hm1 N hN.1) = 2 :=
      by linarith [hcore.1, hcore.2.1]
    have hdk_eq : intrinsicDist (treeOfMatrix hn1 M hM.1) (treeOfMatrix hm1 N hN.1) k = 2 :=
      by linarith [hcore.1, hcore.2.1]
    have h32 := anchoredDist_le_three_halves_intrinsicDist hn1 hm1 hk M N ⟨0, by omega⟩
      hM.1 hN.1 hlowM
    have himg_eq : imageAnchoredDist M N k ⟨0, by omega⟩ = 3 :=
      by linarith [hcore.2.2, h32.2.1, h32.2.2, hdk_eq]
    have hanch_eq : anchoredDist M N k ⟨0, by omega⟩ = 3 :=
      by linarith [hcore.2.2, h32.2.1, h32.2.2, hdk_eq]
    exact ⟨M, N, ⟨0, by omega⟩, ⟨0, by omega⟩, hM, hN, hlowM, hlowN,
      hdI_eq, hdk_eq, himg_eq, hanch_eq⟩

private lemma anchoredDist_eq_of_large_cap {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (hklarge : n + m - 1 ≤ k)
    {M : Fin n → Fin n → ℝ} {N : Fin m → Fin m → ℝ} {i₀ : Fin n}
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀) :
    anchoredDist M N k i₀ = intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ∧
      imageAnchoredDist M N k i₀ =
        intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k := by
  have hdk := (normal_form_and_intrinsicDist_formula hn hm hk M N hM hN).2.2.2.2 hklarge
  obtain ⟨σ, τ, hfix, hdI⟩ := (interleavingDist_eq_min_endpointCost hn hm M N hM hN).2.2.2 i₀ hi₀
  have hcap := cap_eq_cost_of_mutual hk hM hN (σ := σ) (τ := τ) {i₀}
    (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hfix) (by simpa using hklarge)
  obtain ⟨_, _, _, _, hamin⟩ := anchoredDist_attained hm M N k i₀
  have hub : anchoredDist M N k i₀ ≤
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k := by
    rw [hdk, hdI, ← hcap]; exact hamin σ τ hfix
  have hch := intr_le_img_le_anch hn hm hk hM hN i₀
  exact ⟨le_antisymm hub (le_trans hch.1 hch.2),
    le_antisymm (le_trans hch.2 hub) hch.1⟩

private lemma strictLowest_isLowest {n : ℕ} {M : Fin n → Fin n → ℝ} {i₀ : Fin n}
    (h : IsStrictLowestLeaf M i₀) : IsLowestLeaf M i₀ := fun i => by
  by_cases hi : i = i₀
  · subst hi; exact le_rfl
  · exact le_of_lt (h i hi)

/-- Complete four-way equivalence classifying one-sided lowest-leaf anchoring preservation across
all leaf counts `n, m ≥ 1` and all capacities `k ≥ max(n, m)`: exact preservation for all reduced
trees, exact preservation for trees with strictly unique lowest leaves, and weak image-anchoring
preservation `d_k^img = d_k` are all equivalent to `n + m - 1 ≤ k ∨ n ≤ 2`. -/
theorem anchoring_preserves_capacity_iff {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) :
    let P1 := ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
      (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
      IsLowestLeaf M i₀ → anchoredDist M N k i₀ =
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k
    let P2 := ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
      IsStrictLowestLeaf M i₀ ∧ IsStrictLowestLeaf N j₀ → anchoredDist M N k i₀ =
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k
    let P3 := ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
      IsStrictLowestLeaf M i₀ ∧ IsStrictLowestLeaf N j₀ → imageAnchoredDist M N k i₀ =
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k
    (P1 ↔ (n + m - 1 ≤ k ∨ n ≤ 2)) ∧ (P2 ↔ (n + m - 1 ≤ k ∨ n ≤ 2)) ∧
      (P3 ↔ (n + m - 1 ≤ k ∨ n ≤ 2)) := by
  intro P1 P2 P3
  have h41 : n + m - 1 ≤ k ∨ n ≤ 2 → P1 := by
    intro h M N i₀ hM hN hi₀
    rcases h with h1 | h2
    · exact (anchoredDist_eq_of_large_cap hn hm hk h1 hM.1 hN.1 hi₀).1
    · exact (anchoredDist_eq_of_two_leaves hn h2 hm hk M N i₀ hM.1 hN.1 hi₀).1
  have h12 : P1 → P2 := fun h M N i₀ _ hM hN hstr =>
    h M N i₀ hM hN (strictLowest_isLowest hstr.1)
  have h23 : P2 → P3 := fun h M N i₀ j₀ hM hN hstr => by
    have hch := intr_le_img_le_anch hn hm hk hM.1 hN.1 i₀
    have he := h M N i₀ j₀ hM hN hstr; linarith [hch.1, hch.2]
  have h34 : P3 → n + m - 1 ≤ k ∨ n ≤ 2 := by
    intro h
    by_contra hnot
    have hn3 : 3 ≤ n := by omega
    have hktop : k ≤ n + m - 2 := by omega
    have hm2 : 2 ≤ m := by have := le_trans (le_max_left n m) hk; omega
    obtain ⟨M, N, i₀, j₀, hM, hN, hsM, hsN, hdpos, hgt, _⟩ :=
      (universal_counterexample_all_regimes hn3 hm2 hk hktop).1 (1 / 4) (by norm_num)
    have he := h M N i₀ j₀ hM hN ⟨hsM, hsN⟩; linarith
  exact ⟨⟨fun h => h34 (h23 (h12 h)), h41⟩,
    ⟨fun h => h34 (h23 h), fun h => h12 (h41 h)⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-- Negative resolution of the open problem of Pineda Montoya, Gallego González, Porras Barrera,
and Rúa Muñoz (arXiv:2612.05838, Section 8.1 and Section 16): lowest-leaf anchoring does not in
general preserve the intrinsic leaf-constrained interleaving distance `d_k(T, S)`. -/
theorem lowest_leaf_anchoring_not_preserved :
    ¬ (∀ (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m), max n m ≤ k →
      ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
        (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
        IsLowestLeaf M i₀ → anchoredDist M N k i₀ =
            intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k) := by
  intro hall
  obtain ⟨hM, hN, hlow, _, _, hd3, _, ha3, _⟩ := minimal_counterexample_three_two_three
  have he := hall 3 2 3 (by omega) (by omega) (by omega)
    minCounterexampleM minCounterexampleN 0 hM hN hlow
  linarith

private lemma strictDistSet_ne {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) : (strictAnchoringDistortionSet n m k hn hm).Nonempty := by
  let B : ℝ := (n : ℝ) + (m : ℝ) + 10
  let M : Fin n → Fin n → ℝ := fun i i' => if i = i' then (i.1 : ℝ) else B
  let N : Fin m → Fin m → ℝ := fun j j' => if j = j' then (j.1 : ℝ) + 1 else B
  have hM : IsReducedCophenetic M := by
    refine ⟨⟨fun i i' => by
        dsimp only [M]; by_cases h : i = i'
        · rw [h]
        · rw [if_neg h, if_neg (Ne.symm h)],
      fun i i' => ?_, fun i i' w => ?_⟩, fun i i' hne => ?_⟩
    · dsimp only [M]
      by_cases h : i = i'
      · rw [h, if_pos rfl, max_self]
      · rw [if_neg h, if_pos rfl, if_pos rfl]
        have h1 : (i.1 : ℝ) < B := by dsimp [B]; exact_mod_cast (show i.1 < n + m + 10 by omega)
        have h2 : (i'.1 : ℝ) < B := by dsimp [B]; exact_mod_cast (show i'.1 < n + m + 10 by omega)
        exact max_le (le_of_lt h1) (le_of_lt h2)
    · dsimp [M]
      by_cases h1 : i = i'
      · subst h1
        have : (i.1 : ℝ) < B := by dsimp [B]; exact_mod_cast (show i.1 < n + m + 10 by omega)
        rw [if_pos rfl]; refine le_max_of_le_left ?_; split_ifs <;> linarith
      · rw [if_neg h1]
        by_cases h2 : i = w
        · subst h2; rw [if_neg h1]; exact le_max_right _ _
        · rw [if_neg h2]; exact le_max_left _ _
    · dsimp [M]; rw [if_neg hne, if_pos rfl, if_pos rfl, max_lt_iff]
      exact ⟨by dsimp [B]; exact_mod_cast (show i.1 < n + m + 10 by omega),
        by dsimp [B]; exact_mod_cast (show i'.1 < n + m + 10 by omega)⟩
  have hN : IsReducedCophenetic N := by
    refine ⟨⟨fun j j' => by
        dsimp only [N]; by_cases h : j = j'
        · rw [h]
        · rw [if_neg h, if_neg (Ne.symm h)],
      fun j j' => ?_, fun j j' w => ?_⟩, fun j j' hne => ?_⟩
    · dsimp only [N]
      by_cases h : j = j'
      · rw [h, if_pos rfl, max_self]
      · rw [if_neg h, if_pos rfl, if_pos rfl]
        have h1 : (j.1 : ℝ) + 1 < B := by
          dsimp [B]; exact_mod_cast (show j.1 + 1 < n + m + 10 by omega)
        have h2 : (j'.1 : ℝ) + 1 < B := by
          dsimp [B]; exact_mod_cast (show j'.1 + 1 < n + m + 10 by omega)
        exact max_le (le_of_lt h1) (le_of_lt h2)
    · dsimp [N]
      by_cases h1 : j = j'
      · subst h1
        have : (j.1 : ℝ) + 1 < B := by
          dsimp [B]; exact_mod_cast (show j.1 + 1 < n + m + 10 by omega)
        rw [if_pos rfl]; refine le_max_of_le_left ?_; split_ifs <;> linarith
      · rw [if_neg h1]
        by_cases h2 : j = w
        · subst h2; rw [if_neg h1]; exact le_max_right _ _
        · rw [if_neg h2]; exact le_max_left _ _
    · dsimp [N]; rw [if_neg hne, if_pos rfl, if_pos rfl, max_lt_iff]
      exact ⟨by dsimp [B]; exact_mod_cast (show j.1 + 1 < n + m + 10 by omega),
        by dsimp [B]; exact_mod_cast (show j'.1 + 1 < n + m + 10 by omega)⟩
  have hsM : IsStrictLowestLeaf M ⟨0, by omega⟩ := fun i hi => by
    have : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    simp only [M, ↓reduceIte]; exact_mod_cast this
  have hsN : IsStrictLowestLeaf N ⟨0, by omega⟩ := fun j hj => by
    have hpos : (0 : ℝ) < (j.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)))
    dsimp only [N]; rw [if_pos rfl, if_pos rfl, Nat.cast_zero]; linarith
  have hdpos : 0 < intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k := by
    obtain ⟨σ, τ, heq, _⟩ := (interleavingDist_eq_min_endpointCost hn hm M N hM.1 hN.1).2.2.1
    have hdIle := (normal_form_and_intrinsicDist_formula hn hm hk M N hM.1 hN.1).2.2.1
    have h1 := (endpointCost_self M N σ τ).2.1 ⟨0, by omega⟩ ⟨0, by omega⟩
    dsimp only [M, N] at h1; rw [if_pos rfl, if_pos rfl, Nat.cast_zero] at h1
    have hnn : (0 : ℝ) ≤ ((σ ⟨0, by omega⟩).1 : ℝ) := Nat.cast_nonneg _; linarith
  exact ⟨_, M, N, ⟨0, by omega⟩, ⟨0, by omega⟩, hM, hN, hsM, hsN, hdpos, rfl⟩

/-- Exact supremum of the multiplicative lowest-leaf anchoring distortion `d_k^anch / d_k` for
every triple `(n, m, k)` (`n, m ≥ 1, k ≥ max(n, m)`): the supremum equals `1` when
`n + m - 1 ≤ k ∨ n ≤ 2` and equals `3 / 2` in every remaining triple `n ≥ 3, m ≥ 2,
max(n, m) ≤ k ≤ n + m - 2` (both over all reduced trees and over trees with strictly unique lowest
leaves), and `3 / 2` is attained whenever `m + 1 ≤ k`. -/
theorem sharp_anchoring_distortion_supremum {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) :
    let target : ℝ := if n + m - 1 ≤ k ∨ n ≤ 2 then 1 else 3 / 2
    sSup (anchoringDistortionSet n m k hn hm) = target ∧
      sSup (strictAnchoringDistortionSet n m k hn hm) = target ∧
      (3 ≤ n → 2 ≤ m → m + 1 ≤ k → k ≤ n + m - 2 →
        (3 / 2 : ℝ) ∈ anchoringDistortionSet n m k hn hm) := by
  intro target
  have hsub : strictAnchoringDistortionSet n m k hn hm ⊆ anchoringDistortionSet n m k hn hm := by
    rintro r ⟨M, N, i₀, _, hM, hN, hsM, _, hdpos, hr⟩
    exact ⟨M, N, i₀, hM, hN, strictLowest_isLowest hsM, hdpos, hr⟩
  have hsne := strictDistSet_ne hn hm hk
  have hane : (anchoringDistortionSet n m k hn hm).Nonempty := hsne.mono hsub
  have hub : ∀ r ∈ anchoringDistortionSet n m k hn hm, r ≤ target := by
    rintro r ⟨M, N, i₀, hM, hN, hi₀, hdpos, rfl⟩
    dsimp only [target]
    split_ifs with hc
    · have he := ((anchoring_preserves_capacity_iff hn hm hk).1.mpr hc) M N i₀ hM hN hi₀
      rw [he, div_self (ne_of_gt hdpos)]
    · rw [div_le_iff₀ hdpos]
      exact (anchoredDist_le_three_halves_intrinsicDist hn hm hk M N i₀ hM.1 hN.1 hi₀).2.2
  have hsup_le_a : sSup (anchoringDistortionSet n m k hn hm) ≤ target := csSup_le hane hub
  have hsup_le_s : sSup (strictAnchoringDistortionSet n m k hn hm) ≤ target :=
    csSup_le hsne (fun r hr => hub r (hsub hr))
  have hge_s : target ≤ sSup (strictAnchoringDistortionSet n m k hn hm) := by
    dsimp only [target]
    split_ifs with hc
    · rcases hsne with ⟨r, hr⟩
      have h1 : r = 1 := by
        rcases hr with ⟨M, N, i₀, _, hM, hN, hsM, _, hdpos, rfl⟩
        rw [((anchoring_preserves_capacity_iff hn hm hk).1.mpr hc) M N i₀ hM hN
          (strictLowest_isLowest hsM), div_self (ne_of_gt hdpos)]
      rw [← h1]
      exact le_csSup ⟨1, fun x hx => by simpa [target, if_pos hc] using hub x (hsub hx)⟩ hr
    · have hn3 : 3 ≤ n := by omega
      have hktop : k ≤ n + m - 2 := by omega
      have hm2 : 2 ≤ m := by have := le_trans (le_max_left n m) hk; omega
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      obtain ⟨M, N, i₀, j₀, hM, hN, hsM, hsN, hdpos, hgt, hle⟩ :=
        (universal_counterexample_all_regimes hn3 hm2 hk hktop).1 ε hε
      have hmem : anchoredDist M N k i₀ /
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k ∈
          strictAnchoringDistortionSet n m k hn hm :=
        ⟨M, N, i₀, j₀, hM, hN, hsM, hsN, hdpos, rfl⟩
      have hgt' : 3 / 2 - ε < anchoredDist M N k i₀ /
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k :=
        (lt_div_iff₀ hdpos).mpr (lt_of_lt_of_le hgt hle)
      have hcs := le_csSup ⟨3 / 2, fun x hx =>
        by simpa [target, if_neg hc] using hub x (hsub hx)⟩ hmem
      linarith
  have hs_le_a : sSup (strictAnchoringDistortionSet n m k hn hm) ≤
      sSup (anchoringDistortionSet n m k hn hm) :=
    csSup_le_csSup ⟨target, hub⟩ hsne hsub
  refine ⟨le_antisymm hsup_le_a (le_trans hge_s hs_le_a), le_antisymm hsup_le_s hge_s, ?_⟩
  intro hn3 hm2 hkm1 hktop
  obtain ⟨M, N, i₀, _, hM, hN, hlM, _, _, hdk, _, hanch⟩ :=
    (universal_counterexample_all_regimes hn3 hm2 hk hktop).2 hkm1
  exact ⟨M, N, i₀, hM, hN, hlM, by rw [hdk]; norm_num, by rw [hanch, hdk]⟩

/-- Sharp factor `2` for full-radius lowest-leaf surgery versus `3 / 2` for adaptive half-radius
surgery: for every `k ≥ max(n, m)` and every lowest leaf `i₀`, `fullRadiusSurgery` satisfies
`Λ_k(σ, τ') ≤ 2 Λ_k(σ, τ)`, and the constant `2` is attained already at `(n, m, k) = (2, 2, 2)` on
`(surgerySharpM, surgerySharpN)` where `Λ_2(σ, τ) = d_2 = d_2^anch = 2` while `Λ_2(σ, τ') = 4`. -/
theorem remark_surgery_sharp_factor_two :
    (∀ {n m k : ℕ}, 1 ≤ n → 1 ≤ m → max n m ≤ k →
      ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n),
      IsCophenetic M → IsCophenetic N → IsLowestLeaf M i₀ →
      ∀ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      let L := capacityThreshold M N k σ τ
      let τ' := fullRadiusSurgery M N σ τ L i₀
      τ' (σ i₀) = i₀ ∧ capacityThreshold M N k σ τ' ≤ 2 * L) ∧
    (∃ (hM : IsReducedCophenetic surgerySharpM) (hN : IsReducedCophenetic surgerySharpN)
      (σ : Fin 2 → Fin 2) (τ : Fin 2 → Fin 2),
      IsLowestLeaf surgerySharpM 0 ∧
      intrinsicDist (treeOfMatrix (Nat.le_add_left 1 1) surgerySharpM hM.1)
        (treeOfMatrix (Nat.le_add_left 1 1) surgerySharpN hN.1) 2 = 2 ∧
      anchoredDist surgerySharpM surgerySharpN 2 0 = 2 ∧
      capacityThreshold surgerySharpM surgerySharpN 2 σ τ = 2 ∧
      capacityThreshold surgerySharpM surgerySharpN 2 σ
        (fullRadiusSurgery surgerySharpM surgerySharpN σ τ 2 0) = 4) := by
  have hub : ∀ {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : max n m ≤ k)
      (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
      (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀)
      (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      let L := capacityThreshold M N k σ τ
      let τ' := fullRadiusSurgery M N σ τ L i₀
      τ' (σ i₀) = i₀ ∧ capacityThreshold M N k σ τ' ≤ 2 * L := by
    intro n m k hn hm hk M N i₀ hM hN hi₀ σ τ L τ'
    have hL := ((capacityThreshold_le_iff hk hM hN).mp (le_rfl : L ≤ L)).1
    refine ⟨fullRadiusSurgery_anchored hL i₀, ?_⟩
    have h1 := (capacityThreshold_le_two_mul_endpointCost hn hm hk M N hM hN).1 σ τ'
    have h2 : endpointCost M N σ τ' ≤ L :=
      endpointCost_le_iff.mpr (fullRadiusSurgery_cost hM hN hL hi₀)
    linarith
  refine ⟨hub, ?_⟩
  have hM : IsReducedCophenetic surgerySharpM := by
    refine ⟨⟨fun i i' => by
        unfold surgerySharpM
        by_cases h : i = i'
        · rw [h]
        · rw [if_neg h, if_neg (Ne.symm h)],
      fun i i' => by
        unfold surgerySharpM
        by_cases h : i = i'
        · rw [h, if_pos rfl, max_self]
        · rw [if_neg h, if_pos rfl, if_pos rfl]; norm_num,
      fun i i' w => by
        unfold surgerySharpM
        by_cases h1 : i = i'
        · simp only [if_pos h1]; split_ifs <;> norm_num
        · by_cases h2 : i = w
          · subst h2; simp [if_neg h1]
          · simp only [if_neg h1, if_neg h2]; split_ifs <;> norm_num⟩,
      fun i i' hne => by unfold surgerySharpM; simp [if_neg hne]; norm_num⟩
  have hN : IsReducedCophenetic surgerySharpN := by
    refine ⟨⟨fun j j' => by
        unfold surgerySharpN
        by_cases h : j = j'
        · rw [h]
        · rw [if_neg h, if_neg (Ne.symm h)],
      fun j j' => by
        unfold surgerySharpN
        by_cases h : j = j'
        · rw [h, if_pos rfl, max_self]
        · rw [if_neg h, if_pos rfl, if_pos rfl]; norm_num,
      fun j j' w => by
        unfold surgerySharpN
        by_cases h1 : j = j'
        · simp only [if_pos h1]; split_ifs <;> norm_num
        · by_cases h2 : j = w
          · subst h2; simp [if_neg h1]
          · simp only [if_neg h1, if_neg h2]; split_ifs <;> norm_num⟩,
      fun j j' hne => by unfold surgerySharpN; rw [if_neg hne, if_pos rfl, if_pos rfl]; norm_num⟩
  have hlow : IsLowestLeaf surgerySharpM 0 := fun i => by simp [surgerySharpM]
  have hk : max 2 2 ≤ 2 := by omega
  let σ : Fin 2 → Fin 2 := fun _ => 0
  let τ : Fin 2 → Fin 2 := fun j => if j = 0 then 1 else 0
  have hL2 : EndpointCostLe surgerySharpM surgerySharpN σ τ 2 := by
    refine ⟨by norm_num, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [σ, surgerySharpM, surgerySharpN]; split_ifs <;> norm_num
    · have h1 : j.1 = 0 ∨ j.1 = 1 := by omega
      have h2 : j'.1 = 0 ∨ j'.1 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        (simp only [τ, surgerySharpM, surgerySharpN, Fin.ext_iff, h1, h2]; norm_num)
    · simp only [σ, τ, surgerySharpM]; split_ifs <;> norm_num
    · simp only [σ, τ, surgerySharpN]; split_ifs <;> norm_num
  have hcap_le2 : capacityThreshold surgerySharpM surgerySharpN 2 σ τ ≤ 2 := by
    rw [capacityThreshold_le_iff hk hM.1 hN.1]
    refine ⟨hL2, fun t ht Q hQ => ?_⟩
    have hm1 : ¬ ((Sum.inl 1 : Fin 2 ⊕ Fin 2) ∈ Q ∧ Sum.inr 0 ∈ Q) := fun ⟨h1, h2⟩ =>
      mutual_not_incomp hM.1 hN.1 hL2 ht rfl rfl (hQ _ h1 _ h2 (by simp))
    have hm2 : ¬ ((Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ Q ∧ Sum.inr 1 ∈ Q) := by
      rintro ⟨h1, h2⟩
      rcases (maxPathMat_incomp_iff hM.1 hN.1 hL2 ht _ _).mp (hQ _ h1 _ h2 (by simp)) with
        ⟨ha, _⟩ | ⟨_, hb⟩
      · simp only [τ, surgerySharpM, Fin.ext_iff] at ha; norm_num at ha; linarith [ht.1]
      · simp only [σ, surgerySharpM, surgerySharpN, Fin.ext_iff] at hb; norm_num at hb
    let d1 : Fin 2 ⊕ Fin 2 := if Sum.inl 1 ∈ Q then Sum.inr 0 else Sum.inl 1
    let d2 : Fin 2 ⊕ Fin 2 := if Sum.inl 0 ∈ Q then Sum.inr 1 else Sum.inl 0
    have hd1 : d1 ∉ Q := by dsimp [d1]; split_ifs with c <;> [exact fun h => hm1 ⟨c, h⟩; exact c]
    have hd2 : d2 ∉ Q := by dsimp [d2]; split_ifs with c <;> [exact fun h => hm2 ⟨c, h⟩; exact c]
    have hne12 : d1 ≠ d2 := by dsimp [d1, d2]; split_ifs <;> simp
    have hdisj : Disjoint Q ({d1, d2} : Finset (Fin 2 ⊕ Fin 2)) :=
      Finset.disjoint_right.mpr (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hd1
        · rw [Finset.mem_singleton.mp hu]; exact hd2)
    have hsum : Q.card + 2 ≤ 4 := by
      have hc : ({d1, d2} : Finset (Fin 2 ⊕ Fin 2)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
      have hcu : (Q ∪ {d1, d2}).card ≤ 4 := by
        simpa [Fintype.card_sum] using Finset.card_le_univ (Q ∪ {d1, d2})
      rw [Finset.card_union_of_disjoint hdisj, hc] at hcu; exact hcu
    omega
  have hdI_ge2 : 2 ≤ interleavingDist (treeOfMatrix (by omega) surgerySharpM hM.1)
      (treeOfMatrix (by omega) surgerySharpN hN.1) := by
    obtain ⟨σ', τ', heq, _⟩ :=
      (interleavingDist_eq_min_endpointCost (by omega) (by omega) _ _ hM.1 hN.1).2.2.1
    rw [heq]
    have h := (endpointCost_self surgerySharpM surgerySharpN σ' τ').2.2.1 0 0
    simp only [surgerySharpM, surgerySharpN, ↓reduceIte] at h; linarith
  have hdIle := (normal_form_and_intrinsicDist_formula (by omega) (by omega) hk
    surgerySharpM surgerySharpN hM.1 hN.1).2.2.1
  have hd2_le_cap := (intrinsicDist_eq_min_cap (by omega) (by omega) hk
    hM.1 hN.1).choose_spec.choose_spec.2 σ τ
  have hcap_eq2 : capacityThreshold surgerySharpM surgerySharpN 2 σ τ = 2 := by linarith
  have hd2_eq2 : intrinsicDist (treeOfMatrix (by omega) surgerySharpM hM.1)
      (treeOfMatrix (by omega) surgerySharpN hN.1) 2 = 2 := by linarith
  have ha2_eq2 : anchoredDist surgerySharpM surgerySharpN 2 0 = 2 :=
    ((anchoredDist_eq_of_two_leaves (by omega) le_rfl (by omega) hk _ _ 0 hM.1 hN.1 hlow).1).trans
      hd2_eq2
  let τ' := fullRadiusSurgery surgerySharpM surgerySharpN σ τ 2 0
  have hτ'0 : ∀ j : Fin 2, τ' j = 0 := by
    intro j; dsimp [τ', fullRadiusSurgery]
    refine if_pos ?_
    simp only [σ, surgerySharpM, surgerySharpN]; split_ifs <;> norm_num
  have hcap4 : capacityThreshold surgerySharpM surgerySharpN 2 σ τ' = 4 := by
    apply le_antisymm
    · have h := (hub (by omega) (by omega) hk surgerySharpM surgerySharpN 0 hM.1 hN.1 hlow σ τ).2
      rw [hcap_eq2] at h; exact le_trans h (by norm_num)
    · by_contra hlt
      let L := capacityThreshold surgerySharpM surgerySharpN 2 σ τ'
      have hLlt : L < 4 := lt_of_not_ge hlt
      obtain ⟨hL, hcap⟩ := (capacityThreshold_le_iff hk hM.1 hN.1).mp (le_rfl : L ≤ L)
      have ht : L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [hL.1], by linarith [hL.1]⟩
      let Q : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr 0, Sum.inr 1}
      have hQc : Q.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      have hanti : IsStrictAntichain
          (maxPathMat surgerySharpM surgerySharpN σ τ' L (L / 2)) Q := by
        intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact False.elim (huv rfl)
          | (left; simp only [WitnessHolds, hτ'0, surgerySharpM, surgerySharpN, Fin.ext_iff];
              norm_num; constructor <;> linarith)
          | (right; simp only [WitnessHolds, surgerySharpN, Fin.ext_iff]; norm_num; linarith)
      have := hcap (L / 2) ht Q hanti; omega
  exact ⟨hM, hN, σ, τ, hlow, hd2_eq2, ha2_eq2, hcap_eq2, hcap4⟩

private lemma count_fix1 {k₁ k₂ : ℕ} (a : Fin k₁) (b : Fin k₂) :
    ((Finset.univ : Finset (Fin k₁ → Fin k₂)).filter (fun f => f a = b)).card = k₂ ^ (k₁ - 1) := by
  let toF : ({x : Fin k₁ // x ≠ a} → Fin k₂) → (Fin k₁ → Fin k₂) :=
    fun g x => if h : x = a then b else g ⟨x, h⟩
  have himg : (Finset.univ : Finset (Fin k₁ → Fin k₂)).filter (fun f => f a = b) =
      Finset.univ.image toF := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨fun r => f r.1, funext (fun x => by
      dsimp [toF]; split_ifs with hx <;> [rw [hx, h]; rfl])⟩,
      fun ⟨g, hg⟩ => by rw [← hg]; simp [toF]⟩
  have hinj : Function.Injective toF := fun g₁ g₂ h => funext (fun r => by
    simpa [toF, r.2] using congrFun h r.1)
  have hcR : Fintype.card {x : Fin k₁ // x ≠ a} = k₁ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]; simp [hcR]

private lemma count_one_sided_anchored {n m : ℕ} (_ : 1 ≤ m) (i₀ : Fin n) :
    ((Finset.univ : Finset ((Fin n → Fin m) × (Fin m → Fin n))).filter
      (fun p => p.2 (p.1 i₀) = i₀)).card = m ^ n * n ^ (m - 1) := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [← Finset.card_filter, fun σ : Fin n → Fin m => count_fix1 (σ i₀) i₀,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    smul_eq_mul]

private lemma count_two_sided_anchored {n m : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ m)
    (i₀ : Fin n) (j₀ : Fin m) :
    ((Finset.univ : Finset ((Fin n → Fin m) × (Fin m → Fin n))).filter
      (fun p => p.2 (p.1 i₀) = i₀ ∧ p.1 (p.2 j₀) = j₀)).card =
      m ^ (n - 1) * n ^ (m - 1) + (m - 1) * (n - 1) * m ^ (n - 2) * n ^ (m - 2) := by
  let S := (Finset.univ : Finset ((Fin n → Fin m) × (Fin m → Fin n))).filter
    (fun p => p.2 (p.1 i₀) = i₀ ∧ p.1 (p.2 j₀) = j₀)
  let S₁ := S.filter (fun p => p.1 i₀ = j₀)
  let S₂ := S.filter (fun p => p.1 i₀ ≠ j₀)
  have hsplit : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1 i₀ = j₀)).symm
  have hfix1 : ∀ {k₁ k₂ : ℕ} (a : Fin k₁) (b : Fin k₂),
      ((Finset.univ : Finset (Fin k₁ → Fin k₂)).filter (fun f => f a = b)).card =
        k₂ ^ (k₁ - 1) := fun a b => count_fix1 a b
  have hfix2 : ∀ {k₁ k₂ : ℕ} {a₁ a₂ : Fin k₁} (hne : a₁ ≠ a₂) (b₁ b₂ : Fin k₂),
      ((Finset.univ : Finset (Fin k₁ → Fin k₂)).filter
        (fun f => f a₁ = b₁ ∧ f a₂ = b₂)).card = k₂ ^ (k₁ - 2) := by
    intro k₁ k₂ a₁ a₂ hne b₁ b₂
    let Rest := {x : Fin k₁ // x ≠ a₁ ∧ x ≠ a₂}
    let toF : (Rest → Fin k₂) → (Fin k₁ → Fin k₂) :=
      fun g x => if h1 : x = a₁ then b₁ else if h2 : x = a₂ then b₂ else g ⟨x, ⟨h1, h2⟩⟩
    have himg : (Finset.univ : Finset (Fin k₁ → Fin k₂)).filter
        (fun f => f a₁ = b₁ ∧ f a₂ = b₂) = Finset.univ.image toF := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨h1, h2⟩ => ⟨fun r => f r.1, funext (fun x => by
        dsimp [toF]; split_ifs with c1 c2
        · rw [c1, h1]
        · rw [c2, h2]
        · rfl)⟩,
        fun ⟨g, hg⟩ => by rw [← hg]; simp [toF, Ne.symm hne]⟩
    have hinj : Function.Injective toF := fun g₁ g₂ h => funext (fun r => by
      simpa [toF, r.2.1, r.2.2] using congrFun h r.1)
    have hcR : Fintype.card Rest = k₁ - 2 := by
      have heq : (Finset.univ.filter (fun x : Fin k₁ => x ≠ a₁ ∧ x ≠ a₂)) =
          (Finset.univ.erase a₁).erase a₂ := by
        ext x; simp [and_comm]
      rw [Fintype.card_subtype, heq,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
    simp [hcR]
  have hc1 : S₁.card = m ^ (n - 1) * n ^ (m - 1) := by
    have heq : S₁ = ((Finset.univ.filter (fun σ : Fin n → Fin m => σ i₀ = j₀)) ×ˢ
        (Finset.univ.filter (fun τ : Fin m → Fin n => τ j₀ = i₀))) := by
      ext ⟨σ, τ⟩
      simp only [S₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h3, by rwa [← h3]⟩,
        fun ⟨h1, h2⟩ => ⟨⟨by rw [h1, h2], by rw [h2, h1]⟩, h1⟩⟩
    rw [heq, Finset.card_product, hfix1 i₀ j₀, hfix1 j₀ i₀]
  have hc2 : S₂.card = (m - 1) * (n - 1) * m ^ (n - 2) * n ^ (m - 2) := by
    let JM := Finset.univ.erase j₀
    let IN := Finset.univ.erase i₀
    have hpart : S₂ = (JM ×ˢ IN).biUnion (fun ji =>
        (Finset.univ.filter (fun σ : Fin n → Fin m => σ i₀ = ji.1 ∧ σ ji.2 = j₀)) ×ˢ
        (Finset.univ.filter (fun τ : Fin m → Fin n => τ j₀ = ji.2 ∧ τ ji.1 = i₀))) := by
      ext ⟨σ, τ⟩
      simp only [S₂, S, JM, IN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        have hne2 : τ j₀ ≠ i₀ := fun h => hne (by rwa [h] at h2)
        exact ⟨(σ i₀, τ j₀), ⟨⟨hne, trivial⟩, ⟨hne2, trivial⟩⟩, ⟨rfl, h2⟩, ⟨rfl, h1⟩⟩
      · rintro ⟨⟨j₁, i₁⟩, ⟨⟨hj₁, _⟩, ⟨_, _⟩⟩, ⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
        exact ⟨⟨by rw [hs1, ht2], by rw [ht1, hs2]⟩, by rw [hs1]; exact hj₁⟩
    rw [hpart, Finset.card_biUnion]
    · have hterm : ∀ ji ∈ JM ×ˢ IN,
          ((Finset.univ.filter (fun σ : Fin n → Fin m => σ i₀ = ji.1 ∧ σ ji.2 = j₀)) ×ˢ
           (Finset.univ.filter (fun τ : Fin m → Fin n => τ j₀ = ji.2 ∧ τ ji.1 = i₀))).card =
          m ^ (n - 2) * n ^ (m - 2) := by
        rintro ⟨j₁, i₁⟩ hji
        rcases Finset.mem_product.mp hji with ⟨hj₁, hi₁⟩
        rw [Finset.card_product,
          hfix2 (Ne.symm (Finset.mem_erase.mp hi₁).1) j₁ j₀,
          hfix2 (Ne.symm (Finset.mem_erase.mp hj₁).1) i₁ i₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
        Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Finset.card_fin,
        smul_eq_mul]
      ring
    · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ hne
      refine Finset.disjoint_left.mpr ?_
      rintro ⟨σ, τ⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Prod.ext (h1.1.1.symm.trans h2.1.1) (h1.2.1.symm.trans h2.2.1))
  rw [hsplit, hc1, hc2]

/-- Two-sided simultaneous lowest-leaf anchoring for `d_I = d_{n + m - 1}`: a three-step surgery
realizes `d_I(T, S)` by a leaf-map pair simultaneously satisfying `τ(σ(i₀)) = i₀` and
`σ(τ(j₀)) = j₀` (reducing the search space from `m^n n^m` and `m^n n^(m - 1)` to exactly
`m^(n - 1) n^(m - 1) + (m - 1)(n - 1) m^(n - 2) n^(m - 2)` pairs), whereas requiring the lowest
leaves to pair directly (`σ(i₀) = j₀ ∧ τ(j₀) = i₀`) strictly increases `d_I` already for `3`-leaf
trees with strictly unique lowest leaves (`d_I = 1 < 3 / 2 = d_I^dir`). -/
theorem twoSided_anchoring_interleavingDist :
    (∀ {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
      (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsCophenetic M) (hN : IsCophenetic N),
      IsLowestLeaf M i₀ → IsLowestLeaf N j₀ → ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
          τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧
          interleavingDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) =
            endpointCost M N σ τ) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ (i₀ : Fin n) (j₀ : Fin m),
      ((Finset.univ : Finset ((Fin n → Fin m) × (Fin m → Fin n))).filter
        (fun p => p.2 (p.1 i₀) = i₀)).card = m ^ n * n ^ (m - 1) ∧
      ((Finset.univ : Finset ((Fin n → Fin m) × (Fin m → Fin n))).filter
        (fun p => p.2 (p.1 i₀) = i₀ ∧ p.1 (p.2 j₀) = j₀)).card =
        m ^ (n - 1) * n ^ (m - 1) + (m - 1) * (n - 1) * m ^ (n - 2) * n ^ (m - 2)) ∧
    (∃ (M N : Fin 3 → Fin 3 → ℝ) (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
      IsStrictLowestLeaf M 0 ∧ IsStrictLowestLeaf N 0 ∧
      interleavingDist (treeOfMatrix (Nat.le_add_left 1 2) M hM.1)
        (treeOfMatrix (Nat.le_add_left 1 2) N hN.1) = 1 ∧
      directAnchoredInterleavingDist M N 0 0 = 3 / 2) := by
  have hthree : ∀ {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
      (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsCophenetic M) (hN : IsCophenetic N),
      IsLowestLeaf M i₀ → IsLowestLeaf N j₀ → ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
          τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧
          interleavingDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) =
            endpointCost M N σ τ := by
    intro n m hn hm M N i₀ j₀ hM hN hi₀ hj₀
    obtain ⟨σ₀, τ₀, heq, hmin⟩ := (interleavingDist_eq_min_endpointCost hn hm M N hM hN).2.2.1
    let L := interleavingDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN)
    have hL₀ : EndpointCostLe M N σ₀ τ₀ L := by
      dsimp only [L]; rw [heq]; exact endpointCost_self M N σ₀ τ₀
    let τ₁ := fullRadiusSurgery M N σ₀ τ₀ L i₀
    have hL₁ : EndpointCostLe M N σ₀ τ₁ L := fullRadiusSurgery_cost hM hN hL₀ hi₀
    have hL₁s : EndpointCostLe N M τ₁ σ₀ L :=
      ⟨hL₁.1, hL₁.2.2.1, hL₁.2.1, hL₁.2.2.2.2, hL₁.2.2.2.1⟩
    let σ₁ := fullRadiusSurgery N M τ₁ σ₀ L j₀
    have hfixS : σ₁ (τ₁ j₀) = j₀ := fullRadiusSurgery_anchored hL₁s j₀
    have hL₂s : EndpointCostLe N M τ₁ σ₁ L := fullRadiusSurgery_cost hN hM hL₁s hj₀
    have hL₂ : EndpointCostLe M N σ₁ τ₁ L :=
      ⟨hL₂s.1, hL₂s.2.2.1, hL₂s.2.1, hL₂s.2.2.2.2, hL₂s.2.2.2.1⟩
    let τ₂ := fullRadiusSurgery M N σ₁ τ₁ L i₀
    have hfixT : τ₂ (σ₁ i₀) = i₀ := fullRadiusSurgery_anchored hL₂ i₀
    have hL₃ : EndpointCostLe M N σ₁ τ₂ L := fullRadiusSurgery_cost hM hN hL₂ hi₀
    have hfixS₂ : σ₁ (τ₂ j₀) = j₀ := by
      by_cases hc : N j₀ (σ₁ i₀) ≤ M i₀ i₀ + L
      · have ht2 : τ₂ j₀ = i₀ := if_pos hc
        by_cases hs : M i₀ (τ₁ j₀) ≤ N j₀ j₀ + L
        · have hs1 : σ₁ i₀ = j₀ := if_pos hs; rw [ht2, hs1]
        · have hs1 : σ₁ i₀ = σ₀ i₀ := if_neg hs; rw [hs1] at hc
          have ht1 : τ₁ j₀ = i₀ := if_pos hc; rw [ht2, ← ht1, hfixS]
      · have ht2 : τ₂ j₀ = τ₁ j₀ := if_neg hc; rw [ht2, hfixS]
    exact ⟨σ₁, τ₂, hfixT, hfixS₂, le_antisymm (hmin σ₁ τ₂) (endpointCost_le_iff.mpr hL₃)⟩
  refine ⟨hthree,
    fun {_ _} hn hm i₀ j₀ => ⟨count_one_sided_anchored hm i₀,
      count_two_sided_anchored hn hm i₀ j₀⟩, ?_⟩
  let M : Fin 3 → Fin 3 → ℝ := fun i i' =>
    if i = i' then (if i.1 = 0 then 0 else 1)
    else if i.1 = 0 ∨ i'.1 = 0 then 10 else 4
  let N : Fin 3 → Fin 3 → ℝ := fun j j' =>
    if j = j' then (if j.1 = 0 then 0 else 1)
    else if j.1 = 1 ∨ j'.1 = 1 then 10 else 4
  have hM : IsReducedCophenetic M := by
    refine ⟨⟨fun i i' => ?_, fun i i' => ?_, fun i i' w => ?_⟩, fun i i' hne => ?_⟩
    · dsimp only [M]; by_cases h : i = i'
      · subst h; rfl
      · simp only [if_neg h, if_neg (Ne.symm h)]
        by_cases h0 : i.1 = 0 ∨ i'.1 = 0
        · rw [if_pos h0, if_pos h0.symm]
        · rw [if_neg h0, if_neg (fun hc => h0 hc.symm)]
    · dsimp only [M]
      by_cases h : i = i'
      · rw [h, if_pos rfl, max_self]
      · rw [if_neg h, if_pos rfl, if_pos rfl]; split_ifs <;> norm_num
    · dsimp only [M]
      by_cases h1 : i = i'
      · subst h1; rw [if_pos rfl]; refine le_max_of_le_left ?_; split_ifs <;> norm_num
      · by_cases h2 : i = w
        · subst h2; simp [if_neg h1]
        · by_cases h3 : w = i'
          · subst h3; simp [if_neg h1]
          · have : i.1 ≠ w.1 := fun e => h2 (Fin.ext e)
            have : w.1 ≠ i'.1 := fun e => h3 (Fin.ext e)
            have : i.1 ≠ i'.1 := fun e => h1 (Fin.ext e)
            rw [if_neg h1, if_neg h2, if_neg h3]; split_ifs <;>
              first | omega | norm_num
    · dsimp only [M]; rw [if_neg hne, if_pos rfl, if_pos rfl, max_lt_iff]
      constructor <;> (split_ifs <;> norm_num)
  have hN : IsReducedCophenetic N := by
    refine ⟨⟨fun j j' => ?_, fun j j' => ?_, fun j j' w => ?_⟩, fun j j' hne => ?_⟩
    · dsimp only [N]; by_cases h : j = j'
      · subst h; rfl
      · simp only [if_neg h, if_neg (Ne.symm h)]
        by_cases h1 : j.1 = 1 ∨ j'.1 = 1
        · rw [if_pos h1, if_pos h1.symm]
        · rw [if_neg h1, if_neg (fun hc => h1 hc.symm)]
    · dsimp only [N]
      by_cases h : j = j'
      · rw [h, if_pos rfl, max_self]
      · rw [if_neg h, if_pos rfl, if_pos rfl]; split_ifs <;> norm_num
    · dsimp only [N]
      by_cases h1 : j = j'
      · subst h1; rw [if_pos rfl]; refine le_max_of_le_left ?_; split_ifs <;> norm_num
      · by_cases h2 : j = w
        · subst h2; simp [if_neg h1]
        · by_cases h3 : w = j'
          · subst h3; simp [if_neg h1]
          · have : j.1 ≠ w.1 := fun e => h2 (Fin.ext e)
            have : w.1 ≠ j'.1 := fun e => h3 (Fin.ext e)
            have : j.1 ≠ j'.1 := fun e => h1 (Fin.ext e)
            rw [if_neg h1, if_neg h2, if_neg h3]; split_ifs <;>
              first | omega | norm_num
    · dsimp only [N]; rw [if_neg hne, if_pos rfl, if_pos rfl, max_lt_iff]
      constructor <;> (split_ifs <;> norm_num)
  have hsM : IsStrictLowestLeaf M 0 := fun i hi => by
    have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp only [M, ↓reduceIte, Fin.val_zero, if_neg h0]; norm_num
  have hsN : IsStrictLowestLeaf N 0 := fun j hj => by
    have h0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp only [N, ↓reduceIte, Fin.val_zero, if_neg h0]; norm_num
  have hdI_eq : interleavingDist (treeOfMatrix (by omega) M hM.1)
      (treeOfMatrix (by omega) N hN.1) = 1 := by
    obtain ⟨σ, τ, heq, hmin⟩ :=
      (interleavingDist_eq_min_endpointCost (by omega) (by omega) M N hM.1 hN.1).2.2.1
    apply le_antisymm
    · let sw : Fin 3 → Fin 3 := fun i => if i.1 = 0 then 1 else if i.1 = 1 then 0 else 2
      have hsw : ∀ i, sw (sw i) = i := fun i => by
        apply Fin.ext
        have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases this with h | h | h <;> (dsimp only [sw]; simp [h])
      refine le_trans (hmin sw sw) (endpointCost_le_iff.mpr
        ⟨by norm_num, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩)
      · have h1 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        have h2 : i'.1 = 0 ∨ i'.1 = 1 ∨ i'.1 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (simp only [M, N, sw, Fin.ext_iff, h1, h2]; norm_num)
      · have h1 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
        have h2 : j'.1 = 0 ∨ j'.1 = 1 ∨ j'.1 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (simp only [M, N, sw, Fin.ext_iff, h1, h2]; norm_num)
      · rw [hsw]; norm_num
      · rw [hsw]; norm_num
    · rw [heq]
      have hL := endpointCost_self M N σ τ
      by_contra hlt
      have h1 : N (σ 0) (σ 0) ≤ M 0 0 + endpointCost M N σ τ := by linarith [hL.2.1 0 0]
      have hm0 : M 0 0 = 0 := by simp [M]
      have hs0 : σ 0 = 0 := by
        by_contra hne
        have h0 : (σ 0).1 ≠ 0 := fun h => hne (Fin.ext h)
        have hn1 : N (σ 0) (σ 0) = 1 := by dsimp only [N]; rw [if_pos rfl, if_neg h0]
        linarith
      have hrev := hL.2.2.1 0 2
      have hn02 : N 0 2 = 4 := by simp [N]
      have ht0 : τ 0 = 0 := by
        by_contra hne
        have hc := hL.2.2.2.1 0; rw [hs0] at hc
        have hm10 : M 0 (τ 0) = 10 := by
          dsimp only [M]; rw [if_neg (Ne.symm hne), if_pos (by left; rfl)]
        linarith
      have ht2 : τ 2 = 0 := by
        by_contra hne; rw [ht0] at hrev
        have hm10 : M 0 (τ 2) = 10 := by
          dsimp only [M]; rw [if_neg (Ne.symm hne), if_pos (by left; rfl)]
        linarith
      have hsc := hL.2.2.2.2 2; rw [ht2, hs0] at hsc
      have hn20 : N 2 0 = 4 := by simp [N]
      have hn22 : N 2 2 = 1 := by simp [N]
      linarith
  have hdir_eq : directAnchoredInterleavingDist M N 0 0 = 3 / 2 := by
    unfold directAnchoredInterleavingDist
    let σd : Fin 3 → Fin 3 := fun i => if i.1 = 0 then 0 else 1
    let τd : Fin 3 → Fin 3 := fun j => if j.1 = 1 then 1 else 0
    have hcostd : endpointCost M N σd τd ≤ 3 / 2 := by
      refine endpointCost_le_iff.mpr
        ⟨by norm_num, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
      · have h1 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        have h2 : i'.1 = 0 ∨ i'.1 = 1 ∨ i'.1 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (simp only [M, N, σd, Fin.ext_iff, h1, h2]; norm_num)
      · have h1 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
        have h2 : j'.1 = 0 ∨ j'.1 = 1 ∨ j'.1 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (simp only [M, N, τd, Fin.ext_iff, h1, h2]; norm_num)
      · have h1 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> (simp only [M, σd, τd, Fin.ext_iff, h1]; norm_num)
      · have h1 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> (simp only [N, σd, τd, Fin.ext_iff, h1]; norm_num)
    have hlb : ∀ L ∈ {v : ℝ | ∃ σ τ, σ 0 = 0 ∧ τ 0 = 0 ∧ v = endpointCost M N σ τ},
        (3 / 2 : ℝ) ≤ L := by
      rintro _ ⟨σ, τ, hs0, ht0, rfl⟩
      have hL := endpointCost_self M N σ τ
      by_contra hlt
      have ht2 : τ 2 = 0 := by
        by_contra hne
        have hrev := hL.2.2.1 0 2; rw [ht0] at hrev
        have hm10 : M 0 (τ 2) = 10 := by
          dsimp only [M]; rw [if_neg (Ne.symm hne), if_pos (by left; rfl)]
        have hn02 : N 0 2 = 4 := by simp [N]
        linarith
      have hsc := hL.2.2.2.2 2; rw [ht2, hs0] at hsc
      have hn20 : N 2 0 = 4 := by simp [N]
      have hn22 : N 2 2 = 1 := by simp [N]
      linarith
    apply le_antisymm
    · exact le_trans (csInf_le ⟨3 / 2, hlb⟩ ⟨σd, τd, rfl, rfl, rfl⟩) hcostd
    · exact le_csInf ⟨_, σd, τd, rfl, rfl, rfl⟩ hlb
  exact ⟨M, N, hM, hN, hsM, hsN, hdI_eq, hdir_eq⟩

private lemma twoSidedAnchoredDist_attained {n m : ℕ}
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (k : ℕ) (i₀ : Fin n) (j₀ : Fin m) :
    ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧
      twoSidedAnchoredDist M N k i₀ j₀ = capacityThreshold M N k σ τ ∧
      ∀ σ' τ', τ' (σ' i₀) = i₀ → σ' (τ' j₀) = j₀ →
        twoSidedAnchoredDist M N k i₀ j₀ ≤ capacityThreshold M N k σ' τ' := by
  let S := {p : (Fin n → Fin m) × (Fin m → Fin n) // p.2 (p.1 i₀) = i₀ ∧ p.1 (p.2 j₀) = j₀}
  have hne : Nonempty S := ⟨⟨(fun _ => j₀, fun _ => i₀), ⟨rfl, rfl⟩⟩⟩
  have hfin : Set.Finite {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧ L = capacityThreshold M N k σ τ} := by
    have hr : {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
        τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧ L = capacityThreshold M N k σ τ} =
        Set.range (fun x : S => capacityThreshold M N k x.1.1 x.1.2) := by
      ext L
      exact ⟨fun ⟨σ, τ, h1, h2, he⟩ => ⟨⟨(σ, τ), h1, h2⟩, he.symm⟩,
        fun ⟨⟨⟨σ, τ⟩, h1, h2⟩, he⟩ => ⟨σ, τ, h1, h2, he.symm⟩⟩
    rw [hr]; exact Set.finite_range _
  let F := hfin.toFinset
  have hFne : F.Nonempty :=
    ⟨_, hfin.mem_toFinset.mpr ⟨hne.some.1.1, hne.some.1.2, hne.some.2.1, hne.some.2.2, rfl⟩⟩
  have heq : twoSidedAnchoredDist M N k i₀ j₀ = F.min' hFne := by
    unfold twoSidedAnchoredDist
    apply le_antisymm
    · exact csInf_le hfin.bddBelow (hfin.mem_toFinset.mp (Finset.min'_mem F hFne))
    · exact le_csInf ⟨_, hfin.mem_toFinset.mp (Finset.min'_mem F hFne)⟩
        (fun L hL => Finset.min'_le F L (hfin.mem_toFinset.mpr hL))
  obtain ⟨σ, τ, h1, h2, hv⟩ := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  refine ⟨σ, τ, h1, h2, heq.trans hv, fun σ' τ' h1' h2' => ?_⟩
  rw [heq]; exact Finset.min'_le F _ (hfin.mem_toFinset.mpr ⟨σ', τ', h1', h2', rfl⟩)

private lemma two_by_two_step {k : ℕ} (hk : max 2 2 ≤ k)
    {M N : Fin 2 → Fin 2 → ℝ} (hM : IsCophenetic M) (hN : IsCophenetic N)
    {i₀ : Fin 2} (hi₀ : IsLowestLeaf M i₀) {σ τ : Fin 2 → Fin 2} {L : ℝ}
    (hcap : capacityThreshold M N k σ τ ≤ L)
    (hball : ∀ j : Fin 2, N j (σ i₀) ≤ M i₀ i₀ + L → τ j ≠ i₀) :
    capacityThreshold M N k σ (fullRadiusSurgery M N σ τ L i₀) ≤ L := by
  obtain ⟨hL, hanti⟩ := (capacityThreshold_le_iff hk hM hN).mp hcap
  have hcomb : IsCanonicalCombAt M i₀ := ⟨hM, hi₀, fun i i' hi hi' hii' => by
    have : i.1 ≠ i₀.1 := fun h => hi (Fin.ext h)
    have : i'.1 ≠ i₀.1 := fun h => hi' (Fin.ext h)
    have : i.1 ≠ i'.1 := fun h => hii' (Fin.ext h); omega⟩
  have h0 : N (σ i₀) (σ i₀) ≤ M i₀ i₀ + L := by linarith [hL.2.1 i₀ i₀]
  have hτeq : ∀ j : Fin 2, N j (σ i₀) ≤ M i₀ i₀ + L → τ j = τ (σ i₀) := fun j hj => by
    have : (τ j).1 ≠ i₀.1 := fun h => hball j hj (Fin.ext h)
    have : (τ (σ i₀)).1 ≠ i₀.1 := fun h => hball (σ i₀) h0 (Fin.ext h); exact Fin.ext (by omega)
  have hres := (comb_surgery_core hk hcomb hN hL hanti hball (σ i₀) h0
    (fun j hj => by rw [hτeq j hj])).2
  have hs : redirectSource σ i₀ (σ i₀) = σ := by
    funext i; dsimp [redirectSource]; split_ifs with h <;> [rw [h]; rfl]
  have ht : (fun j => @ite _ (N j (σ i₀) ≤ M i₀ i₀ + L ∧ τ j = τ (σ i₀))
      (Classical.propDecidable _) i₀ (τ j)) = fullRadiusSurgery M N σ τ L i₀ := by
    funext j; dsimp [fullRadiusSurgery]
    by_cases hj : N j (σ i₀) ≤ M i₀ i₀ + L
    · rw [if_pos ⟨hj, hτeq j hj⟩, if_pos hj]
    · rw [if_neg (fun hc => hj hc.1), if_neg hj]
  rwa [hs, ht] at hres

/-- Complete characterization and universal factor-`2` bound for simultaneous two-sided lowest-leaf
anchoring at capacity `k ≥ max(n, m)`: `d_k ≤ d_k^both ≤ 2 d_I ≤ 2 d_k` holds universally, and
`d_k^both = d_k` for all reduced trees if and only if `n + m - 1 ≤ k ∨ (n ≤ 2 ∧ m ≤ 2)`. -/
theorem twoSided_anchoring_preserves_capacity_iff {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) :
    (∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsCophenetic M) (hN : IsCophenetic N),
      IsLowestLeaf M i₀ → IsLowestLeaf N j₀ → let T := treeOfMatrix hn M hM
        let S := treeOfMatrix hm N hN
        intrinsicDist T S k ≤ twoSidedAnchoredDist M N k i₀ j₀ ∧
          twoSidedAnchoredDist M N k i₀ j₀ ≤ 2 * interleavingDist T S ∧
          2 * interleavingDist T S ≤ 2 * intrinsicDist T S k) ∧
    ((∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
      IsLowestLeaf M i₀ → IsLowestLeaf N j₀ → twoSidedAnchoredDist M N k i₀ j₀ =
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k) ↔
      (n + m - 1 ≤ k ∨ (n ≤ 2 ∧ m ≤ 2))) := by
  have huniv : ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
      (hM : IsCophenetic M) (hN : IsCophenetic N),
      IsLowestLeaf M i₀ → IsLowestLeaf N j₀ → let T := treeOfMatrix hn M hM
        let S := treeOfMatrix hm N hN
        intrinsicDist T S k ≤ twoSidedAnchoredDist M N k i₀ j₀ ∧
          twoSidedAnchoredDist M N k i₀ j₀ ≤ 2 * interleavingDist T S ∧
          2 * interleavingDist T S ≤ 2 * intrinsicDist T S k := by
    intro M N i₀ j₀ hM hN hi₀ hj₀ T S
    obtain ⟨σ₁, τ₁, _, _, heq, hmin2⟩ := twoSidedAnchoredDist_attained M N k i₀ j₀
    obtain ⟨_, _, _, hmin⟩ := intrinsicDist_eq_min_cap hn hm hk hM hN
    obtain ⟨σ, τ, hfT, hfS, hdI⟩ :=
      twoSided_anchoring_interleavingDist.1 hn hm M N i₀ j₀ hM hN hi₀ hj₀
    have h2 := (capacityThreshold_le_two_mul_endpointCost hn hm hk M N hM hN).1 σ τ
    have hdIle := (normal_form_and_intrinsicDist_formula hn hm hk M N hM hN).2.2.1
    exact ⟨heq ▸ hmin σ₁ τ₁, by rw [hdI]; exact le_trans (hmin2 σ τ hfT hfS) h2, by linarith⟩
  refine ⟨huniv, ?_⟩
  constructor
  · intro hall
    by_cases hkl : n + m - 1 ≤ k
    · exact Or.inl hkl
    · right
      have hn2 : n ≤ 2 := by
        have hP1 : ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
            (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
            IsLowestLeaf M i₀ → anchoredDist M N k i₀ =
                intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k := by
          intro M N i₀ hM hN hi₀
          obtain ⟨j₀, _, hjmin⟩ := (Finset.univ : Finset (Fin m)).exists_min_image
            (fun j => N j j) (@Finset.univ_nonempty _ _ ⟨⟨0, by omega⟩⟩)
          have hj₀ : IsLowestLeaf N j₀ := fun j => hjmin j (Finset.mem_univ j)
          have hboth := hall M N i₀ j₀ hM hN hi₀ hj₀
          obtain ⟨σ, τ, hfT, _, heq, _⟩ := twoSidedAnchoredDist_attained M N k i₀ j₀
          obtain ⟨_, _, _, _, hamin⟩ := anchoredDist_attained hm M N k i₀
          have hch := intr_le_img_le_anch hn hm hk hM.1 hN.1 i₀
          have hle : anchoredDist M N k i₀ ≤ twoSidedAnchoredDist M N k i₀ j₀ :=
            heq ▸ hamin σ τ hfT
          linarith [hch.1, hch.2]
        exact (((anchoring_preserves_capacity_iff hn hm hk).1.mp hP1)).resolve_left hkl
      have hm2 : m ≤ 2 := by
        have hk' : max m n ≤ k := by rwa [max_comm]
        have hP1 : ∀ (N : Fin m → Fin m → ℝ) (M : Fin n → Fin n → ℝ) (j₀ : Fin m)
            (hN : IsReducedCophenetic N) (hM : IsReducedCophenetic M),
            IsLowestLeaf N j₀ → anchoredDist N M k j₀ =
                intrinsicDist (treeOfMatrix hm N hN.1) (treeOfMatrix hn M hM.1) k := by
          intro N M j₀ hN hM hj₀
          obtain ⟨i₀, _, himin⟩ := (Finset.univ : Finset (Fin n)).exists_min_image
            (fun i => M i i) (@Finset.univ_nonempty _ _ ⟨⟨0, by omega⟩⟩)
          have hi₀ : IsLowestLeaf M i₀ := fun i => himin i (Finset.mem_univ i)
          have hboth := hall M N i₀ j₀ hM hN hi₀ hj₀
          obtain ⟨σ, τ, _, hfS, heq, _⟩ := twoSidedAnchoredDist_attained M N k i₀ j₀
          obtain ⟨_, _, _, _, hamin⟩ := anchoredDist_attained hn N M k j₀
          have hch := intr_le_img_le_anch hm hn hk' hN.1 hM.1 j₀
          have hsym_d : intrinsicDist (treeOfMatrix hm N hN.1) (treeOfMatrix hn M hM.1) k =
              intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k := by
            obtain ⟨σ₁, τ₁, he1, hm1⟩ := intrinsicDist_eq_min_cap hm hn hk' hN.1 hM.1
            obtain ⟨σ₂, τ₂, he2, hm2'⟩ := intrinsicDist_eq_min_cap hn hm hk hM.1 hN.1
            apply le_antisymm
            · rw [he2, ← capacityThreshold_symm hk hM.1 hN.1]; exact hm1 τ₂ σ₂
            · rw [he1, ← capacityThreshold_symm hk' hN.1 hM.1]; exact hm2' τ₁ σ₁
          have hle : anchoredDist N M k j₀ ≤ twoSidedAnchoredDist M N k i₀ j₀ := by
            rw [heq, ← capacityThreshold_symm hk hM.1 hN.1]; exact hamin τ σ hfS
          linarith [hch.1, hch.2]
        exact (((anchoring_preserves_capacity_iff hm hn hk').1.mp hP1)).resolve_left (by omega)
      exact ⟨hn2, hm2⟩
  · intro hcond M N i₀ j₀ hM hN hi₀ hj₀
    apply le_antisymm _ (huniv M N i₀ j₀ hM.1 hN.1 hi₀ hj₀).1
    obtain ⟨_, _, _, _, _, hmin2⟩ := twoSidedAnchoredDist_attained M N k i₀ j₀
    have hlarge : n + m - 1 ≤ k →
        twoSidedAnchoredDist M N k i₀ j₀ ≤
          intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k := by
      intro hkl; rw [(normal_form_and_intrinsicDist_formula hn hm hk M N hM.1 hN.1).2.2.2.2 hkl]
      obtain ⟨σ, τ, hfT, hfS, hdI⟩ :=
        twoSided_anchoring_interleavingDist.1 hn hm M N i₀ j₀ hM.1 hN.1 hi₀ hj₀
      rw [hdI, ← cap_eq_cost_of_mutual hk hM.1 hN.1 {i₀}
        (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hfT) (by simpa using hkl)]
      exact hmin2 σ τ hfT hfS
    rcases hcond with hkl | ⟨hn2, hm2⟩
    · exact hlarge hkl
    · by_cases hsmall : n = 1 ∨ m = 1
      · refine hlarge ?_
        rcases hsmall with rfl | rfl
        · have := le_trans (le_max_right 1 m) hk; omega
        · have := le_trans (le_max_left n 1) hk; omega
      · have hne2 : n = 2 := by omega
        have hme2 : m = 2 := by omega
        subst hne2; subst hme2
        let L := intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k
        have ha := (anchoredDist_eq_of_two_leaves hn le_rfl hm hk M N i₀ hM.1 hN.1 hi₀).1
        obtain ⟨σ, τ, hfT, haeq, _⟩ := anchoredDist_attained hm M N k i₀
        have hcap : capacityThreshold M N k σ τ ≤ L := le_of_eq (haeq.symm.trans ha)
        have hconst_solve : ∀ {A B : Fin 2 → Fin 2 → ℝ} (hA : IsCophenetic A)
            (hB : IsCophenetic B) {a₀ b₀ : Fin 2} (hb₀ : IsLowestLeaf B b₀)
            (f g : Fin 2 → Fin 2),
            capacityThreshold A B k f g ≤ L → (∀ y, g y = a₀) →
            ∃ f' g', g' (f' a₀) = a₀ ∧ f' (g' b₀) = b₀ ∧ capacityThreshold A B k f' g' ≤ L := by
          intro A B hA hB a₀ b₀ hb₀ f g hfg hgconst
          by_cases hfb : f a₀ = b₀
          · exact ⟨f, g, hgconst _, by rw [hgconst, hfb], hfg⟩
          · have hfg' : capacityThreshold B A k g f ≤ L := by
              rwa [capacityThreshold_symm hk hA hB]
            obtain ⟨hL', han'⟩ := (capacityThreshold_le_iff hk hB hA).mp hfg'
            by_cases hex : ∃ x : Fin 2, A x (g b₀) ≤ B b₀ b₀ + L ∧ f x = b₀
            · rcases hex with ⟨x, hx, hfx⟩
              obtain ⟨hc1, _, han1⟩ := redirectSource_feasible hB hA hL' hb₀ hx
              let g' := redirectSource g b₀ x
              refine ⟨f, g', by simp [g', redirectSource, if_neg hfb, hgconst],
                by simp [g', redirectSource, hfx], ?_⟩
              rw [← capacityThreshold_symm hk hA hB, capacityThreshold_le_iff hk hB hA]
              exact ⟨hc1, fun t ht Q hQ => han' t ht Q (han1 t ht Q hQ)⟩
            · let f' := fullRadiusSurgery B A g f L b₀
              refine ⟨f', g, hgconst _, fullRadiusSurgery_anchored hL' b₀, ?_⟩
              rw [← capacityThreshold_symm hk hA hB]
              exact two_by_two_step hk hB hA hb₀ hfg' (fun x hx hfx => hex ⟨x, hx, hfx⟩)
        by_cases hfS : σ (τ j₀) = j₀
        · exact le_trans (hmin2 σ τ hfT hfS) hcap
        · by_cases hτc : ∀ j, τ j = i₀
          · obtain ⟨σ', τ', h1, h2, hc⟩ := hconst_solve hM.1 hN.1 hj₀ σ τ hcap hτc
            exact le_trans (hmin2 σ' τ' h1 h2) hc
          · have hσn : ∀ i : Fin 2, σ i ≠ j₀ := by
              intro i hi
              by_cases hi0 : i = i₀
              · subst hi0; rw [hi] at hfT; exact hfS (by rw [hfT, hi])
              · have hit : i = τ j₀ := by
                  have htne : τ j₀ ≠ i₀ := fun h => hτc (fun j => by
                    by_cases hj : j = j₀
                    · rwa [hj]
                    · have hjs : j = σ i₀ := by
                        have hsne : σ i₀ ≠ j₀ := fun hs => hfS (by rw [← hs, hfT, hs])
                        have : j.1 ≠ j₀.1 := fun he => hj (Fin.ext he)
                        have : (σ i₀).1 ≠ j₀.1 := fun he => hsne (Fin.ext he)
                        exact Fin.ext (by omega)
                      rwa [hjs])
                  have : i.1 ≠ i₀.1 := fun he => hi0 (Fin.ext he)
                  have : (τ j₀).1 ≠ i₀.1 := fun he => htne (Fin.ext he); exact Fin.ext (by omega)
                exact hfS (hit ▸ hi)
            let σ' := fullRadiusSurgery N M τ σ L j₀
            have hcaps : capacityThreshold N M k τ σ ≤ L := by
              rwa [capacityThreshold_symm hk hM.1 hN.1]
            have hcap' : capacityThreshold M N k σ' τ ≤ L := by
              rw [← capacityThreshold_symm hk hM.1 hN.1]
              exact two_by_two_step hk hN.1 hM.1 hj₀ hcaps (fun i _ => hσn i)
            have hfS' : σ' (τ j₀) = j₀ :=
              fullRadiusSurgery_anchored ((capacityThreshold_le_iff hk hN.1 hM.1).mp hcaps).1 j₀
            by_cases hfT' : τ (σ' i₀) = i₀
            · exact le_trans (hmin2 σ' τ hfT' hfS') hcap'
            · have hσ'c : ∀ i : Fin 2, σ' i = j₀ := by
                intro i
                by_cases hi0 : i = i₀
                · subst hi0; dsimp [σ', fullRadiusSurgery] at hfT' ⊢
                  split_ifs with hc
                  · rfl
                  · exact False.elim (hfT' (by rw [if_neg hc]; exact hfT))
                · have hit : i = τ j₀ := by
                    have htne : τ j₀ ≠ i₀ := fun h => hτc (fun j => by
                      by_cases hj : j = j₀
                      · rwa [hj]
                      · have : j = σ i₀ := by
                          have : j.1 ≠ j₀.1 := fun he => hj (Fin.ext he)
                          have : (σ i₀).1 ≠ j₀.1 := fun he => hσn i₀ (Fin.ext he)
                          exact Fin.ext (by omega)
                        rwa [this])
                    have : i.1 ≠ i₀.1 := fun he => hi0 (Fin.ext he)
                    have : (τ j₀).1 ≠ i₀.1 := fun he => htne (Fin.ext he)
                    exact Fin.ext (by omega)
                  rw [hit, hfS']
              have hcap's : capacityThreshold N M k τ σ' ≤ L := by
                rwa [capacityThreshold_symm hk hM.1 hN.1]
              obtain ⟨τ'', σ'', h1, h2, hc⟩ := hconst_solve hN.1 hM.1 hi₀ τ σ' hcap's hσ'c
              rw [capacityThreshold_symm hk hM.1 hN.1] at hc
              exact le_trans (hmin2 σ'' τ'' h2 h1) hc

private lemma esM_d10 (i : Fin 6) : eitherSideM i i ≤ 10 := by
  unfold eitherSideM; rw [if_pos rfl]; split_ifs <;> norm_num

private lemma esM_d2 {i : Fin 6} (h3 : i.1 ≠ 3) : eitherSideM i i ≤ 2 := by
  unfold eitherSideM; rw [if_pos rfl]
  by_cases h0 : i.1 = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0, if_neg h3]

private lemma esN_d2 {j : Fin 6} (h5 : j.1 ≠ 5) : eitherSideN j j ≤ 2 := by
  unfold eitherSideN; rw [if_pos rfl]
  by_cases h0 : j.1 = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0, if_neg h5]

private lemma eitherSide_reduced :
    IsReducedCophenetic eitherSideM ∧ IsReducedCophenetic eitherSideN := by
  have hltM : ∀ i i' : Fin 6, i ≠ i' →
      max (eitherSideM i i) (eitherSideM i' i') < eitherSideM i i' := by
    intro i i' hne
    have hne' : i.1 ≠ i'.1 := fun h => hne (Fin.ext h)
    have h1 : i.1 < 6 := i.2; have h2 : i'.1 < 6 := i'.2
    unfold eitherSideM; rw [if_neg hne, if_pos rfl, if_pos rfl, max_lt_iff]
    constructor <;> (split_ifs <;> first | omega | norm_num)
  have hltN : ∀ j j' : Fin 6, j ≠ j' →
      max (eitherSideN j j) (eitherSideN j' j') < eitherSideN j j' := by
    intro j j' hne
    have hne' : j.1 ≠ j'.1 := fun h => hne (Fin.ext h)
    have h1 : j.1 < 6 := j.2; have h2 : j'.1 < 6 := j'.2
    unfold eitherSideN; rw [if_neg hne, if_pos rfl, if_pos rfl, max_lt_iff]
    constructor <;> (split_ifs <;> first | omega | norm_num)
  refine ⟨⟨⟨fun i i' => ?_, fun i i' => ?_, fun i i' w => ?_⟩, hltM⟩,
    ⟨⟨fun j j' => ?_, fun j j' => ?_, fun j j' w => ?_⟩, hltN⟩⟩
  · unfold eitherSideM
    by_cases h : i = i'
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h)]; split_ifs <;> first | rfl | omega
  · by_cases h : i = i'
    · rw [h, max_self]
    · exact le_of_lt (hltM i i' h)
  · by_cases h1 : i = i'
    · rw [h1]; by_cases h2 : i' = w
      · rw [h2, max_self]
      · exact le_max_of_le_left (le_trans (le_max_left _ _) (le_of_lt (hltM i' w h2)))
    · by_cases h2 : i = w
      · rw [← h2]; exact le_max_right _ _
      · by_cases h3 : w = i'
        · rw [h3]; exact le_max_left _ _
        · have h12 : i.1 ≠ w.1 := fun h => h2 (Fin.ext h)
          have h23 : w.1 ≠ i'.1 := fun h => h3 (Fin.ext h)
          have h13 : i.1 ≠ i'.1 := fun h => h1 (Fin.ext h)
          have := i.2; have := i'.2; have := w.2
          unfold eitherSideM; rw [if_neg h1, if_neg h2, if_neg h3]
          by_cases a : i.1 < 4 <;> by_cases b : i'.1 < 4 <;> by_cases c : w.1 < 4 <;>
            simp only [a, b, c, show 4 ≤ i.1 ↔ ¬ i.1 < 4 by omega,
              show 4 ≤ i'.1 ↔ ¬ i'.1 < 4 by omega, show 4 ≤ w.1 ↔ ¬ w.1 < 4 by omega,
              and_self, and_false, false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          · split_ifs <;> first | omega | norm_num
          · split_ifs <;> norm_num
          · exact le_max_right _ _
          · exact le_max_left _ _
          · exact le_max_left _ _
          · exact le_max_right _ _
          · norm_num
          · norm_num
  · unfold eitherSideN
    by_cases h : j = j'
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h)]; split_ifs <;> first | rfl | omega
  · by_cases h : j = j'
    · rw [h, max_self]
    · exact le_of_lt (hltN j j' h)
  · by_cases h1 : j = j'
    · rw [h1]; by_cases h2 : j' = w
      · rw [h2, max_self]
      · exact le_max_of_le_left (le_trans (le_max_left _ _) (le_of_lt (hltN j' w h2)))
    · by_cases h2 : j = w
      · rw [← h2]; exact le_max_right _ _
      · by_cases h3 : w = j'
        · rw [h3]; exact le_max_left _ _
        · have h12 : j.1 ≠ w.1 := fun h => h2 (Fin.ext h)
          have h23 : w.1 ≠ j'.1 := fun h => h3 (Fin.ext h)
          have h13 : j.1 ≠ j'.1 := fun h => h1 (Fin.ext h)
          have := j.2; have := j'.2; have := w.2
          unfold eitherSideN; rw [if_neg h1, if_neg h2, if_neg h3]
          by_cases a : j.1 < 3 <;> by_cases b : j'.1 < 3 <;> by_cases c : w.1 < 3 <;>
            simp only [a, b, c, show 3 ≤ j.1 ↔ ¬ j.1 < 3 by omega,
              show 3 ≤ j'.1 ↔ ¬ j'.1 < 3 by omega, show 3 ≤ w.1 ↔ ¬ w.1 < 3 by omega,
              and_self, and_false, false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          · split_ifs <;> first | omega | norm_num
          · split_ifs <;> norm_num
          · exact le_max_right _ _
          · exact le_max_left _ _
          · exact le_max_left _ _
          · exact le_max_right _ _
          · split_ifs <;> norm_num
          · split_ifs <;> first | omega | norm_num

private lemma eitherSide_block_sep {σ τ : Fin 6 → Fin 6} {L : ℝ}
    (hL : EndpointCostLe eitherSideM eitherSideN σ τ L) (hLlt : L < 10) :
    σ 3 = 5 ∧ τ 5 = 3 ∧ (∀ i : Fin 6, i.1 < 3 → (σ i).1 = 3 ∨ (σ i).1 = 4) ∧
      (∀ i : Fin 6, 4 ≤ i.1 → (σ i).1 < 3) ∧
      (∀ j : Fin 6, j.1 < 3 → 4 ≤ (τ j).1) ∧
      (∀ j : Fin 6, j.1 = 3 ∨ j.1 = 4 → (τ j).1 < 3) := by
  have hts3 : τ (σ 3) = 3 := by
    by_contra hne
    have hc := hL.2.2.2.1 3
    have hm33 : eitherSideM 3 3 = 10 := by simp [eitherSideM]
    have hge : 40 ≤ eitherSideM 3 (τ (σ 3)) := by
      generalize τ (σ 3) = x at hne ⊢
      unfold eitherSideM; rw [if_neg (Ne.symm hne)]
      by_cases c : x.1 < 4
      · rw [if_pos ⟨by simp, c⟩, if_pos (by left; rfl)]
      · rw [if_neg (by omega), if_neg (by simp)]; norm_num
    linarith
  have hst5 : σ (τ 5) = 5 := by
    by_contra hne
    have hc := hL.2.2.2.2 5
    have hn55 : eitherSideN 5 5 = 10 := by simp [eitherSideN]
    have hge : 40 ≤ eitherSideN 5 (σ (τ 5)) := by
      unfold eitherSideN; rw [if_neg (Ne.symm hne)]
      split_ifs with c1 c2 c3 c4
      · exact False.elim (by have : (5 : Fin 6).1 = 5 := rfl; omega)
      · exact False.elim (by have : (5 : Fin 6).1 = 5 := rfl; omega)
      · norm_num
      · exact False.elim (c4 (by left; rfl))
      · norm_num
    linarith
  have hs3_ge : 3 ≤ (σ 3).1 := by
    by_contra hlt
    have hrev := hL.2.2.1 (σ 3) 0; rw [hts3] at hrev
    have hnle : eitherSideN (σ 3) 0 ≤ 18 := by
      unfold eitherSideN
      by_cases he : σ 3 = 0
      · rw [he]; simp
      · rw [if_neg he, if_pos ⟨by omega, by simp⟩]; split_ifs <;> norm_num
    have ht0 : τ 0 = 3 := by
      by_contra hne
      have : 40 ≤ eitherSideM 3 (τ 0) := by
        unfold eitherSideM; rw [if_neg (Ne.symm hne)]
        by_cases c : (τ 0).1 < 4
        · rw [if_pos ⟨by simp, c⟩, if_pos (by left; rfl)]
        · rw [if_neg (by omega), if_neg (by simp)]; norm_num
      linarith
    have hr0 := hL.2.2.1 0 0; rw [ht0] at hr0
    have hm33 : eitherSideM 3 3 = 10 := by simp [eitherSideM]
    have hn00 : eitherSideN 0 0 = 0 := by simp [eitherSideN]
    linarith
  have hs3 : σ 3 = 5 := by
    by_contra hne
    have h34 : (σ 3).1 = 3 ∨ (σ 3).1 = 4 := by
      have := (σ 3).2; have : (σ 3).1 ≠ 5 := fun h => hne (Fin.ext h); omega
    have hrev := hL.2.2.1 (σ 3) 0
    have hr3 := hL.2.2.1 (σ 3) (if (σ 3).1 = 3 then 4 else 3); rw [hts3] at hr3
    have hn8 : eitherSideN (σ 3) (if (σ 3).1 = 3 then 4 else 3) = 8 := by
      rcases h34 with h | h <;> simp [eitherSideN, Fin.ext_iff, h]
    have ht34 : ∀ j : Fin 6, j.1 = 3 ∨ j.1 = 4 → τ j = 3 := by
      intro j hj
      by_cases hje : j = σ 3
      · rwa [hje]
      · have hje2 : j = (if (σ 3).1 = 3 then 4 else 3) := by
          apply Fin.ext
          have : j.1 ≠ (σ 3).1 := fun h => hje (Fin.ext h)
          rcases h34 with h | h <;> simp [h] <;> omega
        rw [hje2]
        by_contra hne'
        have : 40 ≤ eitherSideM 3 (τ (if (σ 3).1 = 3 then 4 else 3)) := by
          generalize τ (if (σ 3).1 = 3 then 4 else 3) = x at hne' ⊢
          unfold eitherSideM; rw [if_neg (Ne.symm hne')]
          by_cases c : x.1 < 4
          · rw [if_pos ⟨by simp, c⟩, if_pos (by left; rfl)]
          · rw [if_neg (by omega), if_neg (by simp)]; norm_num
        linarith
    have hfw0 := hL.2.1 3 0
    have hs0_ge : 3 ≤ (σ 0).1 := by
      by_contra hlt
      have hm40 : eitherSideM 3 0 = 40 := by simp [eitherSideM, Fin.ext_iff]
      have hn100 : eitherSideN (σ 3) (σ 0) = 100 := by
        unfold eitherSideN
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_neg (by omega), if_neg (by omega)]
      linarith
    have hs0_ne5 : (σ 0).1 ≠ 5 := by
      intro h5
      have hf00 := hL.2.1 0 0
      have : σ 0 = 5 := Fin.ext h5
      rw [this] at hf00; simp only [eitherSideM, eitherSideN] at hf00; norm_num at hf00; linarith
    have ht_s0 : τ (σ 0) = 3 := ht34 (σ 0) (by have := (σ 0).2; omega)
    have hc0 := hL.2.2.2.1 0
    rw [ht_s0] at hc0; simp only [eitherSideM, Fin.ext_iff] at hc0; norm_num at hc0; linarith
  have ht5 : τ 5 = 3 := by rwa [← hs3]
  have hsA : ∀ i : Fin 6, i.1 < 3 → (σ i).1 = 3 ∨ (σ i).1 = 4 := by
    intro i hi
    have hge : 3 ≤ (σ i).1 := by
      by_contra hlt
      have hfw := hL.2.1 3 i; rw [hs3] at hfw
      have hm40 : eitherSideM 3 i = 40 := by
        unfold eitherSideM
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_pos (by simp; omega), if_pos (by left; rfl)]
      have hn100 : eitherSideN 5 (σ i) = 100 := by
        unfold eitherSideN
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_neg (by simp), if_neg (by simp; omega)]
      linarith
    have hne5 : (σ i).1 ≠ 5 := by
      intro h5
      have hc := hL.2.2.2.1 i
      have : σ i = 5 := Fin.ext h5; rw [this, ht5] at hc
      have hm40 : eitherSideM i 3 = 40 := by
        unfold eitherSideM
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_pos (by simp; omega), if_pos (by right; rfl)]
      have hmi : eitherSideM i i ≤ 2 := esM_d2 (by omega); linarith
    have := (σ i).2; omega
  have htB : ∀ j : Fin 6, j.1 = 3 ∨ j.1 = 4 → (τ j).1 < 3 := by
    intro j hj
    have hlt4 : (τ j).1 < 4 := by
      by_contra hge
      have hrev := hL.2.2.1 5 j; rw [ht5] at hrev
      have hn40 : eitherSideN 5 j = 40 := by
        unfold eitherSideN
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_neg (by simp), if_pos (by simp; omega), if_pos (by left; rfl)]
      have hm100 : eitherSideM 3 (τ j) = 100 := by
        unfold eitherSideM
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_neg (by simp; omega), if_neg (by simp)]
      linarith
    have hne3 : (τ j).1 ≠ 3 := by
      intro h3
      have hc := hL.2.2.2.2 j
      have : τ j = 3 := Fin.ext h3; rw [this, hs3] at hc
      have hn40 : eitherSideN j 5 = 40 := by
        unfold eitherSideN
        rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
          if_neg (by simp), if_pos (by simp; omega), if_pos (by right; rfl)]
      have hnj : eitherSideN j j ≤ 2 := esN_d2 (by omega); linarith
    omega
  have htA : ∀ j : Fin 6, j.1 < 3 → 4 ≤ (τ j).1 := by
    intro j hj
    by_contra hlt
    have hrev := hL.2.2.1 5 j; rw [ht5] at hrev
    have hn100 : eitherSideN 5 j = 100 := by
      unfold eitherSideN
      rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
        if_neg (by simp), if_neg (by simp; omega)]
    have hsc := hL.2.2.2.2 j
    have hge3 : 3 ≤ (σ (τ j)).1 := by
      by_cases h3 : (τ j).1 = 3
      · have : τ j = 3 := Fin.ext h3; rw [this, hs3]; simp
      · rcases hsA (τ j) (by omega) with h | h <;> omega
    have hnj : eitherSideN j (σ (τ j)) = 100 := by
      unfold eitherSideN
      rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
        if_neg (by omega), if_neg (by omega)]
    have hnjj : eitherSideN j j ≤ 2 := esN_d2 (by omega); linarith
  have hsB : ∀ i : Fin 6, 4 ≤ i.1 → (σ i).1 < 3 := by
    intro i hi
    by_contra hge
    have htc := hL.2.2.2.1 i
    have hlt4 : (τ (σ i)).1 < 4 := by
      by_cases h5 : (σ i).1 = 5
      · have : σ i = 5 := Fin.ext h5; rw [this, ht5]; simp
      · have := (σ i).2; have := htB (σ i) (by omega); omega
    have hmi : eitherSideM i (τ (σ i)) = 100 := by
      unfold eitherSideM
      rw [if_neg (fun h => by have := congrArg Fin.val h; omega),
        if_neg (by omega), if_neg (by omega)]
    have hmii : eitherSideM i i ≤ 2 := esM_d2 (by omega)
    have := i.2; linarith
  exact ⟨hs3, ht5, hsA, hsB, htA, htB⟩

private lemma eitherSide_imgT_ge : 10 ≤ imageAnchoredDist eitherSideM eitherSideN 7 0 := by
  obtain ⟨hM, hN⟩ := eitherSide_reduced
  have hk : max 6 6 ≤ 7 := by omega
  obtain ⟨σ, τ, ⟨j₀, hj₀⟩, heq, _⟩ :=
    imageAnchoredDist_attained (by omega) eitherSideM eitherSideN 7 0
  rw [heq]
  by_contra hlt
  have hcap0 := (capacityThreshold_le_iff hk hM.1 hN.1).mp
    (le_rfl : capacityThreshold eitherSideM eitherSideN 7 σ τ ≤ _)
  generalize capacityThreshold eitherSideM eitherSideN 7 σ τ = L at hlt hcap0
  rcases hcap0 with ⟨hL, hcap⟩
  have hLlt : L < 10 := lt_of_not_ge hlt
  obtain ⟨_, ht5, _, _, htA, htB⟩ := eitherSide_block_sep hL hLlt
  have hj₀34 : j₀ = 3 ∨ j₀ = 4 := by
    have : j₀.1 = 3 ∨ j₀.1 = 4 := by
      by_contra hno
      by_cases h1 : j₀.1 < 3
      · have := htA j₀ h1; rw [hj₀] at this; simp at this
      · have h5 : j₀ = 5 := Fin.ext (by have := j₀.2; omega)
        rw [h5, ht5] at hj₀; simp [Fin.ext_iff] at hj₀
    rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have hτ34 : τ 3 = 0 ∧ τ 4 = 0 := by
    have h3 := htB 3 (Or.inl rfl)
    have h4 := htB 4 (Or.inr rfl)
    rcases hj₀34 with rfl | rfl
    · refine ⟨hj₀, ?_⟩
      by_contra hne
      have hrev := hL.2.2.1 3 4; rw [hj₀] at hrev
      have hm18 : eitherSideM 0 (τ 4) = 18 := by
        unfold eitherSideM
        rw [if_neg (Ne.symm hne), if_pos (by simp; omega), if_neg (by simp; omega),
          if_pos (by left; rfl)]
      have hn8 : eitherSideN 3 4 = 8 := by simp [eitherSideN, Fin.ext_iff]
      linarith
    · refine ⟨?_, hj₀⟩
      by_contra hne
      have hrev := hL.2.2.1 3 4; rw [hj₀] at hrev
      have hm18 : eitherSideM (τ 3) 0 = 18 := by
        unfold eitherSideM
        rw [if_neg hne, if_pos (by simp; omega), if_neg (by simp; omega),
          if_pos (by right; rfl)]
      have hn8 : eitherSideN 3 4 = 8 := by simp [eitherSideN, Fin.ext_iff]
      linarith
  let t := (7 / 10 : ℝ) * L
  have ht : t ∈ Set.Icc (0 : ℝ) L :=
    ⟨by dsimp [t]; linarith [hL.1], by dsimp [t]; linarith [hL.1]⟩
  let Q : Finset (Fin 6 ⊕ Fin 6) :=
    {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4}
  have hmemQ : ∀ u : Fin 6 ⊕ Fin 6, u ∈ Q ↔
      match u with
      | Sum.inl i => 1 ≤ i.1 ∧ i.1 < 4
      | Sum.inr j => j.1 < 5 := by
    intro u
    cases u with
    | inl i =>
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        simp only [Fin.ext_iff]; change i.1 = 0 ∨ _; omega
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Q]
    | inr j =>
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
        simp only [Fin.ext_iff]; change j.1 = 0 ∨ _; omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Q]
  have hQc : Q.card = 8 := by
    dsimp only [Q]
    repeat' (rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff])])
    rfl
  have hanti : IsStrictAntichain (maxPathMat eitherSideM eitherSideN σ τ L t) Q := by
    have hlr : ∀ (i j : Fin 6), 1 ≤ i.1 ∧ i.1 < 4 → j.1 < 5 →
        WitnessHolds eitherSideM eitherSideN σ τ false (Sum.inl i) (Sum.inr j) L t := by
      intro i j hi hj; dsimp only [WitnessHolds, t]
      have hnj : eitherSideN j j ≤ 2 := esN_d2 (by omega)
      by_cases hj3 : j.1 < 3
      · have htb := htA j hj3
        have hm100 : eitherSideM i (τ j) = 100 := by
          unfold eitherSideM
          rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
            if_neg (by omega), if_neg (by omega)]
        have hmi : eitherSideM i i ≤ 10 := by
          unfold eitherSideM; rw [if_pos rfl]; split_ifs <;> norm_num
        rw [hm100]; constructor <;> linarith
      · have hτ0 : τ j = 0 := by
          have hj34 : j = 3 ∨ j = 4 := by simp only [Fin.ext_iff]; change j.1 = 3 ∨ j.1 = 4; omega
          rcases hj34 with rfl | rfl <;> [exact hτ34.1; exact hτ34.2]
        rw [hτ0]
        have hne0 : i ≠ 0 := fun e => by have := congrArg Fin.val e; simp at this; omega
        by_cases hi3 : i.1 = 3
        · have hm40 : eitherSideM i 0 = 40 := by
            unfold eitherSideM; rw [if_neg hne0, if_pos (by simp; omega), if_pos (Or.inl hi3)]
          have hmi : eitherSideM i i = 10 := by
            unfold eitherSideM; rw [if_pos rfl, if_neg (by omega), if_pos hi3]
          rw [hm40, hmi]; constructor <;> linarith
        · have hm18 : eitherSideM i 0 = 18 := by
            unfold eitherSideM
            rw [if_neg hne0, if_pos (by simp; omega), if_neg (by simp; omega),
              if_pos (by right; rfl)]
          have hmi : eitherSideM i i = 2 := by
            unfold eitherSideM; rw [if_pos rfl, if_neg (by omega), if_neg hi3]
          rw [hm18, hmi]; constructor <;> linarith
    intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
    have hu' := (hmemQ u).mp hu
    have hv' := (hmemQ v).mp hv
    cases u <;> cases v
    · rename_i i i'; left; dsimp only [WitnessHolds, t] at hu' hv' ⊢
      have hne : i ≠ i' := fun e => huv (congrArg Sum.inl e)
      by_cases h3 : i.1 = 3 ∨ i'.1 = 3
      · have hm40 : eitherSideM i i' = 40 := by
          unfold eitherSideM; rw [if_neg hne, if_pos (by omega), if_pos h3]
        have hd : max (eitherSideM i i) (eitherSideM i' i') ≤ 10 := by
          refine max_le ?_ ?_ <;> (unfold eitherSideM; rw [if_pos rfl]; split_ifs <;> norm_num)
        linarith
      · have hm16 : eitherSideM i i' = 16 := by
          unfold eitherSideM; rw [if_neg hne, if_pos (by omega), if_neg h3, if_neg (by omega)]
        have hd : max (eitherSideM i i) (eitherSideM i' i') ≤ 2 :=
          max_le (esM_d2 (by omega)) (esM_d2 (by omega))
        linarith
    · rename_i i j; exact Or.inl (hlr i j hu' hv')
    · rename_i j i; exact Or.inl (hlr i j hv' hu')
    · rename_i j j'; right; dsimp only [WitnessHolds, t] at hu' hv' ⊢
      have hne : j ≠ j' := fun e => huv (congrArg Sum.inr e)
      have hn8 : 8 ≤ eitherSideN j j' := by
        unfold eitherSideN; rw [if_neg hne]; split_ifs <;> norm_num
      have hd : max (eitherSideN j j) (eitherSideN j' j') ≤ 2 :=
        max_le (esN_d2 (by omega)) (esN_d2 (by omega))
      linarith
  have := hcap t ht Q hanti
  omega

private lemma eitherSide_imgS_ge : 10 ≤ imageAnchoredDist eitherSideN eitherSideM 7 0 := by
  obtain ⟨hM, hN⟩ := eitherSide_reduced
  have hk : max 6 6 ≤ 7 := by omega
  obtain ⟨τ, σ, ⟨i₀, hi₀⟩, heq, _⟩ :=
    imageAnchoredDist_attained (by omega) eitherSideN eitherSideM 7 0
  rw [heq, capacityThreshold_symm hk hM.1 hN.1]
  by_contra hlt
  have hcap0 := (capacityThreshold_le_iff hk hM.1 hN.1).mp
    (le_rfl : capacityThreshold eitherSideM eitherSideN 7 σ τ ≤ _)
  generalize capacityThreshold eitherSideM eitherSideN 7 σ τ = L at hlt hcap0
  rcases hcap0 with ⟨hL, hcap⟩
  have hLlt : L < 10 := lt_of_not_ge hlt
  obtain ⟨hs3, _, hsA, hsB, _, _⟩ := eitherSide_block_sep hL hLlt
  have hi₀45 : i₀ = 4 ∨ i₀ = 5 := by
    have : i₀.1 = 4 ∨ i₀.1 = 5 := by
      by_contra hno
      by_cases h1 : i₀.1 < 3
      · rcases hsA i₀ h1 with h | h <;> (rw [hi₀] at h; simp at h)
      · have h3 : i₀ = 3 := Fin.ext (by have := i₀.2; omega)
        rw [h3, hs3] at hi₀; simp [Fin.ext_iff] at hi₀
    rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have hσ45 : σ 4 = 0 ∧ σ 5 = 0 := by
    have h4 := hsB 4 (by simp)
    have h5 := hsB 5 (by simp)
    rcases hi₀45 with rfl | rfl
    · refine ⟨hi₀, ?_⟩
      by_contra hne
      have hfw := hL.2.1 4 5; rw [hi₀] at hfw
      have hn18 : eitherSideN 0 (σ 5) = 18 := by
        unfold eitherSideN
        rw [if_neg (Ne.symm hne), if_pos (by simp; omega),
          if_pos (by left; rfl)]
      have hm8 : eitherSideM 4 5 = 8 := by simp [eitherSideM, Fin.ext_iff]
      linarith
    · refine ⟨?_, hi₀⟩
      by_contra hne
      have hfw := hL.2.1 4 5; rw [hi₀] at hfw
      have hn18 : eitherSideN (σ 4) 0 = 18 := by
        unfold eitherSideN; rw [if_neg hne, if_pos (by simp; omega), if_pos (by right; rfl)]
      have hm8 : eitherSideM 4 5 = 8 := by simp [eitherSideM, Fin.ext_iff]
      linarith
  let t := (3 / 10 : ℝ) * L
  have ht : t ∈ Set.Icc (0 : ℝ) L :=
    ⟨by dsimp [t]; linarith [hL.1], by dsimp [t]; linarith [hL.1]⟩
  let Q : Finset (Fin 6 ⊕ Fin 6) :=
    {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2}
  have hmemQ : ∀ u : Fin 6 ⊕ Fin 6, u ∈ Q ↔
      match u with
      | Sum.inl _ => True
      | Sum.inr j => j.1 = 1 ∨ j.1 = 2 := by
    intro u
    cases u with
    | inl i =>
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        simp only [Fin.ext_iff]; change i.1 = 0 ∨ _; omega
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Q]
    | inr j =>
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
        simp only [Fin.ext_iff]; change j.1 = 0 ∨ _; omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Q]
  have hQc : Q.card = 8 := by
    dsimp only [Q]
    repeat' (rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff])])
    rfl
  have hanti : IsStrictAntichain (maxPathMat eitherSideM eitherSideN σ τ L t) Q := by
    have hlr : ∀ (i j : Fin 6), j.1 = 1 ∨ j.1 = 2 →
        WitnessHolds eitherSideM eitherSideN σ τ true (Sum.inl i) (Sum.inr j) L t := by
      intro i j hj; dsimp only [WitnessHolds, t]
      have hnj : eitherSideN j j = 2 := by
        unfold eitherSideN; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
      by_cases hi4 : i.1 < 4
      · have hsa : 3 ≤ (σ i).1 := by
          by_cases hi3 : i.1 < 3
          · rcases hsA i hi3 with h | h <;> omega
          · rw [show i = 3 from Fin.ext (by omega), hs3]; simp
        have hn100 : eitherSideN (σ i) j = 100 := by
          unfold eitherSideN
          rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
            if_neg (by omega), if_neg (by omega)]
        have hmi : eitherSideM i i ≤ 10 := by
          unfold eitherSideM; rw [if_pos rfl]; split_ifs <;> norm_num
        rw [hn100, hnj]; constructor <;> linarith
      · have hs0 : σ i = 0 := by
          have hi45 : i = 4 ∨ i = 5 := by
            simp only [Fin.ext_iff]; change i.1 = 4 ∨ i.1 = 5; have := i.2; omega
          rcases hi45 with rfl | rfl <;> [exact hσ45.1; exact hσ45.2]
        have hne0 : (0 : Fin 6) ≠ j := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have hn18 : eitherSideN 0 j = 18 := by
          unfold eitherSideN; rw [if_neg hne0, if_pos (by simp; omega), if_pos (by left; rfl)]
        have hmi : eitherSideM i i = 2 := by
          unfold eitherSideM; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        rw [hs0, hn18, hnj, hmi]; constructor <;> linarith
    intro u hu v hv huv; rw [maxPathMat_incomp_iff hM.1 hN.1 hL ht]
    have hu' := (hmemQ u).mp hu
    have hv' := (hmemQ v).mp hv
    cases u <;> cases v
    · rename_i i i'; left; dsimp only [WitnessHolds, t]
      have hne : i ≠ i' := fun e => huv (congrArg Sum.inl e)
      by_cases h3 : i.1 = 3 ∨ i'.1 = 3
      · have hge40 : 40 ≤ eitherSideM i i' := by
          unfold eitherSideM; rw [if_neg hne]
          by_cases hc : i.1 < 4 ∧ i'.1 < 4
          · rw [if_pos hc, if_pos h3]
          · rw [if_neg hc, if_neg (by omega)]; norm_num
        have hd : max (eitherSideM i i) (eitherSideM i' i') ≤ 10 := by
          refine max_le ?_ ?_ <;> (unfold eitherSideM; rw [if_pos rfl]; split_ifs <;> norm_num)
        linarith
      · have hge8 : 8 ≤ eitherSideM i i' := by
          unfold eitherSideM; rw [if_neg hne]; split_ifs <;> norm_num
        have hd : max (eitherSideM i i) (eitherSideM i' i') ≤ 2 :=
          max_le (esM_d2 (by omega)) (esM_d2 (by omega))
        linarith
    · rename_i i j; exact Or.inr (hlr i j hv')
    · rename_i j i; exact Or.inr (hlr i j hu')
    · rename_i j j'; right; dsimp only [WitnessHolds, t] at hu' hv' ⊢
      have hne : j ≠ j' := fun e => huv (congrArg Sum.inr e)
      have hn16 : eitherSideN j j' = 16 := by
        unfold eitherSideN; rw [if_neg hne, if_pos (by omega), if_neg (by omega)]
      have hd : max (eitherSideN j j) (eitherSideN j' j') ≤ 2 :=
        max_le (esN_d2 (by omega)) (esN_d2 (by omega))
      linarith
  have := hcap t ht Q hanti
  omega

private lemma eitherSide_both_le
    (hcost0 : EndpointCostLe eitherSideM eitherSideN
      (fun i => if i.1 < 3 then 3 else if i.1 = 3 then 5 else 0)
      (fun j => if j.1 < 3 then 4 else if j.1 = 5 then 3 else 0) 8) :
    twoSidedAnchoredDist eitherSideM eitherSideN 7 0 0 ≤ 10 := by
  let σ₀ : Fin 6 → Fin 6 := fun i => if i.1 < 3 then 3 else if i.1 = 3 then 5 else 0
  let τ₀ : Fin 6 → Fin 6 := fun j => if j.1 < 3 then 4 else if j.1 = 5 then 3 else 0
  obtain ⟨hM, hN⟩ := eitherSide_reduced
  have hk : max 6 6 ≤ 7 := by omega
  obtain ⟨_, _, _, _, _, hmin2⟩ := twoSidedAnchoredDist_attained eitherSideM eitherSideN 7 0 0
  refine le_trans (hmin2 σ₀ τ₀ rfl rfl) ?_
  have hL10 : EndpointCostLe eitherSideM eitherSideN σ₀ τ₀ 10 :=
    endpointCostLe_mono hcost0 (by norm_num)
  rw [capacityThreshold_le_iff hk hM.1 hN.1]
  refine ⟨hL10, fun t ht Q hQ => ?_⟩
  have hincQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      WitnessHolds eitherSideM eitherSideN σ₀ τ₀ false u v 10 t ∨
        WitnessHolds eitherSideM eitherSideN σ₀ τ₀ true u v 10 t :=
    fun u hu v hv huv => (maxPathMat_incomp_iff hM.1 hN.1 hL10 ht u v).mp (hQ u hu v hv huv)
  let C : Finset (Fin 6 ⊕ Fin 6) := {Sum.inl 3, Sum.inr 5}
  let A : Finset (Fin 6 ⊕ Fin 6) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 3, Sum.inr 4}
  let B : Finset (Fin 6 ⊕ Fin 6) := {Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2}
  have hcov : Q ⊆ C ∪ (A ∪ B) := by
    intro u _
    cases u with
    | inl i =>
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        simp only [Fin.ext_iff]; change i.1 = 0 ∨ _; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [C, A, B]
    | inr j =>
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
        simp only [Fin.ext_iff]; change j.1 = 0 ∨ _; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [C, A, B]
  have hcC : (Q ∩ C).card ≤ 1 := by
    by_cases h3 : (Sum.inl 3 : Fin 6 ⊕ Fin 6) ∈ Q
    · have h5 : (Sum.inr 5 : Fin 6 ⊕ Fin 6) ∉ Q := fun h5 =>
        mutual_not_incomp hM.1 hN.1 hL10 ht rfl rfl (hQ _ h3 _ h5 (by simp))
      have hsub : Q ∩ C ⊆ {Sum.inl 3} := fun u hu => by
        rcases Finset.mem_inter.mp hu with ⟨huQ, huC⟩
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at huC
        rcases huC with rfl | rfl <;> [simp; exact False.elim (h5 huQ)]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : Q ∩ C ⊆ {Sum.inr 5} := fun u hu => by
        rcases Finset.mem_inter.mp hu with ⟨huQ, huC⟩
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at huC
        rcases huC with rfl | rfl <;> [exact False.elim (h3 huQ); simp]
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have hcA : (Q ∩ A).card ≤ 3 := by
    have hcard3 : ∀ a b c : Fin 6 ⊕ Fin 6, ({a, b, c} : Finset (Fin 6 ⊕ Fin 6)).card ≤ 3 :=
      fun a b c => le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) (by simp))
    by_cases h0 : (Sum.inl 0 : Fin 6 ⊕ Fin 6) ∈ Q
    · have hn34 : ∀ j : Fin 6, j = 3 ∨ j = 4 → (Sum.inr j : Fin 6 ⊕ Fin 6) ∉ Q := by
        intro j hj hjQ
        rcases hj with rfl | rfl <;>
          (rcases hincQ _ h0 _ hjQ (by simp) with ⟨ha, _⟩ | ⟨_, ha⟩
           · simp only [τ₀, eitherSideM, Fin.ext_iff] at ha; norm_num at ha; linarith [ht.1]
           · simp only [σ₀, eitherSideM, eitherSideN, Fin.ext_iff] at ha; norm_num at ha)
      have hsub : Q ∩ A ⊆ {Sum.inl 0, Sum.inl 1, Sum.inl 2} := fun u hu => by
        rcases Finset.mem_inter.mp hu with ⟨huQ, huA⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at huA
        rcases huA with rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact False.elim (hn34 _ (Or.inl rfl) huQ)
        · exact False.elim (hn34 _ (Or.inr rfl) huQ)
      exact le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
    · by_cases ht7 : 7 ≤ t
      · have hn12 : ¬ ((Sum.inl 1 : Fin 6 ⊕ Fin 6) ∈ Q ∧ Sum.inl 2 ∈ Q) := by
          rintro ⟨h1, h2⟩
          rcases hincQ _ h1 _ h2 (by simp [Fin.ext_iff]) with ha | ha
          · simp only [WitnessHolds, eitherSideM, Fin.ext_iff] at ha; norm_num at ha; linarith
          · simp only [WitnessHolds, σ₀, eitherSideM, eitherSideN] at ha; norm_num at ha
        by_cases h1 : (Sum.inl 1 : Fin 6 ⊕ Fin 6) ∈ Q
        · refine le_trans (Finset.card_le_card (s := Q ∩ A)
            (t := {Sum.inl 1, Sum.inr 3, Sum.inr 4}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huA⟩
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at huA
          rcases huA with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (hn12 ⟨h1, huQ⟩) | simp
        · refine le_trans (Finset.card_le_card (s := Q ∩ A)
            (t := {Sum.inl 2, Sum.inr 3, Sum.inr 4}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huA⟩
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at huA
          rcases huA with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (h1 huQ) | simp
      · have hn34 : ¬ ((Sum.inr 3 : Fin 6 ⊕ Fin 6) ∈ Q ∧ Sum.inr 4 ∈ Q) := by
          rintro ⟨h3, h4⟩
          rcases hincQ _ h3 _ h4 (by simp [Fin.ext_iff]) with ha | ha
          · simp only [WitnessHolds, τ₀, eitherSideM, eitherSideN] at ha; norm_num at ha
          · simp only [WitnessHolds, eitherSideN, Fin.ext_iff] at ha; norm_num at ha; linarith
        by_cases h3 : (Sum.inr 3 : Fin 6 ⊕ Fin 6) ∈ Q
        · refine le_trans (Finset.card_le_card (s := Q ∩ A)
            (t := {Sum.inl 1, Sum.inl 2, Sum.inr 3}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huA⟩
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at huA
          rcases huA with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (hn34 ⟨h3, huQ⟩) | simp
        · refine le_trans (Finset.card_le_card (s := Q ∩ A)
            (t := {Sum.inl 1, Sum.inl 2, Sum.inr 4}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huA⟩
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at huA
          rcases huA with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (h3 huQ) | simp
  have hcB : (Q ∩ B).card ≤ 3 := by
    have hcard3 : ∀ a b c : Fin 6 ⊕ Fin 6, ({a, b, c} : Finset (Fin 6 ⊕ Fin 6)).card ≤ 3 :=
      fun a b c => le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) (by simp))
    by_cases h0 : (Sum.inr 0 : Fin 6 ⊕ Fin 6) ∈ Q
    · have hn45 : ∀ i : Fin 6, i = 4 ∨ i = 5 → (Sum.inl i : Fin 6 ⊕ Fin 6) ∉ Q := by
        intro i hi hiQ
        rcases hi with rfl | rfl <;>
          (rcases hincQ _ hiQ _ h0 (by simp) with ⟨_, ha⟩ | ⟨ha, _⟩
           · simp only [τ₀, eitherSideM, eitherSideN, Fin.ext_iff] at ha; norm_num at ha
           · simp only [σ₀, eitherSideN, Fin.ext_iff] at ha; norm_num at ha; linarith [ht.2])
      refine le_trans (Finset.card_le_card (s := Q ∩ B)
        (t := {Sum.inr 0, Sum.inr 1, Sum.inr 2}) (fun u hu => ?_)) (hcard3 _ _ _)
      rcases Finset.mem_inter.mp hu with ⟨huQ, huB⟩
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
      rcases huB with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hn45 _ (Or.inl rfl) huQ)
      · exact False.elim (hn45 _ (Or.inr rfl) huQ)
      · simp
      · simp
      · simp
    · by_cases ht3 : 3 ≤ t
      · have hn45 : ¬ ((Sum.inl 4 : Fin 6 ⊕ Fin 6) ∈ Q ∧ Sum.inl 5 ∈ Q) := by
          rintro ⟨h4, h5⟩
          rcases hincQ _ h4 _ h5 (by simp [Fin.ext_iff]) with ha | ha
          · simp only [WitnessHolds, eitherSideM, Fin.ext_iff] at ha; norm_num at ha; linarith
          · simp only [WitnessHolds, σ₀, eitherSideM, eitherSideN] at ha; norm_num at ha
        by_cases h4 : (Sum.inl 4 : Fin 6 ⊕ Fin 6) ∈ Q
        · refine le_trans (Finset.card_le_card (s := Q ∩ B)
            (t := {Sum.inl 4, Sum.inr 1, Sum.inr 2}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huB⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
          rcases huB with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (hn45 ⟨h4, huQ⟩) | simp
        · refine le_trans (Finset.card_le_card (s := Q ∩ B)
            (t := {Sum.inl 5, Sum.inr 1, Sum.inr 2}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huB⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
          rcases huB with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (h4 huQ) | simp
      · have hn12 : ¬ ((Sum.inr 1 : Fin 6 ⊕ Fin 6) ∈ Q ∧ Sum.inr 2 ∈ Q) := by
          rintro ⟨h1, h2⟩
          rcases hincQ _ h1 _ h2 (by simp [Fin.ext_iff]) with ha | ha
          · simp only [WitnessHolds, τ₀, eitherSideM, eitherSideN] at ha; norm_num at ha
          · simp only [WitnessHolds, eitherSideN, Fin.ext_iff] at ha; norm_num at ha; linarith
        by_cases h1 : (Sum.inr 1 : Fin 6 ⊕ Fin 6) ∈ Q
        · refine le_trans (Finset.card_le_card (s := Q ∩ B)
            (t := {Sum.inl 4, Sum.inl 5, Sum.inr 1}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huB⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
          rcases huB with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (hn12 ⟨h1, huQ⟩) | simp
        · refine le_trans (Finset.card_le_card (s := Q ∩ B)
            (t := {Sum.inl 4, Sum.inl 5, Sum.inr 2}) (fun u hu => ?_)) (hcard3 _ _ _)
          rcases Finset.mem_inter.mp hu with ⟨huQ, huB⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
          rcases huB with rfl | rfl | rfl | rfl | rfl <;>
            first | exact False.elim (h0 huQ) | exact False.elim (h1 huQ) | simp
  have hQsub : Q ⊆ (Q ∩ C) ∪ ((Q ∩ A) ∪ (Q ∩ B)) := fun u hu => by
    rcases Finset.mem_union.mp (hcov hu) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, h⟩)
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h⟩))
  have htot := le_trans (Finset.card_le_card hQsub)
    (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

/-- Strict refutation of symmetrized either-side lowest-leaf anchoring at `(n, m, k) = (6, 6, 7)`:
`eitherSideM` and `eitherSideN` are reduced `6`-leaf cophenetic matrices with strictly unique
globally lowest leaves `0` on which `d_I(T, S) = 8 < d_7(T, S) = 9`, whereas anchoring on EITHER
side (even under weak image anchoring) raises the distance to `10`:
`d_7^img(M, N, 0) = d_7^img(N, M, 0) = d_7^anch(M, N, 0) = d_7^anch(N, M, 0) =
d_7^both(M, N, 0, 0) = 10`. -/
theorem eitherSide_anchoring_strict_counterexample :
    ∃ (hM : IsReducedCophenetic eitherSideM) (hN : IsReducedCophenetic eitherSideN),
      let T := treeOfMatrix (Nat.le_add_left 1 5) eitherSideM hM.1
      let S := treeOfMatrix (Nat.le_add_left 1 5) eitherSideN hN.1
      IsStrictLowestLeaf eitherSideM 0 ∧
      IsStrictLowestLeaf eitherSideN 0 ∧
      interleavingDist T S = 8 ∧
      intrinsicDist T S 7 = 9 ∧
      imageAnchoredDist eitherSideM eitherSideN 7 0 = 10 ∧
      imageAnchoredDist eitherSideN eitherSideM 7 0 = 10 ∧
      anchoredDist eitherSideM eitherSideN 7 0 = 10 ∧
      anchoredDist eitherSideN eitherSideM 7 0 = 10 ∧
      twoSidedAnchoredDist eitherSideM eitherSideN 7 0 0 = 10 := by
  obtain ⟨hM, hN⟩ := eitherSide_reduced
  refine ⟨hM, hN, ?_⟩
  intro T S
  have hk : max 6 6 ≤ 7 := by omega
  have hsM : IsStrictLowestLeaf eitherSideM 0 := fun i hi => by
    have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp only [eitherSideM, ↓reduceIte, if_neg this]; change (0 : ℝ) < _; split_ifs <;> norm_num
  have hsN : IsStrictLowestLeaf eitherSideN 0 := fun j hj => by
    have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp only [eitherSideN, ↓reduceIte, if_neg this]; change (0 : ℝ) < _; split_ifs <;> norm_num
  let σ₀ : Fin 6 → Fin 6 := fun i => if i.1 < 3 then 3 else if i.1 = 3 then 5 else 0
  let τ₀ : Fin 6 → Fin 6 := fun j => if j.1 < 3 then 4 else if j.1 = 5 then 3 else 0
  have hcost0 : EndpointCostLe eitherSideM eitherSideN σ₀ τ₀ 8 := by
    refine ⟨by norm_num, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
    · rcases i with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first | omega |
        (rcases i' with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
          first | omega | norm_num [σ₀, eitherSideM, eitherSideN, Fin.ext_iff])
    · rcases j with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first | omega |
        (rcases j' with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
          first | omega | norm_num [τ₀, eitherSideM, eitherSideN, Fin.ext_iff])
    · have h1 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
      rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        (simp only [σ₀, τ₀, eitherSideM, Fin.ext_iff, h1]; norm_num)
    · have h1 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
      rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        (simp only [σ₀, τ₀, eitherSideN, Fin.ext_iff, h1]; norm_num)
  have hdI_eq : interleavingDist T S = 8 := by
    obtain ⟨σ, τ, heq, hmin⟩ :=
      (interleavingDist_eq_min_endpointCost (by omega) (by omega) _ _ hM.1 hN.1).2.2.1
    apply le_antisymm (le_trans (hmin σ₀ τ₀) (endpointCost_le_iff.mpr hcost0))
    rw [heq]
    by_contra hlt
    have hL := endpointCost_self eitherSideM eitherSideN σ τ
    obtain ⟨_, _, hsA, _, _, htB⟩ := eitherSide_block_sep hL (by linarith)
    have h3 : (τ 3).1 < 3 := htB 3 (Or.inl rfl)
    have h4 : (τ 4).1 < 3 := htB 4 (Or.inr rfl)
    by_cases h0 : τ 3 = 0 ∨ τ 4 = 0
    · have hall0 : τ 3 = 0 ∧ τ 4 = 0 := by
        rcases h0 with h0 | h0
        · refine ⟨h0, ?_⟩
          by_contra hne
          have hrev := hL.2.2.1 3 4; rw [h0] at hrev
          have hm18 : eitherSideM 0 (τ 4) = 18 := by
            unfold eitherSideM
            rw [if_neg (Ne.symm hne), if_pos (by simp; omega), if_neg (by simp; omega),
              if_pos (by left; rfl)]
          have hn8 : eitherSideN 3 4 = 8 := by simp [eitherSideN, Fin.ext_iff]
          linarith
        · refine ⟨?_, h0⟩
          by_contra hne
          have hrev := hL.2.2.1 3 4; rw [h0] at hrev
          have hm18 : eitherSideM (τ 3) 0 = 18 := by
            unfold eitherSideM
            rw [if_neg hne, if_pos (by simp; omega), if_neg (by simp; omega),
              if_pos (by right; rfl)]
          have hn8 : eitherSideN 3 4 = 8 := by simp [eitherSideN, Fin.ext_iff]
          linarith
      have hts1 : τ (σ 1) = 0 := by
        rcases hsA 1 (by simp) with h | h
        · rw [show σ 1 = 3 from Fin.ext h]; exact hall0.1
        · rw [show σ 1 = 4 from Fin.ext h]; exact hall0.2
      have hc1 := hL.2.2.2.1 1
      rw [hts1] at hc1; simp only [eitherSideM, Fin.ext_iff] at hc1; norm_num at hc1; linarith
    · by_cases hteq : τ 3 = τ 4
      · have hts0 : τ (σ 0) = τ 3 := by
          rcases hsA 0 (by simp) with h | h
          · rw [show σ 0 = 3 from Fin.ext h]
          · rw [show σ 0 = 4 from Fin.ext h, hteq]
        have hne0 : τ 3 ≠ 0 := fun h => h0 (Or.inl h)
        have hc0 := hL.2.2.2.1 0; rw [hts0] at hc0
        have hm18 : eitherSideM 0 (τ 3) = 18 := by
          unfold eitherSideM
          rw [if_neg (Ne.symm hne0), if_pos (by simp; omega), if_neg (by simp; omega),
            if_pos (by left; rfl)]
        have hm00 : eitherSideM 0 0 = 0 := by simp [eitherSideM]
        linarith
      · have hrev := hL.2.2.1 3 4
        have h30 : (τ 3).1 ≠ 0 := fun h => h0 (Or.inl (Fin.ext h))
        have h40 : (τ 4).1 ≠ 0 := fun h => h0 (Or.inr (Fin.ext h))
        have hm16 : eitherSideM (τ 3) (τ 4) = 16 := by
          unfold eitherSideM
          rw [if_neg hteq, if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have hn8 : eitherSideN 3 4 = 8 := by simp [eitherSideN, Fin.ext_iff]
        linarith
  have himgT_ge : 10 ≤ imageAnchoredDist eitherSideM eitherSideN 7 0 := eitherSide_imgT_ge
  have himgS_ge : 10 ≤ imageAnchoredDist eitherSideN eitherSideM 7 0 := eitherSide_imgS_ge
  have hboth_le := eitherSide_both_le hcost0
  have hd7_eq : intrinsicDist T S 7 = 9 := by
    obtain ⟨σ, τ, heq, hmin⟩ := intrinsicDist_eq_min_cap (by omega) (by omega) hk hM.1 hN.1
    apply le_antisymm
    · let σu : Fin 6 → Fin 6 := fun i =>
        if i.1 ≤ 1 then 3 else if i.1 = 2 then 4 else if i.1 = 3 then 5
        else if i.1 = 4 then 1 else 2
      let τu : Fin 6 → Fin 6 := fun j =>
        if j.1 ≤ 1 then 4 else if j.1 = 2 then 5 else if j.1 = 3 then 1
        else if j.1 = 4 then 2 else 3
      let P : Finset (Fin 6) := {1, 2, 3, 4, 5}
      have hPmut : ∀ i ∈ P, τu (σu i) = i := fun i hi => by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hPc : 6 + 6 - P.card ≤ 7 := by
        have : P.card = 5 := by
          dsimp only [P]
          repeat' (rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff])])
          rfl
        omega
      refine le_trans (hmin σu τu) ?_
      rw [cap_eq_cost_of_mutual hk hM.1 hN.1 P hPmut hPc]
      refine endpointCost_le_iff.mpr
        ⟨by norm_num, fun i i' => ?_, fun j j' => ?_, fun i => ?_, fun j => ?_⟩
      · rcases i with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first | omega |
          (rcases i' with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
            first | omega | norm_num [σu, eitherSideM, eitherSideN, Fin.ext_iff])
      · rcases j with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first | omega |
          (rcases j' with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
            first | omega | norm_num [τu, eitherSideM, eitherSideN, Fin.ext_iff])
      · have h1 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          (simp only [σu, τu, eitherSideM, Fin.ext_iff, h1]; norm_num)
      · have h1 : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          (simp only [σu, τu, eitherSideN, Fin.ext_iff, h1]; norm_num)
    · rw [heq]
      by_cases h0 : τ (σ 0) = 0
      · obtain ⟨_, _, _, _, hmini⟩ :=
          imageAnchoredDist_attained (by omega) eitherSideM eitherSideN 7 0
        exact le_trans (by linarith [himgT_ge] : (9 : ℝ) ≤ _) (hmini σ τ ⟨σ 0, h0⟩)
      · have hL := ((capacityThreshold_le_iff hk hM.1 hN.1).mp
          (le_rfl : capacityThreshold eitherSideM eitherSideN 7 σ τ ≤ _)).1
        generalize capacityThreshold eitherSideM eitherSideN 7 σ τ = L at hL ⊢
        have hc0 := hL.2.2.2.1 0
        have hm00 : eitherSideM 0 0 = 0 := by simp [eitherSideM]
        have hge18 : 18 ≤ eitherSideM 0 (τ (σ 0)) := by
          generalize τ (σ 0) = x at h0 ⊢
          unfold eitherSideM; rw [if_neg (Ne.symm h0)]
          by_cases c : x.1 < 4
          · rw [if_pos ⟨by simp, c⟩]
            by_cases c3 : x.1 = 3
            · rw [if_pos (Or.inr c3)]; norm_num
            · rw [if_neg (fun h => h.elim (by simp) c3), if_pos (by left; rfl)]
          · rw [if_neg (by omega), if_neg (by simp)]; norm_num
        linarith
  have hiaT := (intr_le_img_le_anch (by omega) (by omega) hk hM.1 hN.1 0).2
  have hiaS := (intr_le_img_le_anch (by omega) (by omega) hk hN.1 hM.1 0).2
  obtain ⟨σb, τb, hb1, hb2, hbeq, _⟩ :=
    twoSidedAnchoredDist_attained eitherSideM eitherSideN 7 0 0
  have habT : anchoredDist eitherSideM eitherSideN 7 0 ≤
      twoSidedAnchoredDist eitherSideM eitherSideN 7 0 0 := by
    obtain ⟨_, _, _, _, hm1⟩ := anchoredDist_attained (by omega) eitherSideM eitherSideN 7 0
    exact hbeq ▸ hm1 σb τb hb1
  have habS : anchoredDist eitherSideN eitherSideM 7 0 ≤
      twoSidedAnchoredDist eitherSideM eitherSideN 7 0 0 := by
    obtain ⟨_, _, _, _, hm1⟩ := anchoredDist_attained (by omega) eitherSideN eitherSideM 7 0
    rw [hbeq, ← capacityThreshold_symm hk hM.1 hN.1]; exact hm1 τb σb hb2
  exact ⟨hsM, hsN, hdI_eq, hd7_eq,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Arxiv261205838

end
