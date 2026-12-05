module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Arxiv261205838

def IsCophenetic {ι : Type} (H : ι → ι → ℝ) : Prop :=
  (∀ u v : ι, H u v = H v u) ∧
    (∀ u v : ι, max (H u u) (H v v) ≤ H u v) ∧ ∀ u v w : ι, H u v ≤ max (H u w) (H w v)

def IsReducedCophenetic {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  IsCophenetic M ∧ ∀ i i' : Fin n, i ≠ i' → max (M i i) (M i' i') < M i i'

def IsLowestLeaf {n : ℕ} (M : Fin n → Fin n → ℝ) (i₀ : Fin n) : Prop :=
  ∀ i : Fin n, M i₀ i₀ ≤ M i i

def IsStrictLowestLeaf {n : ℕ} (M : Fin n → Fin n → ℝ) (i₀ : Fin n) : Prop :=
  ∀ i : Fin n, i ≠ i₀ → M i₀ i₀ < M i i

def IsCanonicalCombAt {n : ℕ} (M : Fin n → Fin n → ℝ) (i₀ : Fin n) : Prop :=
  IsCophenetic M ∧ IsLowestLeaf M i₀ ∧
    ∀ i i' : Fin n, i ≠ i₀ → i' ≠ i₀ → i ≠ i' → M i i' = max (M i₀ i) (M i₀ i')

def IsStrictAntichain {ι : Type} (H : ι → ι → ℝ) (Q : Finset ι) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → max (H u u) (H v v) < H u v

def RayPoint {ι : Type} (H : ι → ι → ℝ) : Type :=
  {p : ι × ℝ // H p.1 p.1 ≤ p.2}

def raySetoid {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) : Setoid (RayPoint H) where
  r p q := p.1.2 = q.1.2 ∧ H p.1.1 q.1.1 ≤ p.1.2
  iseqv :=
    { refl := fun p => ⟨rfl, p.2⟩
      symm := fun {p q} h => ⟨h.1.symm, h.1 ▸ (hH.1 p.1.1 q.1.1 ▸ h.2)⟩
      trans := fun {p q r} hpq hqr => ⟨hpq.1.trans hqr.1,
          le_trans (hH.2.2 p.1.1 r.1.1 q.1.1) (max_le hpq.2 (hpq.1.symm ▸ hqr.2))⟩ }

abbrev rayPointTopology {ι : Type} (H : ι → ι → ℝ) : TopologicalSpace (RayPoint H) :=
  @instTopologicalSpaceSubtype (ι × ℝ) _
    (@instTopologicalSpaceProd ι ℝ ⊥ inferInstance)

def RayTree {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) : Type :=
  Quotient (raySetoid H hH)

abbrev rayTreeTopology {ι : Type} (H : ι → ι → ℝ) (hH : IsCophenetic H) :
    TopologicalSpace (RayTree H hH) :=
  @instTopologicalSpaceQuotient (RayPoint H) (raySetoid H hH) (rayPointTopology H)

def treeHeight {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} : RayTree H hH → ℝ :=
  Quotient.lift (fun p => p.1.2) (fun _ _ h => h.1)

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

def treeShift {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} (θ : ℝ) (hθ : 0 ≤ θ) :
    RayTree H hH → RayTree H hH :=
  Quotient.map (fun p => ⟨(p.1.1, p.1.2 + θ), le_add_of_le_of_nonneg p.2 hθ⟩)
    (fun _ _ h => ⟨congrArg (· + θ) h.1, le_add_of_le_of_nonneg h.2 hθ⟩)

def IsTreeLeaf {ι : Type} {H : ι → ι → ℝ} {hH : IsCophenetic H} (x : RayTree H hH) : Prop :=
  ∀ y : RayTree H hH, treeAnc y x → y = x

structure FiniteMergeTree where
  numLabels : ℕ
  pos : 1 ≤ numLabels
  mat : Fin numLabels → Fin numLabels → ℝ
  coph : IsCophenetic mat

def treeOfMatrix {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin n → ℝ) (hM : IsCophenetic M) :
    FiniteMergeTree :=
  ⟨n, hn, M, hM⟩

def HasAtMostLeaves (U : FiniteMergeTree) (k : ℕ) : Prop :=
  ∀ S : Finset (RayTree U.mat U.coph), (∀ x ∈ S, IsTreeLeaf x) → S.card ≤ k

def IsMergeTreeIso (T S : FiniteMergeTree) : Prop :=
  ∃ (φ : RayTree T.mat T.coph → RayTree S.mat S.coph)
    (ψ : RayTree S.mat S.coph → RayTree T.mat T.coph),
    @Continuous _ _ (rayTreeTopology T.mat T.coph) (rayTreeTopology S.mat S.coph) φ ∧
      @Continuous _ _ (rayTreeTopology S.mat S.coph) (rayTreeTopology T.mat T.coph) ψ ∧
      (∀ u u', treeAnc u u' ↔ treeAnc (φ u) (φ u')) ∧
      (∀ u, treeHeight (φ u) = treeHeight u) ∧
      (∀ u, ψ (φ u) = u) ∧
      ∀ v, φ (ψ v) = v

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

noncomputable def interleavingDist (T S : FiniteMergeTree) : ℝ :=
  sInf {ε : ℝ | IsInterleaving T S ε}

def IsUnitPartition (r : ℕ) (pts : Fin (r + 1) → ℝ) : Prop :=
  pts 0 = 0 ∧ pts (Fin.last r) = 1 ∧ Monotone pts

def variationSums (γ : ℝ → FiniteMergeTree) : Set ℝ :=
  {v : ℝ | ∃ (r : ℕ) (pts : Fin (r + 1) → ℝ), IsUnitPartition r pts ∧
    v = Finset.univ.sum (fun ν : Fin r => interleavingDist (γ (pts ν.castSucc)) (γ (pts ν.succ)))}

def IsRectifiableCapPath (T S : FiniteMergeTree) (k : ℕ) (γ : ℝ → FiniteMergeTree) : Prop :=
  γ 0 = T ∧ γ 1 = S ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasAtMostLeaves (γ s) k) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Set.Icc (0 : ℝ) 1, |s' - s| < δ →
        interleavingDist (γ s') (γ s) < ε) ∧
    BddAbove (variationSums γ)

noncomputable def pathLength (γ : ℝ → FiniteMergeTree) : ℝ :=
  sSup (variationSums γ)

noncomputable def intrinsicDist (T S : FiniteMergeTree) (k : ℕ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → FiniteMergeTree, IsRectifiableCapPath T S k γ ∧ L = pathLength γ}

def EndpointCostLe {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ i i' : Fin n, N (σ i) (σ i') - M i i' ≤ L) ∧
    (∀ j j' : Fin m, M (τ j) (τ j') - N j j' ≤ L) ∧
    (∀ i : Fin n, M i (τ (σ i)) - M i i ≤ 2 * L) ∧
    ∀ j : Fin m, N j (σ (τ j)) - N j j ≤ 2 * L

noncomputable def endpointCost {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) : ℝ :=
  sInf {L : ℝ | EndpointCostLe M N σ τ L}

def pairedLeft {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (τ : Fin m → Fin n) (L : ℝ) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ
  | Sum.inl i, Sum.inl i' => M i i'
  | Sum.inr j, Sum.inr j' => max (M (τ j) (τ j')) (max (N j j + L) (N j' j' + L))
  | Sum.inl i, Sum.inr j => max (M i (τ j)) (N j j + L)
  | Sum.inr j, Sum.inl i => max (M i (τ j)) (N j j + L)

def pairedRight {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (L : ℝ) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ
  | Sum.inl i, Sum.inl i' => max (N (σ i) (σ i')) (max (M i i + L) (M i' i' + L))
  | Sum.inr j, Sum.inr j' => N j j'
  | Sum.inl i, Sum.inr j => max (N (σ i) j) (M i i + L)
  | Sum.inr j, Sum.inl i => max (N (σ i) j) (M i i + L)

def maxPathMat {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L t : ℝ) (u v : Fin n ⊕ Fin m) : ℝ :=
  max (pairedLeft M N τ L u v - t) (pairedRight M N σ L u v - L + t)

noncomputable def capacityThreshold {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (σ : Fin n → Fin m) (τ : Fin m → Fin n) : ℝ :=
  sInf {L : ℝ | EndpointCostLe M N σ τ L ∧
    ∀ t ∈ Set.Icc (0 : ℝ) L, ∃ hC : IsCophenetic (maxPathMat M N σ τ L t),
      ∀ S : Finset (RayTree (maxPathMat M N σ τ L t) hC), (∀ x ∈ S, IsTreeLeaf x) → S.card ≤ k}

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

noncomputable def witnessAlpha {n m : ℕ} (M : Fin n → Fin n → ℝ) (τ : Fin m → Fin n)
    (w : Bool) (u v : Fin n ⊕ Fin m) : Option ℝ :=
  match w, u, v with
  | false, Sum.inl i, Sum.inl i' => some ((M i i' - max (M i i) (M i' i')) / 2)
  | false, Sum.inl i, Sum.inr j => some ((M i (τ j) - M i i) / 2)
  | false, Sum.inr j, Sum.inl i => some ((M i (τ j) - M i i) / 2)
  | _, _, _ => none

noncomputable def witnessBeta {n m : ℕ} (N : Fin m → Fin m → ℝ) (σ : Fin n → Fin m)
    (w : Bool) (u v : Fin n ⊕ Fin m) : Option ℝ :=
  match w, u, v with
  | true, Sum.inr j, Sum.inr j' => some ((N j j' - max (N j j) (N j' j')) / 2)
  | true, Sum.inl i, Sum.inr j => some ((N (σ i) j - N j j) / 2)
  | true, Sum.inr j, Sum.inl i => some ((N (σ i) j - N j j) / 2)
  | _, _, _ => none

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

noncomputable def optMin : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

noncomputable def optAdd : Option ℝ → Option ℝ → Option ℝ
  | some x, some y => some (x + y)
  | _, _ => none

noncomputable def finsetOptMin {α : Type} (s : Finset α) (f : α → Option ℝ) : Option ℝ :=
  let vals := @Finset.biUnion α ℝ (Classical.decEq ℝ) s
    (fun x => match f x with | some r => {r} | none => ∅)
  if h : vals.Nonempty then some (vals.min' h) else none

noncomputable def evalWitnessBounds (a b c : Option ℝ) : ℝ :=
  @ite ℝ
    ((match a with | some x => x ≤ 0 | none => False) ∨
      (match b with | some x => x ≤ 0 | none => False) ∨
      (match c with | some x => x ≤ 0 | none => False))
    (Classical.propDecidable _) 0
    (match optMin c (optAdd a b) with
    | some v => v
    | none => 0)

noncomputable def pairWitnessValue {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (Q : Finset (Fin n ⊕ Fin m))
    (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool) : ℝ :=
  let pairs := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)
  evalWitnessBounds
    (finsetOptMin pairs (fun p => witnessAlpha M τ (w p.1 p.2) p.1 p.2))
    (finsetOptMin pairs (fun p => witnessBeta N σ (w p.1 p.2) p.1 p.2))
    (finsetOptMin pairs (fun p => witnessKappa M N σ τ (w p.1 p.2) p.1 p.2))

noncomputable def witnessThreshold {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (σ : Fin n → Fin m) (τ : Fin m → Fin n) : ℝ :=
  sSup (insert (endpointCost M N σ τ)
    {v : ℝ | ∃ (Q : Finset (Fin n ⊕ Fin m)) (w : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Bool),
      Q.card = k + 1 ∧ (∀ u u', w u u' = w u' u) ∧ v = pairWitnessValue M N σ τ Q w})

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

noncomputable def anchoredDist {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (i₀ : Fin n) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    τ (σ i₀) = i₀ ∧ L = capacityThreshold M N k σ τ}

noncomputable def imageAnchoredDist {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (i₀ : Fin n) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    (∃ j : Fin m, τ j = i₀) ∧ L = capacityThreshold M N k σ τ}

noncomputable def twoSidedAnchoredDist {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (k : ℕ) (i₀ : Fin n) (j₀ : Fin m) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    τ (σ i₀) = i₀ ∧ σ (τ j₀) = j₀ ∧ L = capacityThreshold M N k σ τ}

noncomputable def directAnchoredInterleavingDist {n m : ℕ} (M : Fin n → Fin n → ℝ)
    (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m) : ℝ :=
  sInf {L : ℝ | ∃ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
    σ i₀ = j₀ ∧ τ j₀ = i₀ ∧ L = endpointCost M N σ τ}

noncomputable def fullRadiusSurgery {n m : ℕ} (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) (L : ℝ) (i₀ : Fin n) (j : Fin m) : Fin n :=
  @ite _ (N j (σ i₀) ≤ M i₀ i₀ + L) (Classical.propDecidable _) i₀ (τ j)

def redirectSource {n m : ℕ} (σ : Fin n → Fin m) (i₀ : Fin n) (j₁ : Fin m) (i : Fin n) : Fin m :=
  if i = i₀ then j₁ else σ i

noncomputable def adaptiveHalfRadiusTarget {n m : ℕ} (M : Fin n → Fin n → ℝ)
    (N : Fin m → Fin m → ℝ) (τ : Fin m → Fin n) (L : ℝ) (i₀ : Fin n) (j₁ j : Fin m) : Fin n :=
  @ite _ (j = j₁ ∨ (N j j₁ ≤ M i₀ i₀ + L / 2 ∧ M i₀ (τ j) = M i₀ (τ j₁)))
    (Classical.propDecidable _) i₀ (τ j)

def anchoringDistortionSet (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Set ℝ :=
  {r : ℝ | ∃ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
    IsLowestLeaf M i₀ ∧ 0 < intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k ∧
      r = anchoredDist M N k i₀ /
        intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k}

def strictAnchoringDistortionSet (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Set ℝ :=
  {r : ℝ | ∃ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
    (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
    IsStrictLowestLeaf M i₀ ∧ IsStrictLowestLeaf N j₀ ∧
      0 < intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k ∧
      r = anchoredDist M N k i₀ /
        intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k}

def minCounterexampleM (i i' : Fin 3) : ℝ :=
  if i = i' then 2 else if i.1 = 0 ∨ i'.1 = 0 then 6 else 5

def minCounterexampleN (j j' : Fin 2) : ℝ :=
  if j = j' then 0 else 3

def strictFamilyM (q : ℕ) (i i' : Fin 3) : ℝ :=
  if i = i' then
    if i.1 = 0 then 2 * (q : ℝ) else if i.1 = 1 then 2 * (q : ℝ) + 1 else 2 * (q : ℝ) + 2
  else if i.1 = 0 ∨ i'.1 = 0 then 6 * (q : ℝ) else 5 * (q : ℝ)

def strictFamilyN (q : ℕ) (j j' : Fin 2) : ℝ :=
  if j = j' then (if j.1 = 0 then 0 else 1) else 3 * (q : ℝ)

def surgerySharpM (i i' : Fin 2) : ℝ :=
  if i = i' then 2 else 6

def surgerySharpN (j j' : Fin 2) : ℝ :=
  if j = j' then 0 else 4

def eitherSideM (i i' : Fin 6) : ℝ :=
  if i = i' then
    if i.1 = 0 then 0 else if i.1 = 3 then 10 else 2
  else if i.1 < 4 ∧ i'.1 < 4 then
    if i.1 = 3 ∨ i'.1 = 3 then 40 else if i.1 = 0 ∨ i'.1 = 0 then 18 else 16
  else if 4 ≤ i.1 ∧ 4 ≤ i'.1 then 8
  else 100

def eitherSideN (j j' : Fin 6) : ℝ :=
  if j = j' then
    if j.1 = 0 then 0 else if j.1 = 5 then 10 else 2
  else if j.1 < 3 ∧ j'.1 < 3 then
    if j.1 = 0 ∨ j'.1 = 0 then 18 else 16
  else if 3 ≤ j.1 ∧ 3 ≤ j'.1 then
    if j.1 = 5 ∨ j'.1 = 5 then 40 else 8
  else 100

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
  sorry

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
  sorry

theorem capacityThreshold_eq_witnessThreshold {n m k : ℕ} (hk : max n m ≤ k)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    capacityThreshold M N k σ τ = witnessThreshold M N k σ τ ∧
      endpointCost M N σ τ ≤ capacityThreshold M N k σ τ ∧
      (∀ L : ℝ, capacityThreshold M N k σ τ ≤ L ↔
        (EndpointCostLe M N σ τ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ Q : Finset (Fin n ⊕ Fin m),
            IsStrictAntichain (maxPathMat M N σ τ L t) Q → Q.card ≤ k)) := by
  sorry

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
  sorry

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
  sorry

theorem capacityThreshold_le_two_mul_endpointCost {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ)
    (hM : IsCophenetic M) (hN : IsCophenetic N) :
    (∀ (σ : Fin n → Fin m) (τ : Fin m → Fin n),
      capacityThreshold M N k σ τ ≤ 2 * endpointCost M N σ τ) ∧
    intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ≤
      2 * interleavingDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) := by
  sorry

theorem anchoredDist_eq_of_canonicalComb {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hcomb : IsCanonicalCombAt M i₀) (hN : IsCophenetic N) :
    anchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hcomb.1) (treeOfMatrix hm N hN) k ∧
    imageAnchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hcomb.1) (treeOfMatrix hm N hN) k := by
  sorry

theorem anchoredDist_eq_of_two_leaves {n m k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀) :
    anchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k ∧
    imageAnchoredDist M N k i₀ =
      intrinsicDist (treeOfMatrix hn M hM) (treeOfMatrix hm N hN) k := by
  sorry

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
  sorry

theorem adaptive_surgery_three_halves_bound {n m k : ℕ} (hk : max n m ≤ k)
    (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀)
    (σ : Fin n → Fin m) (τ : Fin m → Fin n) :
    let L := capacityThreshold M N k σ τ
    ∃ j₁ : Fin m, N j₁ (σ i₀) ≤ M i₀ i₀ + L ∧ let σs := redirectSource σ i₀ j₁
      let τs := adaptiveHalfRadiusTarget M N τ L i₀ j₁
      τs (σs i₀) = i₀ ∧ capacityThreshold M N k σs τs ≤ (3 / 2 : ℝ) * L := by
  sorry

theorem anchoredDist_le_three_halves_intrinsicDist {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
    (hM : IsCophenetic M) (hN : IsCophenetic N) (hi₀ : IsLowestLeaf M i₀) :
    let T := treeOfMatrix hn M hM
    let S := treeOfMatrix hm N hN
    intrinsicDist T S k ≤ imageAnchoredDist M N k i₀ ∧
      imageAnchoredDist M N k i₀ ≤ anchoredDist M N k i₀ ∧
      anchoredDist M N k i₀ ≤ (3 / 2 : ℝ) * intrinsicDist T S k := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem lowest_leaf_anchoring_not_preserved :
    ¬ (∀ (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m), max n m ≤ k →
      ∀ (M : Fin n → Fin n → ℝ) (N : Fin m → Fin m → ℝ) (i₀ : Fin n)
        (hM : IsReducedCophenetic M) (hN : IsReducedCophenetic N),
        IsLowestLeaf M i₀ → anchoredDist M N k i₀ =
            intrinsicDist (treeOfMatrix hn M hM.1) (treeOfMatrix hm N hN.1) k) := by
  sorry

theorem sharp_anchoring_distortion_supremum {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : max n m ≤ k) :
    let target : ℝ := if n + m - 1 ≤ k ∨ n ≤ 2 then 1 else 3 / 2
    sSup (anchoringDistortionSet n m k hn hm) = target ∧
      sSup (strictAnchoringDistortionSet n m k hn hm) = target ∧
      (3 ≤ n → 2 ≤ m → m + 1 ≤ k → k ≤ n + m - 2 →
        (3 / 2 : ℝ) ∈ anchoringDistortionSet n m k hn hm) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Arxiv261205838

end
