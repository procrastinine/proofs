import Kpz.Experiment.GateCone
import Kpz.Experiment.ColourBasis

/-!
# Brickwork circuits of `fSim(θ,2θ)` gates (prop:fsim)

Qubits `0, …, 2c-1` (the manuscript's `1, …, 2c`), a fixed two-qubit gate `G`, and `t` cycles, each
consisting of a layer of `G` on the bonds `(i, i+1)` with `i` even (the manuscript's bonds
`(x, x+1)` with `x` odd) followed by a layer on the bonds with `i` odd: `brickwork c G t`.  Let `J`
be the two-measurement transfer of `Q_L = Σ_{i < c} σ^z_i / 2` in the trace state, with law
`twoLaw (brickwork c G t) (spinZ (leftSites c))`.

* `brickwork_fsim_law`: for `t ≤ c` the law of `J` is the same for `G = fSim(θ,2θ)` and for the
  `SU(2)`-invariant gate `G = e^{-iθP}`;
* `brickwork_fsim_mixture`: this law is a mixture of the uniform laws on `{-j, …, j}`;
* `brickwork_fsim_even`, `brickwork_fsim_antitone`: `P(J = m)` is even and non-increasing in `|m|`.

The proof follows the proof of prop:fsim, with the causal diamond replaced by the two cones of the halves
of the circuit: with `U = U₂ U₁` (each half consisting of `t` layers),
`τ(e^{zQ} U^* e^{-zQ} U) = τ((U₁ e^{zQ} U₁^*) (U₂^* e^{-zQ} U₂))`, and each factor is the same for
both gates by `Kpz.Experiment.cone_chain`.
-/
noncomputable section
open Matrix Finset NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Setting
open Kpz.Lax Kpz.Mixture

variable {n : ℕ}

/-! ### Two-qubit gates on a pair of sites -/

/-- The two-qubit gate `G` acting on the sites `i`, `j` of the chain. -/
def gateAt (i j : Fin n) (G : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ :=
  fun w w' => if ∀ k, k ≠ i → k ≠ j → w k = w' k then G ![w i, w j] ![w' i, w' j] else 0

lemma gateAt_add (i j : Fin n) (G G' : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) :
    gateAt i j (G + G') = gateAt i j G + gateAt i j G' := by
  ext w w'
  simp only [gateAt, Matrix.add_apply]
  split_ifs <;> simp

lemma gateAt_smul (i j : Fin n) (a : ℂ) (G : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) :
    gateAt i j (a • G) = a • gateAt i j G := by
  ext w w'
  simp only [gateAt, Matrix.smul_apply]
  split_ifs <;> simp

lemma gateAt_one {i j : Fin n} : gateAt i j (1 : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) = 1 := by
  ext w w'
  simp only [gateAt, Matrix.one_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [if_neg h]
    by_cases ha : ∀ k, k ≠ i → k ≠ j → w k = w' k
    · rw [if_pos ha, if_neg]
      intro hv
      apply h
      funext k
      by_cases hki : k = i
      · rw [hki]; simpa using congrFun hv 0
      · by_cases hkj : k = j
        · rw [hkj]; simpa using congrFun hv 1
        · exact ha k hki hkj
    · rw [if_neg ha]

lemma gateAt_Psw {i j : Fin n} (hij : i ≠ j) : gateAt i j (Psw (d := 2) (0 : Fin 2) 1) = Psw i j := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext w w'
  have e : ((∀ k, k ≠ i → k ≠ j → w k = w' k) ∧
      ![w' i, w' j] = ![w i, w j] ∘ Equiv.swap (0 : Fin 2) 1) ↔ w' = w ∘ Equiv.swap i j := by
    constructor
    · rintro ⟨ha, hv⟩
      funext k
      by_cases hki : k = i
      · rw [hki, Function.comp_apply, Equiv.swap_apply_left]
        simpa using congrFun hv 0
      · by_cases hkj : k = j
        · rw [hkj, Function.comp_apply, Equiv.swap_apply_right]
          simpa using congrFun hv 1
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact (ha k hki hkj).symm
    · rintro rfl
      refine ⟨fun k hki hkj => ?_, ?_⟩
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
      · funext a
        fin_cases a <;> simp
  rw [Psw_apply hij]
  simp only [gateAt]
  rw [Psw_apply h01]
  by_cases h : w' = w ∘ Equiv.swap i j
  · obtain ⟨h1, h2⟩ := e.2 h
    rw [if_pos h1, if_pos h2, if_pos h]
  · rw [if_neg h]
    by_cases h1 : ∀ k, k ≠ i → k ≠ j → w k = w' k
    · rw [if_pos h1, if_neg (fun h2 => h (e.1 ⟨h1, h2⟩))]
    · rw [if_neg h1]

lemma gateAt_diagonal_mul (i j : Fin n) (φ : Cfg 2 2 → ℂ) (X : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) :
    gateAt i j (diagonal φ * X) = diagonal (fun w : Cfg 2 n => φ ![w i, w j]) * gateAt i j X := by
  ext w w'
  simp only [gateAt, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- The gate `e^{-iθP}` placed on the sites `i`, `j`. -/
lemma gateAt_swapGate {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    gateAt i j (swapGate θ (0 : Fin 2) 1) = swapGate θ i j := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [swapGate_eq θ h01, swapGate_eq θ hij, gateAt_add, gateAt_smul, gateAt_smul, gateAt_smul,
    gateAt_one, gateAt_Psw hij]

/-- The diagonal of `r_θ`. -/
def phase (θ : ℝ) (a : Fin 2) : ℂ :=
  if a = 0 then Complex.exp (θ / 2 * Complex.I) else Complex.exp (-(θ / 2 * Complex.I))

lemma phaseGate_eq (θ : ℝ) : phaseGate θ = diagonal (phase θ) := rfl

lemma phase_unitary (θ : ℝ) : (diagonal (phase θ))ᴴ * diagonal (phase θ) = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  have key : ∀ x : ℝ, (starRingEnd ℂ) (Complex.exp (x * Complex.I)) * Complex.exp (x * Complex.I) = 1 := by
    intro x
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, neg_add_cancel, Complex.exp_zero]
  have h1 : (starRingEnd ℂ) (Complex.exp (θ / 2 * Complex.I)) * Complex.exp (θ / 2 * Complex.I) = 1 := by
    have := key (θ / 2)
    rwa [Complex.ofReal_div, Complex.ofReal_ofNat] at this
  have h2 : (starRingEnd ℂ) (Complex.exp (-(θ / 2 * Complex.I))) *
      Complex.exp (-(θ / 2 * Complex.I)) = 1 := by
    have := key (-(θ / 2))
    rwa [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul] at this
  simp only [phase, Pi.star_apply]
  split_ifs
  · exact h1
  · exact h2

lemma phase_star_unitary (θ : ℝ) :
    (diagonal (star (phase θ)))ᴴ * diagonal (star (phase θ)) = 1 := by
  have h := phase_unitary θ
  rw [diagonal_conjTranspose, diagonal_mul_diagonal] at h ⊢
  rw [← h]
  congr 1
  funext a
  simp [mul_comm]

/-- **prop:fsim, the gate on a bond**: `fSim(θ,2θ)` on the sites `i`, `j` is
`(r_θ)_i (r_θ)_j e^{-iθP_{ij}}`. -/
lemma gateAt_fsim {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    gateAt i j (fsim θ (2 * θ)) = tpS {i, j} (diagonal (phase θ)) * swapGate θ i j := by
  have hd : loc (0 : Fin 2) (phaseGate θ) * loc (1 : Fin 2) (phaseGate θ) =
      diagonal fun v : Cfg 2 2 => phase θ (v 0) * phase θ (v 1) := by
    rw [phaseGate_eq, loc_diagonal, loc_diagonal, diagonal_mul_diagonal]
  have hs : exp (θ • ((-Complex.I) • Psw (d := 2) (0 : Fin 2) 1)) = swapGate θ (0 : Fin 2) 1 := rfl
  rw [fsim_eq, hd, hs, gateAt_diagonal_mul, gateAt_swapGate hij, tpS_diagonal]
  congr 2
  funext w
  rw [Finset.prod_pair hij]
  simp

/-! ### Layers -/

/-- The gate `G` on the bond `(i, i+1)` (the identity if `i + 1` is not a site). -/
def bondGate (n : ℕ) (G : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) (i : ℕ) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ :=
  if h : i + 1 < n then gateAt ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ G else 1

/-- The bonds `(i, i+1)` of the chain with `i ≡ p mod 2`, in increasing order. -/
def layerBonds (n p : ℕ) : List ℕ := (List.range (n - 1)).filter fun i => i % 2 = p

/-- A layer of the gate `G` on all bonds `(i, i+1)` with `i ≡ p mod 2`. -/
def layer (n : ℕ) (G : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) (p : ℕ) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ :=
  ((layerBonds n p).map (bondGate n G)).prod

/-- The brickwork circuit of `t` cycles on `2c` qubits (prop:fsim): each cycle is a layer on the
bonds `(i, i+1)` with `i` even followed by a layer on the bonds with `i` odd. -/
def brickwork (c : ℕ) (G : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) (t : ℕ) :
    Matrix (Cfg 2 (2 * c)) (Cfg 2 (2 * c)) ℂ :=
  (layer (2 * c) G 1 * layer (2 * c) G 0) ^ t

lemma mem_layerBonds {n p i : ℕ} : i ∈ layerBonds n p ↔ i + 1 < n ∧ i % 2 = p := by
  simp only [layerBonds, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

lemma layerBonds_pairwise (n p : ℕ) :
    (layerBonds n p).Pairwise fun a b => a + 1 < b ∨ b + 1 < a := by
  have h1 : (layerBonds n p).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) h1
  have := (mem_layerBonds.1 ha).2
  have := (mem_layerBonds.1 hb).2
  left; omega

/-- The sites covered by the bonds `(i, i+1)`, `i ∈ bs`. -/
def coverSet (n : ℕ) (bs : List ℕ) : Finset (Fin n) :=
  univ.filter fun s => ∃ i ∈ bs, i + 1 < n ∧ (s.val = i ∨ s.val = i + 1)

lemma mem_coverSet {bs : List ℕ} {s : Fin n} :
    s ∈ coverSet n bs ↔ ∃ i ∈ bs, i + 1 < n ∧ (s.val = i ∨ s.val = i + 1) := by
  simp [coverSet]

lemma tpS_empty (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (tpS (∅ : Finset (Fin n)) g : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) = 1 := by
  unfold tpS
  simp only [Finset.notMem_empty, if_false]
  exact tpv_one

lemma tpS_mul_of_disjoint {A B : Finset (Fin n)} (h : Disjoint A B)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (tpS A g * tpS B g : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) = tpS (A ∪ B) g := by
  unfold tpS
  rw [tpv_mul]
  refine congrArg tpv (funext fun k => ?_)
  by_cases hA : k ∈ A
  · have hB : k ∉ B := Finset.disjoint_left.1 h hA
    simp [hA, hB]
  · by_cases hB : k ∈ B
    · simp [hA, hB]
    · simp [hA, hB]

lemma bondGate_swapGate (n : ℕ) (θ : ℝ) (i : ℕ) :
    bondGate n (swapGate θ (0 : Fin 2) 1) i = bondSwap n θ i := by
  unfold bondGate bondSwap
  split_ifs with h
  · exact gateAt_swapGate (bond_ne h) θ
  · rfl

lemma layer_swapGate (n : ℕ) (θ : ℝ) (p : ℕ) :
    layer n (swapGate θ (0 : Fin 2) 1) p = swapLayer n θ (layerBonds n p) := by
  unfold layer swapLayer
  congr 1
  exact List.map_congr_left fun i _ => bondGate_swapGate n θ i

/-- A layer of `fSim(θ,2θ)` gates on disjoint bonds is the layer of gates `e^{-iθP}` times the
diagonal operator `⊗ r_θ` over the covered sites (proof of prop:fsim). -/
lemma fsim_layer_eq (θ : ℝ) : ∀ bs : List ℕ, bs.Pairwise (fun a b => a + 1 < b ∨ b + 1 < a) →
    (bs.map (bondGate n (fsim θ (2 * θ)))).prod =
      tpS (coverSet n bs) (diagonal (phase θ)) * swapLayer n θ bs
  | [], _ => by
    have : coverSet n [] = ∅ := by ext s; simp [mem_coverSet]
    rw [this, tpS_empty, swapLayer, List.map_nil, List.prod_nil, List.map_nil, List.prod_nil,
      Matrix.one_mul]
  | i :: bs, hpw => by
    have hpw' := List.pairwise_cons.1 hpw
    have esw : swapLayer n θ (i :: bs) = bondSwap n θ i * swapLayer n θ bs := by
      simp [swapLayer]
    rw [List.map_cons, List.prod_cons, fsim_layer_eq θ bs hpw'.2, esw]
    by_cases h : i + 1 < n
    · have hcov : coverSet n (i :: bs) =
          {(⟨i, Nat.lt_of_succ_lt h⟩ : Fin n), ⟨i + 1, h⟩} ∪ coverSet n bs := by
        ext s
        simp only [mem_coverSet, List.mem_cons, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨i', hi' | hi', h', hs⟩
          · subst hi'; exact Or.inl hs
          · exact Or.inr ⟨i', hi', h', hs⟩
        · rintro (hs | ⟨i', hi', h', hs⟩)
          · exact ⟨i, Or.inl rfl, h, hs⟩
          · exact ⟨i', Or.inr hi', h', hs⟩
      have hnot1 : (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∉ coverSet n bs := by
        rw [mem_coverSet]
        rintro ⟨i', hi', _, hs⟩
        have := hpw'.1 i' hi'
        simp only at hs
        omega
      have hnot2 : (⟨i + 1, h⟩ : Fin n) ∉ coverSet n bs := by
        rw [mem_coverSet]
        rintro ⟨i', hi', _, hs⟩
        have := hpw'.1 i' hi'
        simp only at hs
        omega
      have hdisj : Disjoint ({(⟨i, Nat.lt_of_succ_lt h⟩ : Fin n), ⟨i + 1, h⟩} : Finset (Fin n))
          (coverSet n bs) := by
        rw [Finset.disjoint_left]
        intro s hs
        rw [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hnot1
        · exact hnot2
      have hcomm : Commute (swapGate θ (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ⟨i + 1, h⟩)
          (tpS (coverSet n bs) (diagonal (phase θ))) :=
        commute_swapGate (tpS_commute_Psw (bond_ne h) _ _
          ⟨fun h' => absurd h' hnot1, fun h' => absurd h' hnot2⟩) θ
      rw [bondGate, dif_pos h, gateAt_fsim (bond_ne h), bondSwap, dif_pos h, hcov,
        ← tpS_mul_of_disjoint hdisj]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (swapGate θ _ _), hcomm.eq, Matrix.mul_assoc]
    · have hcov : coverSet n (i :: bs) = coverSet n bs := by
        ext s
        simp only [mem_coverSet, List.mem_cons]
        constructor
        · rintro ⟨i', hi' | hi', h', hs⟩
          · subst hi'; exact absurd h' h
          · exact ⟨i', hi', h', hs⟩
        · rintro ⟨i', hi', h', hs⟩
          exact ⟨i', Or.inr hi', h', hs⟩
      rw [bondGate, dif_neg h, bondSwap, dif_neg h, hcov, Matrix.one_mul, Matrix.one_mul]

lemma layer_fsim (n : ℕ) (θ : ℝ) (p : ℕ) :
    layer n (fsim θ (2 * θ)) p =
      tpS (coverSet n (layerBonds n p)) (diagonal (phase θ)) * swapLayer n θ (layerBonds n p) :=
  fsim_layer_eq θ _ (layerBonds_pairwise n p)

lemma bondSwap_conjTranspose (n : ℕ) (θ : ℝ) (i : ℕ) :
    (bondSwap n θ i)ᴴ = bondSwap n (-θ) i := by
  unfold bondSwap
  split_ifs with h
  · exact swapGate_conjTranspose θ (bond_ne h)
  · exact conjTranspose_one

lemma swapLayer_conjTranspose (n : ℕ) (θ : ℝ) (bs : List ℕ) :
    (swapLayer n θ bs)ᴴ = swapLayer n (-θ) bs.reverse := by
  induction bs with
  | nil => simp [swapLayer]
  | cons i bs ih =>
    have e : swapLayer n θ (i :: bs) = bondSwap n θ i * swapLayer n θ bs := by
      simp [swapLayer]
    have e' : swapLayer n (-θ) (i :: bs).reverse = swapLayer n (-θ) bs.reverse * bondSwap n (-θ) i := by
      simp [swapLayer]
    rw [e, e', conjTranspose_mul, ih, bondSwap_conjTranspose]

/-- `⊗_{k ∈ T} g` commutes with a layer of gates on bonds inside `T`. -/
lemma tpS_commute_swapLayer (T : Finset (Fin n)) (g : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ)
    (bs : List ℕ) (h : ∀ i ∈ bs, ∀ hi : i + 1 < n,
      (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ∈ T ∧ (⟨i + 1, hi⟩ : Fin n) ∈ T) :
    Commute (tpS T g) (swapLayer n θ bs) := by
  unfold swapLayer
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  unfold bondSwap
  split_ifs with hb
  · obtain ⟨h1, h2⟩ := h i hi hb
    exact (commute_swapGate (tpS_commute_Psw (bond_ne hb) T g ⟨fun _ => h2, fun _ => h1⟩) θ).symm
  · exact Commute.one_right _

lemma coverSet_layer_mem {p i : ℕ} (hi : i ∈ layerBonds n p) (h : i + 1 < n) :
    (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∈ coverSet n (layerBonds n p) ∧
      (⟨i + 1, h⟩ : Fin n) ∈ coverSet n (layerBonds n p) :=
  ⟨mem_coverSet.2 ⟨i, hi, h, Or.inl rfl⟩, mem_coverSet.2 ⟨i, hi, h, Or.inr rfl⟩⟩

/-! ### The layers of the brickwork and the cone -/

section Brick
variable {c : ℕ}

lemma cone_subset_cover {k p : ℕ} (hk : k + 1 ≤ c) (hp : p < 2) :
    (cone c k : Finset (Fin (2 * c))) ⊆ coverSet (2 * c) (layerBonds (2 * c) p) := by
  intro s hs
  rw [mem_cone] at hs
  rw [mem_coverSet]
  have hs2 := s.isLt
  by_cases hpar : s.val % 2 = p
  · exact ⟨s.val, mem_layerBonds.2 ⟨by omega, hpar⟩, by omega, Or.inl rfl⟩
  · exact ⟨s.val - 1, mem_layerBonds.2 ⟨by omega, by omega⟩, by omega, Or.inr (by omega)⟩

lemma cone_mono (c k : ℕ) : (cone c k : Finset (Fin n)) ⊆ cone c (k + 1) := by
  intro s hs
  rw [mem_cone] at hs ⊢
  omega

lemma bond_cone_cases (c k i : ℕ) (h : i + 1 < n) :
    ((⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∈ cone c (k + 1) ∧ (⟨i + 1, h⟩ : Fin n) ∈ cone c (k + 1)) ∨
    ((⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∉ cone c k ∧ (⟨i + 1, h⟩ : Fin n) ∉ cone c k ∧
      i + 1 ≠ c) := by
  simp only [mem_cone]
  omega

/-- A layer of `fSim(θ,2θ)` gates and the layer of gates `e^{-iθP}` are paired on `cone c k`. -/
lemma layerPair_top {k p : ℕ} (hk : k + 1 ≤ c) (hp : p < 2) (θ : ℝ) :
    LayerPair (n := 2 * c) c k (layer (2 * c) (fsim θ (2 * θ)) p)
      (layer (2 * c) (swapGate θ (0 : Fin 2) 1) p) := by
  intro Y hY
  rw [layer_fsim, layer_swapGate]
  refine ⟨conjBy_diag_mul hY (cone_subset_cover hk hp) (phase_unitary θ) _, ?_⟩
  exact coneInv_layer θ (cone c (k + 1)) _ (layerBonds_pairwise _ p) (cone c k) Y hY
    (cone_mono c k) fun i _ h => bond_cone_cases c k i h

/-- The same for the adjoint layers. -/
lemma layerPair_bottom {k p : ℕ} (hk : k + 1 ≤ c) (hp : p < 2) (θ : ℝ) :
    LayerPair (n := 2 * c) c k (layer (2 * c) (fsim θ (2 * θ)) p)ᴴ
      (layer (2 * c) (swapGate θ (0 : Fin 2) 1) p)ᴴ := by
  intro Y hY
  have hcomm := tpS_commute_swapLayer (coverSet (2 * c) (layerBonds (2 * c) p))
    (diagonal (phase θ)) θ (layerBonds (2 * c) p) fun i hi h => coverSet_layer_mem hi h
  rw [layer_fsim, layer_swapGate, hcomm.eq, conjTranspose_mul, tpS_conjTranspose,
    diagonal_conjTranspose, swapLayer_conjTranspose]
  refine ⟨conjBy_diag_mul hY (cone_subset_cover hk hp) (phase_star_unitary θ) _, ?_⟩
  refine coneInv_layer (-θ) (cone c (k + 1)) _ ?_ (cone c k) Y hY (cone_mono c k)
    fun i _ h => bond_cone_cases c k i h
  rw [List.pairwise_reverse]
  exact (layerBonds_pairwise _ p).imp fun h => h.symm

lemma brickwork_eq_descProd (G : Matrix (Cfg 2 2) (Cfg 2 2) ℂ) (t : ℕ) :
    brickwork c G t = descProd (fun m => layer (2 * c) G (m % 2)) (2 * t) := by
  induction t with
  | zero => simp [brickwork, descProd]
  | succ t ih =>
    have e : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
    rw [e, descProd, descProd, ← ih, brickwork, brickwork, pow_succ', Matrix.mul_assoc]
    have h1 : (2 * t + 1) % 2 = 1 := by omega
    have h0 : (2 * t) % 2 = 0 := by omega
    rw [h1, h0]

end Brick

/-! ### The characteristic function of the transfer for a product of two circuits -/

section Split
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_split (D D' U₂ U₁ : Matrix ι ι ℂ) :
    trace (D * (U₂ * U₁)ᴴ * D' * (U₂ * U₁)) = trace ((U₂ᴴ * D' * U₂) * (U₁ * D * U₁ᴴ)) := by
  rw [conjTranspose_mul]
  have e : D * (U₁ᴴ * U₂ᴴ) * D' * (U₂ * U₁) = (D * U₁ᴴ) * (U₂ᴴ * D' * U₂ * U₁) := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Split

/-! ### prop:fsim -/

lemma descProd_split (a : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) (t : ℕ) :
    descProd a (2 * t) = ascProd (fun m => a (t + (t - 1 - m))) t *
      (ascProd (fun m => (a m)ᴴ) t)ᴴ := by
  have e2 : 2 * t = t + t := two_mul t
  rw [e2, descProd_add, descProd_eq_ascProd, ← descProd_conjTranspose, conjTranspose_conjTranspose]

section Law
variable {c t : ℕ}

lemma brickwork_conj_top (ht : t ≤ c) (θ : ℝ) (Y : Matrix (Cfg 2 (2 * c)) (Cfg 2 (2 * c)) ℂ)
    (hY : ConeInv c (∅ : Finset (Fin (2 * c))) Y) :
    conjBy Y (ascProd (fun m => layer (2 * c) (fsim θ (2 * θ)) ((t + (t - 1 - m)) % 2)) t) =
      conjBy Y (ascProd
        (fun m => layer (2 * c) (swapGate θ (0 : Fin 2) 1) ((t + (t - 1 - m)) % 2)) t) :=
  (cone_chain _ _ t (fun m hm => layerPair_top (by omega) (Nat.mod_lt _ (by norm_num)) θ) Y hY).1

lemma brickwork_conj_bottom (ht : t ≤ c) (θ : ℝ) (Y : Matrix (Cfg 2 (2 * c)) (Cfg 2 (2 * c)) ℂ)
    (hY : ConeInv c (∅ : Finset (Fin (2 * c))) Y) :
    conjBy Y (ascProd (fun m => (layer (2 * c) (fsim θ (2 * θ)) (m % 2))ᴴ) t) =
      conjBy Y (ascProd (fun m => (layer (2 * c) (swapGate θ (0 : Fin 2) 1) (m % 2))ᴴ) t) :=
  (cone_chain _ _ t (fun m hm => layerPair_bottom (by omega) (Nat.mod_lt _ (by norm_num)) θ)
    Y hY).1

/-- The moment generating functions of the transfer agree (proof of prop:fsim). -/
lemma brickwork_trace (ht : t ≤ c) (θ : ℝ) (z : ℂ) :
    trace ((diagonal fun w => Complex.exp (z * spinZ (leftSites c) w)) *
        (brickwork c (fsim θ (2 * θ)) t)ᴴ *
        (diagonal fun w => Complex.exp (-(z * spinZ (leftSites c) w))) *
        brickwork c (fsim θ (2 * θ)) t) =
      trace ((diagonal fun w => Complex.exp (z * spinZ (leftSites c) w)) *
        (brickwork c (swapGate θ (0 : Fin 2) 1) t)ᴴ *
        (diagonal fun w => Complex.exp (-(z * spinZ (leftSites c) w))) *
        brickwork c (swapGate θ (0 : Fin 2) 1) t) := by
  have h2 := brickwork_conj_top ht θ _ (coneInv_base c fun r : ℝ => Complex.exp (-(z * r)))
  have h1 := brickwork_conj_bottom ht θ _ (coneInv_base c fun r : ℝ => Complex.exp (z * r))
  unfold conjBy at h1 h2
  rw [brickwork_eq_descProd, brickwork_eq_descProd, descProd_split, descProd_split, trace_split,
    trace_split, conjTranspose_conjTranspose, conjTranspose_conjTranspose, h2, h1]

/-- **prop:fsim**.  On `2c` qubits and for `t ≤ c` cycles, the two-measurement
transfer of `Q_L = Σ_{i < c} σ^z_i / 2` through the central bond, in the trace state, has the same
law for the brickwork circuit of `fSim(θ,2θ)` gates and for the brickwork circuit of the
`SU(2)`-invariant gates `e^{-iθP}`. -/
theorem brickwork_fsim_law (ht : t ≤ c) (θ : ℝ) :
    twoLaw (brickwork c (fsim θ (2 * θ)) t) (spinZ (leftSites c)) =
      twoLaw (brickwork c (swapGate θ (0 : Fin 2) 1) t) (spinZ (leftSites c)) := by
  apply Measure.ext_of_charFun
  funext u
  have hz : ∀ j : ℝ, Complex.exp ((u : ℂ) * j * Complex.I) =
      Complex.exp (((u : ℂ) * Complex.I) * j) := fun j => by congr 1; ring
  rw [charFun_apply_real, charFun_apply_real]
  simp_rw [hz]
  rw [twoLaw_cexp, twoLaw_cexp, brickwork_trace ht]

end Law

/-! ### Consequences of the `SU(2)` invariance -/

lemma su2_one : SU2Invariant (1 : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) := fun g _ _ => by
  rw [Matrix.mul_one, Matrix.one_mul]

lemma su2_mul {U V : Matrix (Cfg 2 n) (Cfg 2 n) ℂ} (hU : SU2Invariant U) (hV : SU2Invariant V) :
    SU2Invariant (U * V) := fun g hg hd => by
  rw [← Matrix.mul_assoc, hU g hg hd, Matrix.mul_assoc, hV g hg hd, Matrix.mul_assoc]

lemma su2_list_prod : ∀ l : List (Matrix (Cfg 2 n) (Cfg 2 n) ℂ), (∀ x ∈ l, SU2Invariant x) →
    SU2Invariant l.prod
  | [], _ => by rw [List.prod_nil]; exact su2_one
  | x :: l, h => by
    rw [List.prod_cons]
    exact su2_mul (h x List.mem_cons_self) (su2_list_prod l fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma su2_pow {U : Matrix (Cfg 2 n) (Cfg 2 n) ℂ} (hU : SU2Invariant U) (t : ℕ) :
    SU2Invariant (U ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact su2_one
  | succ t ih => rw [pow_succ]; exact su2_mul ih hU

lemma su2_swapGate (θ : ℝ) (i j : Fin n) : SU2Invariant (swapGate θ i j) := fun g hg _ => by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  have h := conj_tp_Psw (r := n) hg i j
  have hc : Commute (Psw i j) (tp g : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) := by
    rw [commute_iff_eq]
    calc Psw i j * tp g = tp g * Psw i j * tp gᴴ * tp g := by rw [h]
      _ = tp g * Psw i j := by rw [Matrix.mul_assoc, tp_mul, hg', tp_one, Matrix.mul_one]
  exact ((commute_swapGate hc θ).eq).symm

lemma su2_bondSwap (n : ℕ) (θ : ℝ) (i : ℕ) : SU2Invariant (bondSwap n θ i) := by
  unfold bondSwap
  split_ifs
  · exact su2_swapGate θ _ _
  · exact su2_one

lemma su2_brickwork (c : ℕ) (θ : ℝ) (t : ℕ) :
    SU2Invariant (brickwork c (swapGate θ (0 : Fin 2) 1) t) := by
  unfold brickwork
  refine su2_pow (su2_mul ?_ ?_) t <;>
  · rw [layer_swapGate]
    refine su2_list_prod _ fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact su2_bondSwap _ θ i

lemma unitary_bondSwap (n : ℕ) (θ : ℝ) (i : ℕ) :
    bondSwap n θ i ∈ unitary (Matrix (Cfg 2 n) (Cfg 2 n) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, bondSwap_conjTranspose]
  unfold bondSwap
  split_ifs with h
  · refine ⟨swapGate_mul_neg θ _ _, ?_⟩
    have := swapGate_mul_neg (-θ) (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ⟨i + 1, h⟩
    rwa [neg_neg] at this
  · exact ⟨Matrix.one_mul 1, Matrix.one_mul 1⟩

lemma unitary_brickwork (c : ℕ) (θ : ℝ) (t : ℕ) :
    (brickwork c (swapGate θ (0 : Fin 2) 1) t)ᴴ * brickwork c (swapGate θ (0 : Fin 2) 1) t = 1 := by
  have hl : ∀ p, layer (2 * c) (swapGate θ (0 : Fin 2) 1) p ∈
      unitary (Matrix (Cfg 2 (2 * c)) (Cfg 2 (2 * c)) ℂ) := by
    intro p
    rw [layer_swapGate]
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact unitary_bondSwap _ θ i
  have hb : brickwork c (swapGate θ (0 : Fin 2) 1) t ∈
      unitary (Matrix (Cfg 2 (2 * c)) (Cfg 2 (2 * c)) ℂ) :=
    Submonoid.pow_mem _ (Submonoid.mul_mem _ (hl 1) (hl 0)) t
  exact Unitary.star_mul_self_of_mem hb

lemma card_leftSites (c : ℕ) : (leftSites c : Finset (Fin (2 * c))).card = c := by
  unfold leftSites
  rw [Fin.card_filter_val_lt]
  omega

/-- **prop:fsim, mixture**: for `t ≤ c` the transfer of the `fSim(θ,2θ)` brickwork
circuit is a mixture of the uniform laws on `{-j, …, j}`, `0 ≤ j ≤ c`. -/
theorem brickwork_fsim_mixture {c t : ℕ} (ht : t ≤ c) (θ : ℝ) :
    ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j ∈ range (c + 1), w j = 1 ∧
      twoLaw (brickwork c (fsim θ (2 * θ)) t) (spinZ (leftSites c)) =
        ∑ j ∈ range (c + 1), ENNReal.ofReal (w j) • uniformInt j := by
  obtain ⟨w, hw0, hw1, hw⟩ := mixture_two (unitary_brickwork c θ t) (su2_brickwork c θ t)
    (leftSites c)
  rw [card_leftSites] at hw1 hw
  exact ⟨w, hw0, hw1, by rw [brickwork_fsim_law ht, hw]⟩

/-- **prop:fsim, symmetry**: for `t ≤ c` the law of the transfer of the `fSim(θ,2θ)`
brickwork circuit is symmetric. -/
theorem brickwork_fsim_even {c t : ℕ} (ht : t ≤ c) (θ : ℝ) (s : ℝ) :
    (twoLaw (brickwork c (fsim θ (2 * θ)) t) (spinZ (leftSites c))).real {-s} =
      (twoLaw (brickwork c (fsim θ (2 * θ)) t) (spinZ (leftSites c))).real {s} := by
  rw [brickwork_fsim_law ht]
  exact transfer_pmf_even (su2_brickwork c θ t) _ s

/-- For `t ≤ c`, `P(J = m)` is non-increasing in `|m|` for the `fSim(θ,2θ)` brickwork circuit. -/
theorem brickwork_fsim_antitone {c t : ℕ} (ht : t ≤ c) (θ : ℝ) {m k : ℤ} (h : |m| ≤ |k|) :
    (twoLaw (brickwork c (fsim θ (2 * θ)) t) (spinZ (leftSites c))).real {(k : ℝ)} ≤
      (twoLaw (brickwork c (fsim θ (2 * θ)) t) (spinZ (leftSites c))).real {(m : ℝ)} := by
  rw [brickwork_fsim_law ht]
  exact transfer_pmf_antitone (su2_brickwork c θ t) _ h

end Kpz.Experiment
