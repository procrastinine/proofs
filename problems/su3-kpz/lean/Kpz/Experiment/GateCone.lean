import Kpz.Mixture.SpinHalfLaw
import Kpz.Setting.SwapBond

/-!
# Causal cones of layered circuits of partial-swap gates

Tools for the proof of prop:fsim.  For a chain of `n` qubits with a cut between the
sites `c - 1` and `c` (counted from `0`), let `D` be a function of the left charge
`Q_L = Σ_{i < c} σ^z_i / 2` and let `Y = U^* D U` for a circuit `U` of gates `e^{-iθP}` on bonds.
The manuscript shows that only the gates in the backward cone of the cut matter and that, inside the
cone, the diagonal factors `r_θ ⊗ r_θ` of the gates `fSim(θ,2θ) = (r_θ ⊗ r_θ) e^{-iθP}` can be moved
out.  Here the same facts are organised as an invariant `ConeInv c S Y` of the operator `Y` and a
set `S` of sites containing the cone:

* `Y` commutes with `⊗_{i ∈ T} g` for every diagonal `g` and every `T ⊇ S`;
* `Y` commutes with the swap of every bond that is disjoint from `S` and is not the cut bond.

The invariant holds for `Y = D`, `S = ∅` (`coneInv_base`); conjugation by a layer of gates
`e^{-iθP}` on disjoint bonds maps the invariant for the interval `cone c k = [c-k, c+k-1]` to the
invariant for `cone c (k+1)` (`coneInv_layer`); and a diagonal factor `⊗_{i ∈ T} g` with
`T ⊇ S` in front of a layer does not change `Y` (`conjBy_diag_mul`).  `cone_chain` iterates this
over the layers.
-/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Setting
open Kpz.Lax Kpz.Mixture

variable {n : ℕ}

/-! ### Swaps as permutation matrices -/

lemma Psw_mul_apply {i j : Fin n} (hij : i ≠ j) (M : Matrix (Cfg 2 n) (Cfg 2 n) ℂ)
    (w w' : Cfg 2 n) :
    (Psw i j * M : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) w w' = M (w ∘ Equiv.swap i j) w' := by
  rw [Matrix.mul_apply]
  simp only [Psw_apply hij, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

lemma mul_Psw_apply {i j : Fin n} (hij : i ≠ j) (M : Matrix (Cfg 2 n) (Cfg 2 n) ℂ)
    (w w' : Cfg 2 n) :
    (M * Psw i j : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) w w' = M w (w' ∘ Equiv.swap i j) := by
  rw [Matrix.mul_apply]
  have e : ∀ v : Cfg 2 n, (w' = v ∘ Equiv.swap i j) ↔ (v = w' ∘ Equiv.swap i j) := by
    intro v
    constructor
    · rintro rfl; funext k; simp
    · rintro rfl; funext k; simp
  simp only [Psw_apply hij, e, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- A matrix invariant under the simultaneous exchange of two sites in both indices commutes with
the swap of these sites. -/
lemma Psw_commute_of_invariant {i j : Fin n} (hij : i ≠ j) (M : Matrix (Cfg 2 n) (Cfg 2 n) ℂ)
    (h : ∀ w w', M (w ∘ Equiv.swap i j) (w' ∘ Equiv.swap i j) = M w w') :
    Commute (Psw i j) M := by
  rw [commute_iff_eq]
  ext w w'
  rw [Psw_mul_apply hij, mul_Psw_apply hij, ← h w (w' ∘ Equiv.swap i j)]
  congr 1
  funext k
  simp

lemma tpv_swap_invariant {i j : Fin n} (gs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hg : gs i = gs j)
    (w w' : Cfg 2 n) : tpv gs (w ∘ Equiv.swap i j) (w' ∘ Equiv.swap i j) = tpv gs w w' := by
  unfold tpv
  rw [← Equiv.prod_comp (Equiv.swap i j) (fun k => gs k (w k) (w' k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk : gs (Equiv.swap i j k) = gs k := by
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left, hg]
    · by_cases hkj : k = j
      · rw [hkj, Equiv.swap_apply_right, hg]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp only [Function.comp_apply, hk]

/-- `⊗_{k ∈ T} g` commutes with the swap of two sites which are both inside or both outside `T`. -/
lemma tpS_commute_Psw {i j : Fin n} (hij : i ≠ j) (T : Finset (Fin n))
    (g : Matrix (Fin 2) (Fin 2) ℂ) (h : i ∈ T ↔ j ∈ T) : Commute (Psw i j) (tpS T g) := by
  refine Psw_commute_of_invariant hij _ (tpv_swap_invariant _ ?_)
  by_cases hi : i ∈ T
  · rw [if_pos hi, if_pos (h.1 hi)]
  · rw [if_neg hi, if_neg (fun hj => hi (h.2 hj))]

lemma spinZ_swap {i j : Fin n} (A : Finset (Fin n)) (h : i ∈ A ↔ j ∈ A) (w : Cfg 2 n) :
    spinZ A (w ∘ Equiv.swap i j) = spinZ A w := by
  unfold spinZ
  refine Finset.sum_equiv (Equiv.swap i j) (fun k => ?_) (fun k _ => rfl)
  by_cases hki : k = i
  · rw [hki, Equiv.swap_apply_left]; exact h
  · by_cases hkj : k = j
    · rw [hkj, Equiv.swap_apply_right]; exact h.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- A function of the charge `Q_A` commutes with the swap of two sites which are both inside or
both outside `A`. -/
lemma diag_commute_Psw {i j : Fin n} (hij : i ≠ j) (A : Finset (Fin n)) (h : i ∈ A ↔ j ∈ A)
    (F : ℝ → ℂ) : Commute (Psw i j) (diagonal fun w : Cfg 2 n => F (spinZ A w)) := by
  refine Psw_commute_of_invariant hij _ fun w w' => ?_
  rw [diagonal_apply, diagonal_apply, spinZ_swap A h]
  have e : (w ∘ Equiv.swap i j = w' ∘ Equiv.swap i j) ↔ w = w' := by
    constructor
    · intro h'
      funext k
      have := congrFun h' (Equiv.swap i j k)
      simpa using this
    · intro h'; rw [h']
  simp only [e]

lemma tpS_diagonal (T : Finset (Fin n)) (f : Fin 2 → ℂ) :
    (tpS T (diagonal f) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) = diagonal fun w => ∏ k ∈ T, f (w k) := by
  ext w w'
  unfold tpS tpv
  rw [diagonal_apply]
  by_cases h : w = w'
  · subst h
    rw [if_pos rfl]
    have e : ∀ k, (if k ∈ T then diagonal f else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (w k) (w k) =
        if k ∈ T then f (w k) else 1 := by
      intro k; split_ifs <;> simp
    simp only [e]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ w' k := by
      by_contra hc
      exact h (funext fun k => not_not.1 fun hk => hc ⟨k, hk⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    show (if k ∈ T then diagonal f else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (w k) (w' k) = 0
    split_ifs <;> simp [hk]

lemma tpS_conjTranspose (T : Finset (Fin n)) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (tpS T g : Matrix (Cfg 2 n) (Cfg 2 n) ℂ)ᴴ = tpS T gᴴ := by
  unfold tpS
  rw [tpv_conjTranspose]
  refine congrArg tpv (funext fun i => ?_)
  split_ifs <;> simp

lemma tpS_unitary (T : Finset (Fin n)) {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : gᴴ * g = 1) :
    (tpS T g : Matrix (Cfg 2 n) (Cfg 2 n) ℂ)ᴴ * tpS T g = 1 := by
  rw [tpS_conjTranspose]
  unfold tpS
  rw [tpv_mul, ← tpv_one]
  refine congrArg tpv (funext fun i => ?_)
  split_ifs <;> simp [hg]

/-! ### Partial-swap gates -/

/-- The gate `e^{-iθP}` on the sites `i`, `j`. -/
def swapGate (θ : ℝ) (i j : Fin n) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ :=
  exp (θ • ((-Complex.I) • Psw i j))

lemma swapGate_eq (θ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    swapGate θ i j = (Real.cos θ : ℂ) • (1 : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) +
      (Real.sin θ : ℂ) • ((-Complex.I) • Psw i j) := by
  have hsq : ((-Complex.I) • Psw (d := 2) i j) * ((-Complex.I) • Psw i j) = -1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, show Psw (d := 2) i j * Psw i j = 1 from
      swap_mul_swap (siteMU_commutes hij), smul_smul]
    simp
  exact exp_smul_of_sq_eq_neg_one hsq θ

lemma commute_swapGate {i j : Fin n} {M : Matrix (Cfg 2 n) (Cfg 2 n) ℂ} (h : Commute (Psw i j) M)
    (θ : ℝ) : Commute (swapGate θ i j) M :=
  ((h.smul_left _).smul_left _).exp_left

lemma swapGate_mul_neg (θ : ℝ) (i j : Fin n) : swapGate (-θ) i j * swapGate θ i j = 1 := by
  unfold swapGate
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
    neg_add_cancel, zero_smul, NormedSpace.exp_zero]

lemma swapGate_conjTranspose (θ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (swapGate θ i j)ᴴ = swapGate (-θ) i j := by
  rw [swapGate_eq θ hij, swapGate_eq (-θ) hij, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Psw_conjTranspose hij]
  simp only [Complex.star_def, Complex.conj_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    map_neg, Complex.conj_I, neg_neg, smul_smul]
  congr 2
  ring

/-! ### Conjugation -/

/-- `U^* Y U`. -/
def conjBy (Y U : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ := Uᴴ * Y * U

lemma conjBy_one (Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : conjBy Y 1 = Y := by
  simp [conjBy]

lemma conjBy_mul (Y U V : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) :
    conjBy Y (U * V) = conjBy (conjBy Y U) V := by
  simp only [conjBy, conjTranspose_mul, Matrix.mul_assoc]

lemma conjBy_of_commute {Y U : Matrix (Cfg 2 n) (Cfg 2 n) ℂ} (hU : Uᴴ * U = 1) (h : Commute U Y) :
    conjBy Y U = Y := by
  unfold conjBy
  rw [Matrix.mul_assoc, ← h.eq, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma commute_conjBy {X Y U : Matrix (Cfg 2 n) (Cfg 2 n) ℂ} (hXY : Commute X Y)
    (hXU : Commute X U) (hXU' : Commute X Uᴴ) : Commute X (conjBy Y U) :=
  (hXU'.mul_right hXY).mul_right hXU

/-! ### The cone invariant -/

/-- The sites to the left of the cut. -/
def leftSites (c : ℕ) : Finset (Fin n) := univ.filter fun s => s.val < c

/-- The interval `[c - k, c + k - 1]` of sites. -/
def cone (c k : ℕ) : Finset (Fin n) := univ.filter fun s => c ≤ s.val + k ∧ s.val < c + k

lemma mem_cone {c k : ℕ} {s : Fin n} : s ∈ cone c k ↔ c ≤ s.val + k ∧ s.val < c + k := by
  simp [cone]

/-- The invariant of `Y = U^* D U` for a set `S` of sites containing the causal cone of the cut
(between the sites `c - 1` and `c`). -/
structure ConeInv (c : ℕ) (S : Finset (Fin n)) (Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : Prop where
  diag : ∀ T : Finset (Fin n), S ⊆ T → ∀ f : Fin 2 → ℂ, Commute (tpS T (diagonal f)) Y
  swap : ∀ (i : ℕ) (h : i + 1 < n), (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∉ S →
    (⟨i + 1, h⟩ : Fin n) ∉ S → i + 1 ≠ c →
    Commute (Psw (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ⟨i + 1, h⟩) Y

lemma bond_ne {i : ℕ} (h : i + 1 < n) : (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ≠ ⟨i + 1, h⟩ := by
  intro e
  have := congrArg Fin.val e
  simp at this

/-- A function of the left charge satisfies the invariant with the empty cone. -/
lemma coneInv_base (c : ℕ) (F : ℝ → ℂ) :
    ConeInv c (∅ : Finset (Fin n)) (diagonal fun w : Cfg 2 n => F (spinZ (leftSites c) w)) where
  diag := fun T _ f => by
    rw [tpS_diagonal, commute_iff_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext w
    ring
  swap := fun i h _ _ hc => by
    refine diag_commute_Psw (bond_ne h) _ ?_ F
    simp only [leftSites, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

lemma ConeInv.mono {c : ℕ} {S S' : Finset (Fin n)} {Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ}
    (h : ConeInv c S Y) (hS : S ⊆ S') : ConeInv c S' Y where
  diag := fun T hT f => h.diag T (hS.trans hT) f
  swap := fun i hi h1 h2 hc => h.swap i hi (fun h' => h1 (hS h')) (fun h' => h2 (hS h')) hc

/-- Conjugation by a gate on a bond inside `S` preserves the invariant. -/
lemma ConeInv.step {c : ℕ} {S : Finset (Fin n)} {Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ}
    (hY : ConeInv c S Y) (θ : ℝ) {i : ℕ} (h : i + 1 < n)
    (h1 : (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∈ S) (h2 : (⟨i + 1, h⟩ : Fin n) ∈ S) :
    ConeInv c S (conjBy Y (swapGate θ ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩)) where
  diag := fun T hT f => by
    have hP : Commute (tpS T (diagonal f))
        (Psw (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ⟨i + 1, h⟩) :=
      (tpS_commute_Psw (bond_ne h) T _ ⟨fun _ => hT h2, fun _ => hT h1⟩).symm
    refine commute_conjBy (hY.diag T hT f) (commute_swapGate hP.symm θ).symm ?_
    rw [swapGate_conjTranspose θ (bond_ne h)]
    exact (commute_swapGate hP.symm (-θ)).symm
  swap := fun i' h' h1' h2' hc => by
    have hne1 : (⟨i', Nat.lt_of_succ_lt h'⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt h⟩ :=
      fun e => h1' (e ▸ h1)
    have hne2 : (⟨i', Nat.lt_of_succ_lt h'⟩ : Fin n) ≠ ⟨i + 1, h⟩ := fun e => h1' (e ▸ h2)
    have hne3 : (⟨i' + 1, h'⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt h⟩ := fun e => h2' (e ▸ h1)
    have hne4 : (⟨i' + 1, h'⟩ : Fin n) ≠ ⟨i + 1, h⟩ := fun e => h2' (e ▸ h2)
    have hP : Commute (Psw (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ⟨i + 1, h⟩)
        (Psw (d := 2) (⟨i', Nat.lt_of_succ_lt h'⟩ : Fin n) ⟨i' + 1, h'⟩) :=
      swap_comm_of (comm_Psw hne1.symm hne3.symm) (comm_Psw hne2.symm hne4.symm)
    refine commute_conjBy (hY.swap i' h' h1' h2' hc) (commute_swapGate hP θ).symm ?_
    rw [swapGate_conjTranspose θ (bond_ne h)]
    exact (commute_swapGate hP (-θ)).symm

/-- A gate on a bond disjoint from `S`, other than the cut bond, does not change `Y`. -/
lemma ConeInv.skip {c : ℕ} {S : Finset (Fin n)} {Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ}
    (hY : ConeInv c S Y) (θ : ℝ) {i : ℕ} (h : i + 1 < n)
    (h1 : (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∉ S) (h2 : (⟨i + 1, h⟩ : Fin n) ∉ S)
    (hc : i + 1 ≠ c) : conjBy Y (swapGate θ ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) = Y := by
  refine conjBy_of_commute ?_ (commute_swapGate (hY.swap i h h1 h2 hc) θ)
  rw [swapGate_conjTranspose θ (bond_ne h), swapGate_mul_neg]

/-- The gate `e^{-iθP}` on the bond `(i, i+1)` (the identity if `i + 1` is not a site). -/
def bondSwap (n : ℕ) (θ : ℝ) (i : ℕ) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ :=
  if h : i + 1 < n then swapGate θ ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ else 1

/-- A layer of gates `e^{-iθP}` on the bonds `(i, i+1)`, `i ∈ bs`. -/
def swapLayer (n : ℕ) (θ : ℝ) (bs : List ℕ) : Matrix (Cfg 2 n) (Cfg 2 n) ℂ :=
  (bs.map (bondSwap n θ)).prod

/-- Conjugation by a layer of gates on pairwise disjoint bonds, each of which is either inside
`S'` or disjoint from `S` and not the cut bond, maps the invariant for `S` to the invariant for
`S'`. -/
lemma coneInv_layer {c : ℕ} (θ : ℝ) (S' : Finset (Fin n)) :
    ∀ (bs : List ℕ), bs.Pairwise (fun a b => a + 1 < b ∨ b + 1 < a) →
    ∀ (S : Finset (Fin n)) (Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ), ConeInv c S Y → S ⊆ S' →
    (∀ i ∈ bs, ∀ h : i + 1 < n,
      ((⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∈ S' ∧ (⟨i + 1, h⟩ : Fin n) ∈ S') ∨
      ((⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ∉ S ∧ (⟨i + 1, h⟩ : Fin n) ∉ S ∧ i + 1 ≠ c)) →
    ConeInv c S' (conjBy Y (swapLayer n θ bs))
  | [], _, S, Y, hY, hS, _ => by
    rw [swapLayer, List.map_nil, List.prod_nil, conjBy_one]
    exact hY.mono hS
  | i :: bs, hpw, S, Y, hY, hS, hb => by
    rw [swapLayer, List.map_cons, List.prod_cons, conjBy_mul]
    have hpw' := List.pairwise_cons.1 hpw
    by_cases h : i + 1 < n
    · rw [bondSwap, dif_pos h]
      rcases hb i List.mem_cons_self h with ⟨h1, h2⟩ | ⟨h1, h2, hc⟩
      · -- the bond is inside `S'`
        set S₁ : Finset (Fin n) :=
          insert (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) (insert (⟨i + 1, h⟩ : Fin n) S) with hS₁
        have hS₁S : S ⊆ S₁ := fun s hs => by
          rw [hS₁]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
        have hS₁' : S₁ ⊆ S' := by
          intro s hs
          rw [hS₁, Finset.mem_insert, Finset.mem_insert] at hs
          rcases hs with rfl | rfl | hs
          · exact h1
          · exact h2
          · exact hS hs
        have hY₁ := (hY.mono hS₁S).step θ h (by rw [hS₁]; exact Finset.mem_insert_self _ _)
          (by rw [hS₁]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        refine coneInv_layer θ S' bs hpw'.2 S₁ _ hY₁ hS₁' ?_
        intro i' hi' h'
        rcases hb i' (List.mem_cons_of_mem _ hi') h' with hin | ⟨h1', h2', hc'⟩
        · exact Or.inl hin
        · have hd := hpw'.1 i' hi'
          refine Or.inr ⟨?_, ?_, hc'⟩
          · rw [hS₁, Finset.mem_insert, Finset.mem_insert]
            rintro (e | e | e)
            · have := congrArg Fin.val e; simp at this; omega
            · have := congrArg Fin.val e; simp at this; omega
            · exact h1' e
          · rw [hS₁, Finset.mem_insert, Finset.mem_insert]
            rintro (e | e | e)
            · have := congrArg Fin.val e; simp at this; omega
            · have := congrArg Fin.val e; simp at this; omega
            · exact h2' e
      · -- the bond is outside the cone
        rw [hY.skip θ h h1 h2 hc]
        exact coneInv_layer θ S' bs hpw'.2 S Y hY hS
          fun i' hi' h' => hb i' (List.mem_cons_of_mem _ hi') h'
    · rw [bondSwap, dif_neg h, conjBy_one]
      exact coneInv_layer θ S' bs hpw'.2 S Y hY hS
        fun i' hi' h' => hb i' (List.mem_cons_of_mem _ hi') h'

/-- A diagonal factor `⊗_{i ∈ T} g`, `T ⊇ S`, in front of a circuit does not change `Y`. -/
lemma conjBy_diag_mul {c : ℕ} {S T : Finset (Fin n)} {Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ}
    (hY : ConeInv c S Y) (hT : S ⊆ T) {f : Fin 2 → ℂ} (hf : (diagonal f)ᴴ * diagonal f = 1)
    (U : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : conjBy Y (tpS T (diagonal f) * U) = conjBy Y U := by
  rw [conjBy_mul, conjBy_of_commute (tpS_unitary T hf) (hY.diag T hT f)]

/-! ### Chains of layers -/

/-- `a_0 a_1 ⋯ a_{K-1}`. -/
def ascProd (a : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ
  | 0 => 1
  | K + 1 => ascProd a K * a K

/-- `a_{K-1} ⋯ a_1 a_0`. -/
def descProd (a : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ
  | 0 => 1
  | K + 1 => a K * descProd a K

lemma descProd_conjTranspose (a : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) (K : ℕ) :
    (descProd a K)ᴴ = ascProd (fun m => (a m)ᴴ) K := by
  induction K with
  | zero => simp [descProd, ascProd]
  | succ K ih => rw [descProd, ascProd, conjTranspose_mul, ih]

lemma descProd_add (a : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) (K M : ℕ) :
    descProd a (K + M) = descProd (fun m => a (K + m)) M * descProd a K := by
  induction M with
  | zero => simp [descProd]
  | succ M ih => rw [← add_assoc, descProd, descProd, ih, Matrix.mul_assoc]

lemma descProd_eq_ascProd (a : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) (M : ℕ) :
    descProd a M = ascProd (fun m => a (M - 1 - m)) M := by
  induction M generalizing a with
  | zero => simp [descProd, ascProd]
  | succ M ih =>
    have key : ∀ (b : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) (K : ℕ),
        ascProd b (K + 1) = b 0 * ascProd (fun m => b (m + 1)) K := by
      intro b K
      induction K with
      | zero => simp [ascProd]
      | succ K ihK => rw [ascProd, ihK, ascProd, Matrix.mul_assoc]
    rw [descProd, key, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 2
    funext m
    congr 1
    omega

/-- The pair `(F, S)` of layers acts in the same way on every `Y` satisfying the invariant for
`cone c k`, and maps it to the invariant for `cone c (k+1)`. -/
def LayerPair (c k : ℕ) (F S : Matrix (Cfg 2 n) (Cfg 2 n) ℂ) : Prop :=
  ∀ Y, ConeInv c (cone c k) Y → conjBy Y F = conjBy Y S ∧ ConeInv c (cone c (k + 1)) (conjBy Y S)

lemma cone_zero (c : ℕ) : (cone c 0 : Finset (Fin n)) = ∅ := by
  ext s
  simp only [mem_cone, add_zero, Finset.notMem_empty, iff_false]
  omega

/-- Iteration over the layers: two circuits whose layers are paired act in the same way on a
function `D` of the left charge. -/
theorem cone_chain {c : ℕ} (F S : ℕ → Matrix (Cfg 2 n) (Cfg 2 n) ℂ) (K : ℕ)
    (h : ∀ m < K, LayerPair c m (F m) (S m)) (Y : Matrix (Cfg 2 n) (Cfg 2 n) ℂ)
    (hY : ConeInv c (∅ : Finset (Fin n)) Y) :
    conjBy Y (ascProd F K) = conjBy Y (ascProd S K) ∧
      ConeInv c (cone c K) (conjBy Y (ascProd S K)) := by
  induction K with
  | zero =>
    rw [ascProd, ascProd, conjBy_one, cone_zero]
    exact ⟨rfl, hY⟩
  | succ K ih =>
    obtain ⟨e, hinv⟩ := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
    obtain ⟨e', hinv'⟩ := h K (Nat.lt_succ_self K) _ hinv
    rw [ascProd, ascProd, conjBy_mul, conjBy_mul, e]
    exact ⟨e', hinv'⟩

end Kpz.Experiment
