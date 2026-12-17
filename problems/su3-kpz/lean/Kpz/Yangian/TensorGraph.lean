import Kpz.Yangian.Sutherland
import Kpz.Yangian.Symmetry

/-!
# The tensor-product graph and the physical commutator

Let a tensor square have an orthogonal decomposition into invariant
spaces on which the total Casimir and the swap are scalar. Its graph
joins two spaces if some difference of the two site spins has a
nonzero block between them. We prove the edge rule equivalent to the
physical commutator equation for a bond diagonal in this decomposition.
The proof does not require that individual summands be irreducible.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

/-- The spin difference in direction `a`. -/
def diffSpin (V : Rep G (Fin d)) (a : Fin N) : Two d := V.T a ⊗ₖ 1 - 1 ⊗ₖ V.T a

lemma diffSpin_herm (V : Rep G (Fin d)) (a : Fin N) :
    (diffSpin V a)ᴴ = diffSpin V a := by
  simp [diffSpin, conjTranspose_kronecker, V.herm]

lemma diffSpin_odd (V : Rep G (Fin d)) (a : Fin N) :
    swapM * diffSpin V a + diffSpin V a * swapM = 0 := by
  have hf : swapM * diffSpin V a * swapM = -diffSpin V a := by
    rw [← flip_swap, diffSpin, map_sub, flip_kron, flip_kron, neg_sub]
  rw [← eq_neg_iff_add_eq_zero, ← neg_mul, ← hf, mul_assoc _ swapM swapM,
    swapM_mul_swapM, mul_one]

/-- The scalar by which the total Casimir acts is `C j`. The shift
in twice the invariant coupling is twice the site Casimir. -/
structure TensorSquare (V : Rep G (Fin d)) (J : Type*) [Fintype J] where
  P : J → Two d
  C : J → ℝ
  shift : ℝ
  ε : J → ℝ
  complete : ∑ j, P j = 1
  nonzero : ∀ j, P j ≠ 0
  herm : ∀ j, (P j)ᴴ = P j
  idem : ∀ j, P j * P j = P j
  orth : ∀ j k, j ≠ k → P j * P k = 0
  inv : ∀ j, Invariant V (P j)
  swap : ∀ j, swapM * P j = (ε j : ℂ) • P j
  casimir : ∀ j, coupling V * P j = (((C j - shift)/2 : ℝ) : ℂ) • P j

namespace TensorSquare

variable {J : Type*} [Fintype J] (S : TensorSquare V J) {j k : J}

theorem swap_right (j : J) : S.P j * swapM = (S.ε j : ℂ) • S.P j := by
  simpa only [conjTranspose_mul, swapM_herm, S.herm, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal] using congrArg Matrix.conjTranspose (S.swap j)

theorem casimir_right (j : J) :
    S.P j * coupling V = (((S.C j - S.shift)/2 : ℝ) : ℂ) • S.P j := by
  rw [(S.inv j).comm_coupling, S.casimir]

theorem parity_ne_zero (j : J) : S.ε j ≠ 0 := by
  intro hz
  have hh := congrArg (swapM * ·) (S.swap j)
  rw [← mul_assoc, swapM_mul_swapM, one_mul, hz, Complex.ofReal_zero, zero_smul,
    mul_zero] at hh
  exact S.nonzero j hh

lemma opposite_parity {a : Fin N} (h : S.P j * diffSpin V a * S.P k ≠ 0) :
    S.ε j = - S.ε k := by
  have hh := sandwich_anti (M := diffSpin V a) (S.swap_right j) (S.swap k)
  rw [diffSpin_odd, mul_zero, zero_mul] at hh
  have he := (smul_eq_zero.mp hh.symm).resolve_right h
  exact eq_neg_of_add_eq_zero_left (by exact_mod_cast he)

lemma diagonal_zero (j : J) (a : Fin N) : S.P j * diffSpin V a * S.P j = 0 := by
  by_contra h
  have hp := S.opposite_parity h
  exact S.parity_ne_zero j (by linarith)

/-- A graph with an edge whenever a spin difference has a nonzero block. -/
def graph : SimpleGraph J where
  Adj j k := ∃ a, S.P j * diffSpin V a * S.P k ≠ 0
  symm := by
    constructor
    rintro j k ⟨a,ha⟩
    refine ⟨a, fun he => ha ?_⟩
    simpa only [conjTranspose_mul, conjTranspose_zero, S.herm, diffSpin_herm,
      mul_assoc] using congrArg Matrix.conjTranspose he
  loopless := by
    constructor
    rintro j ⟨a,ha⟩
    exact ha (S.diagonal_zero j a)

theorem edge_parity (h : S.graph.Adj j k) : S.ε j = - S.ε k := by
  obtain ⟨a,ha⟩ := h
  exact S.opposite_parity ha

/-- Interactions that act by a scalar on each summand. -/
def bond (η : J → ℝ) : Two d := ∑ j, (η j : ℂ) • S.P j

lemma bond_herm (η : J → ℝ) : (S.bond η)ᴴ = S.bond η := by
  simp only [bond, conjTranspose_sum, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, S.herm]

lemma bond_inv (η : J → ℝ) : Invariant V (S.bond η) := by
  intro a
  rw [bond, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, S.inv j a]

lemma bond_eig (η : J → ℝ) (j : J) : S.bond η * S.P j = (η j : ℂ) • S.P j := by
  classical
  rw [bond, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, S.idem]
  · intro i _ hi
    rw [smul_mul_assoc, S.orth i j hi, smul_zero]
  · simp

lemma bond_eig_right (η : J → ℝ) (j : J) : S.P j * S.bond η = (η j : ℂ) • S.P j := by
  simpa only [conjTranspose_mul, S.bond_herm, S.herm, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal] using congrArg Matrix.conjTranspose (S.bond_eig η j)

theorem blocks_ext {A B : Two d}
    (he : ∀ j k, S.P j * A * S.P k = S.P j * B * S.P k) : A = B := by
  calc
    A = (∑ j, S.P j) * A * (∑ k, S.P k) := by rw [S.complete, one_mul, mul_one]
    _ = (∑ j, S.P j) * B * (∑ k, S.P k) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => he j k
    _ = B := by rw [S.complete, one_mul, mul_one]

lemma comm_block (η : J → ℝ) (j k : J) (M : Two d) :
    S.P j * adM (S.bond η) M * S.P k =
      ((η j - η k : ℝ) : ℂ) • (S.P j * M * S.P k) := by
  rw [ad_apply, sandwich_comm (S.bond_eig_right η j) (S.bond_eig η k),
    Complex.ofReal_sub]

lemma double_block (η : J → ℝ) (j k : J) (M : Two d) :
    S.P j * adM (S.bond η) (adM (coupling V) M) * S.P k =
      (((η j - η k)*(S.C j - S.C k)/2 : ℝ) : ℂ) • (S.P j * M * S.P k) := by
  rw [S.comm_block, ad_apply, sandwich_comm (S.casimir_right j) (S.casimir k),
    smul_smul]
  congr 1
  push_cast
  ring

/-- The edge equation in the normalization of the manuscript. -/
def Rule (η : J → ℝ) (κ : ℝ) : Prop :=
  ∀ ⦃j k⦄, S.graph.Adj j k → S.C j ≠ S.C k ∧ η j - η k = κ / (S.C j - S.C k)

theorem rule_iff_mul {η : J → ℝ} {κ : ℝ} (hk : κ ≠ 0) :
    S.Rule η κ ↔ ∀ ⦃j k⦄, S.graph.Adj j k → (η j - η k) * (S.C j - S.C k) = κ := by
  constructor
  · intro h j k e
    obtain ⟨hc,hη⟩ := h e
    exact (eq_div_iff (sub_ne_zero.mpr hc)).mp hη
  · intro h j k e
    have hne : S.C j ≠ S.C k := by
      intro he
      exact hk (by rw [← h e, he, sub_self, mul_zero])
    exact ⟨hne, (eq_div_iff (sub_ne_zero.mpr hne)).mpr (h e)⟩

/-- In the convention using spin differences the coefficient is κ/2. -/
theorem rule_comm {η : J → ℝ} {κ : ℝ} (hr : S.Rule η κ) (a : Fin N) :
    adM (S.bond η) (adM (coupling V) (diffSpin V a)) =
      (((κ/2 : ℝ) : ℂ)) • diffSpin V a := by
  apply S.blocks_ext
  intro j k
  rw [S.double_block, mul_smul_comm, smul_mul_assoc]
  by_cases he : S.P j * diffSpin V a * S.P k = 0
  · rw [he, smul_zero, smul_zero]
  obtain ⟨hc,hη⟩ := hr (show S.graph.Adj j k from ⟨a,he⟩)
  rw [(eq_div_iff (sub_ne_zero.mpr hc)).mp hη]

/-- Lemma tpg-J for arbitrary Lie directions. -/
theorem rule_difference {η : J → ℝ} {κ : ℝ} (hr : S.Rule η κ) (v : Fin N → ℝ) :
    adM (S.bond η) (adM (coupling V) (V.act v ⊗ₖ 1 - 1 ⊗ₖ V.act v)) =
      ((κ/2 : ℝ) : ℂ) • (V.act v ⊗ₖ 1 - 1 ⊗ₖ V.act v) := by
  unfold Rep.act
  rw [sum_kron, kron_sum, ← Finset.sum_sub_distrib, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_kronecker, kronecker_smul, ← smul_sub, map_smul, map_smul, ← diffSpin,
    S.rule_comm hr a, smul_comm]

theorem rule_test {η : J → ℝ} {κ : ℝ} (hr : S.Rule η κ) (v : Fin N → ℝ) :
    Test V (S.bond η) (κ/4) (V.act v) := by
  have hh := S.rule_difference hr v
  rw [(coupling_invariant V).difference, map_smul] at hh
  have hc : ((κ/2 : ℝ) : ℂ) = (2 : ℂ) * ((κ/4 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, mul_smul] at hh
  exact (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)) hh

theorem rule_of_test {η : J → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    {v : Fin N → ℝ} (hv : v ≠ 0) (ht : Test V (S.bond η) σ (V.act v)) :
    S.Rule η (4*σ) := by
  apply (S.rule_iff_mul (mul_ne_zero (by norm_num) hσ)).mpr
  rintro j k ⟨a,he⟩
  have hh := (ht.all (S.bond_inv η) hv (Pi.single a 1)).difference
  rw [V.act_single, ← diffSpin] at hh
  have hp := congrArg (fun M => S.P j * M * S.P k) hh
  rw [S.double_block, mul_smul_comm, smul_mul_assoc] at hp
  have hc := (smul_left_injective ℂ he) hp
  have hc' : (η j - η k)*(S.C j - S.C k)/2 = 2*σ := by exact_mod_cast hc
  linarith

/-- The tensor-product graph detects the equation on any one
nonzero physical spin, in both directions. -/
theorem rule_iff_test {η : J → ℝ} {κ : ℝ} (hκ : κ ≠ 0)
    {v : Fin N → ℝ} (hv : v ≠ 0) :
    S.Rule η κ ↔ Test V (S.bond η) (κ/4) (V.act v) := by
  refine ⟨fun hr => S.rule_test hr v, fun ht => ?_⟩
  simpa only [show 4*(κ/4) = κ by ring] using
    S.rule_of_test (div_ne_zero hκ (by norm_num)) hv ht


/-- A scalar matrix has constant labels. -/
lemma bond_const {η : J → ℝ} {z : ℂ} (he : S.bond η = z • 1) (j : J) :
    (η j : ℂ) = z := by
  have hh := S.bond_eig η j
  rw [he, smul_mul_assoc, one_mul] at hh
  exact (smul_left_injective ℂ (S.nonzero j)) hh.symm

/-- If labels agree on every edge, their matrix commutes separately
with the left and right Lie actions. -/
theorem edge_const {η : J → ℝ} (hh : ∀ ⦃j k⦄, S.graph.Adj j k → η j = η k) :
    ∀ j k, η j = η k := by
  have hb : ∃ z : ℂ, S.bond η = z • 1 := by
    apply (S.bond_inv η).scalar_of_left
    intro a
    have hc : adM (S.bond η) (diffSpin V a) = 0 := by
      apply S.blocks_ext
      intro j k
      rw [S.comm_block, mul_zero, zero_mul]
      by_cases he : S.P j * diffSpin V a * S.P k = 0
      · rw [he, smul_zero]
      rw [hh (show S.graph.Adj j k from ⟨a,he⟩), sub_self, Complex.ofReal_zero, zero_smul]
    have hsum := ad_eq_zero (S.bond_inv η a)
    rw [map_add] at hsum
    rw [diffSpin, map_sub] at hc
    have hz : (2 : ℂ) • adM (S.bond η) (V.T a ⊗ₖ 1) = 0 := by
      rw [two_smul, sub_eq_zero.mp hc]
      rw [sub_eq_zero.mp hc] at hsum
      exact hsum
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  obtain ⟨z,hz⟩ := hb
  exact fun j k => Complex.ofReal_injective ((S.bond_const hz j).trans (S.bond_const hz k).symm)

/-- Irreducibility of the site forces the graph to have a single
component even before imposing the edge rule. -/
theorem preconnected : S.graph.Preconnected := by
  classical
  intro j k
  let η : J → ℝ := fun x => if S.graph.Reachable j x then 1 else 0
  have hc : ∀ ⦃x y⦄, S.graph.Adj x y → η x = η y := by
    intro x y e
    have he : S.graph.Reachable j x ↔ S.graph.Reachable j y :=
      ⟨fun h => h.trans e.reachable, fun h => h.trans e.symm.reachable⟩
    simp only [η, he]
  by_contra h
  have hh := S.edge_const hc j k
  simp [η, h] at hh

theorem unique_labels {η η' : J → ℝ} {κ : ℝ}
    (hr : S.Rule η κ) (hr' : S.Rule η' κ) :
    ∃ z : ℝ, ∀ j, η j = η' j + z := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨0, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨x⟩ := h
    have hc : ∀ ⦃j k⦄, S.graph.Adj j k → (η - η') j = (η - η') k := by
      intro j k he
      simp only [Pi.sub_apply]
      linarith [(hr he).2,(hr' he).2]
    refine ⟨(η - η') x, fun j => ?_⟩
    rw [← S.edge_const hc j x, Pi.sub_apply]
    ring

/-- Equivalence of the graph rule and the Sutherland relation on the
full auxiliary family with the coefficient 8/κ_X. -/
theorem rule_iff_r2 {S₀ : Kpz.LaxFamily.Setting N d} {J : Type*} [Fintype J]
    (T : TensorSquare S₀.V J) {η : J → ℝ} (hh : S₀.h = T.bond η)
    {α : ℕ → Type*} [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
    {F : LaxData S₀ α} (hk : F.κX ≠ 0) (h₁ : F.R1) (h₈ : F.R8)
    {v : Fin N → ℝ} (hv : v ≠ 0) :
    T.Rule η (8/F.κX) ↔ F.R2 := by
  rw [r2_iff hk h₁ h₈ hv, hh,
    T.rule_iff_test (div_ne_zero (by norm_num) hk) hv,
    show 8/F.κX/4 = 2/F.κX by ring]

end TensorSquare

end Kpz.Yangian
