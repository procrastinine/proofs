import Kpz.Yangian.ThreeSites
import Kpz.LaxFamily.WedgeSutherland

/-!
# Equivalence with the Sutherland relation

When the auxiliary coupling has scalar square, the physical two-site
test implies the Sutherland relation for every rapidity. Conversely a
single nontrivial auxiliary spin at rapidity zero implies the two-site
test. The converse does not require the scalar-square hypothesis.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

lemma test_basis {h : Two d} {σ : ℝ} :
    (∀ a, Test V h σ (V.T a)) ↔ ∀ v, Test V h σ (V.act v) := by
  constructor
  · intro hb v
    unfold Rep.act
    unfold Test at *
    rw [sum_kron, kron_sum, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_kronecker, kronecker_smul, map_smul, map_smul, hb, ← smul_sub, smul_comm]
  · intro ht a
    simpa only [V.act_single] using ht (Pi.single a 1)

section Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ad_shift (x y : Matrix ι ι ℂ) (r s : ℂ) :
    adM (r • x + s • 1) (r • y + s • 1) = (r * r) • adM x y := by
  simp only [ad_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_sub]
  module

/-- Taking adjoints recovers the other ordering of the two gates. -/
lemma comm_of_sutherland_zero {H X Y : Matrix ι ι ℂ}
    (hh : Hᴴ = H) (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hs : Complex.I • adM H ((Complex.I • Y) * (Complex.I • X)) =
      Complex.I • X - Complex.I • Y) :
    adM H (adM X Y) = (2 : ℂ) • (X-Y) := by
  rw [← smul_sub] at hs
  have h₁ := (smul_right_injective _ Complex.I_ne_zero) hs
  change adM H ((Complex.I • Y) * (Complex.I • X)) = X - Y at h₁
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h₁
  have h₂ := congrArg Matrix.conjTranspose h₁
  rw [conjTranspose_neg, ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, hx, hy, hh, conjTranspose_sub, hx, hy,
    neg_sub, ← ad_apply] at h₂
  rw [ad_apply X, map_sub, h₂, sub_eq_add_neg, h₁, two_smul]

end Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Kpz.LaxFamily.Setting N d}
  (A : Rep S.𝔤 ι) (κ c : ℝ)

lemma aux_difference :
    emb12 (κ' := Fin d) (Zof A κ c) - emb13 (Zof A κ c) =
      (κ : ℂ) • auxSum A (fun a => S.V.T a ⊗ₖ (1 : One d) - 1 ⊗ₖ S.V.T a) := by
  rw [Zof_eq, emb12_add, emb13_add, emb12_smul, emb13_smul, emb12_smul, emb13_smul,
    emb12_one, emb13_one, add_sub_add_right_eq_sub, ← smul_sub,
    aux_first, aux_second, auxSum_sub]

lemma aux_comm_Z :
    emb23 (ι := ι) S.h * (emb12 (Zof A κ c) + emb13 (Zof A κ c)) =
      (emb12 (Zof A κ c) + emb13 (Zof A κ c)) * emb23 S.h := by
  rw [Zof_eq, emb12_add, emb13_add, emb12_smul, emb13_smul, emb12_smul, emb13_smul,
    emb12_one, emb13_one, add_add_add_comm, ← smul_add, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, aux_comm_total]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma aux_pair_Z :
    adM (emb12 (κ' := Fin d) (Zof A κ c)) (emb13 (Zof A κ c)) =
      ((κ : ℂ) * κ) • auxSum A (fun a => adM (coupling S.V) (S.V.T a ⊗ₖ 1)) := by
  rw [Zof_eq, emb12_add, emb13_add, emb12_smul, emb13_smul, emb12_smul, emb13_smul,
    emb12_one, emb13_one, ad_shift, aux_pair]

/-- The skew part of the gate product tests precisely the list of
double commutators on the physical sites. -/
theorem aux_key_iff (ha : A.cT ≠ 0) (hk : κ ≠ 0) :
    adM (emb23 (ι := ι) S.h) (adM (emb12 (Zof A κ c)) (emb13 (Zof A κ c))) =
      (2 : ℂ) • (emb12 (Zof A κ c) - emb13 (Zof A κ c)) ↔
      ∀ v, Test S.V S.h (2/κ) (S.V.act v) := by
  have hκ : (κ : ℂ) ≠ 0 := by exact_mod_cast hk
  have hk2 := mul_ne_zero hκ hκ
  have hc : (2 : ℂ) * κ = ((κ : ℂ) * κ) * ((2/κ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [aux_pair_Z, map_smul, emb_bond, auxSum_ad, aux_difference, smul_smul, hc,
    mul_smul ((κ : ℂ) * κ), smul_right_inj hk2, ← auxSum_smul,
    (auxSum_injective ha).eq_iff, funext_iff, ← test_basis]
  rfl

/-- The local probe equation follows already from a zero-rapidity gate. -/
theorem test_of_sutherland_zero (ha : A.cT ≠ 0) (hk : κ ≠ 0)
    (hs : Complex.I • adM (emb23 (ι := ι) S.h)
        (emb13 (Complex.I • Zof A κ c) * emb12 (Complex.I • Zof A κ c)) =
      emb12 (Complex.I • Zof A κ c) - emb13 (Complex.I • Zof A κ c)) :
    ∀ v, Test S.V S.h (2/κ) (S.V.act v) := by
  rw [emb12_smul, emb13_smul] at hs
  apply (aux_key_iff A κ c ha hk).mp
  exact comm_of_sutherland_zero (by rw [emb_bond, conjTranspose_kronecker,
      conjTranspose_one, S.h_herm])
    (by rw [emb12_conjTranspose, Zof_herm])
    (by rw [emb13_conjTranspose, Zof_herm]) hs

/-- An auxiliary representation need not be faithful in the forward implication. -/
lemma aux_key_of_test (hk : κ ≠ 0) (ht : ∀ v, Test S.V S.h (2/κ) (S.V.act v)) :
    adM (emb23 (ι := ι) S.h) (adM (emb12 (Zof A κ c)) (emb13 (Zof A κ c))) =
      (2 : ℂ) • (emb12 (Zof A κ c) - emb13 (Zof A κ c)) := by
  have hκ : (κ : ℂ) ≠ 0 := by exact_mod_cast hk
  have hb := test_basis.mpr ht
  unfold Test at hb
  rw [aux_pair_Z, map_smul, emb_bond, auxSum_ad, aux_difference]
  simp_rw [hb]
  rw [auxSum_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- Once the shifted coupling has scalar square the physical equation
suffices for every rapidity. -/
theorem sutherland_of_test (hk : κ ≠ 0) (ht : ∀ v, Test S.V S.h (2/κ) (S.V.act v))
    {W : ℂ} (hz : Zof A κ c * Zof A κ c = W • 1) (u : ℂ) :
    let L := u • 1 + Complex.I • Zof A κ c
    Complex.I • adM (emb23 (ι := ι) S.h) (emb13 L * emb12 L) = emb12 L - emb13 L := by
  dsimp only
  rw [emb12_add, emb13_add, emb12_smul, emb12_smul, emb13_smul, emb13_smul, emb12_one, emb13_one]
  apply sutherland_of_comm (W := W) (aux_comm_Z A κ c)
  · rw [← emb12_mul, hz, emb12_smul, emb12_one]
  · rw [← emb13_mul, hz, emb13_smul, emb13_one]
  · rw [← ad_apply, ← neg_sub, map_neg, ← ad_apply, aux_key_of_test A κ c hk ht,
      ← smul_neg, neg_sub]

section Family

variable {α : ℕ → Type*} [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
  {F : LaxData S α}

/-- The growth of the trace index forces a nontrivial auxiliary spin. -/
lemma exists_aux (h : F.R8) : ∃ s, 1 ≤ s ∧ (F.aux s).cT ≠ 0 := by
  obtain ⟨_, Γ, C, _, hΓ, hest⟩ := h
  obtain ⟨s, hs⟩ := exists_nat_gt (max 0 (C / Γ))
  have hs' : (0 : ℝ) < s := (le_max_left _ _).trans_lt hs
  have hs1 : 1 ≤ s := by exact_mod_cast (show 0 < (s : ℝ) from hs')
  have hC := (div_lt_iff₀ hΓ).mp ((le_max_right _ _).trans_lt hs)
  refine ⟨s, hs1, fun he => ?_⟩
  have hb := (abs_le.mp (hest s hs1).2).1
  rw [LaxData.γ, he, zero_div] at hb
  nlinarith [mul_lt_mul_of_pos_right hC hs']

theorem test_of_R2 (hk : F.κX ≠ 0) (h₂ : F.R2) (h₈ : F.R8) :
    ∀ v, Test S.V S.h (2/F.κX) (S.V.act v) := by
  obtain ⟨s, hs, ha⟩ := exists_aux h₈
  apply test_of_sutherland_zero (F.aux s) F.κX (F.c s) ha hk
  have h := h₂ s hs 0
  rw [LaxData.L, Complex.ofReal_zero, zero_smul, zero_add] at h
  exact h

/-- The entire Sutherland family is equivalent to one local equation
in an arbitrary nonzero spin direction. -/
theorem r2_iff (hk : F.κX ≠ 0) (h₁ : F.R1) (h₈ : F.R8)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    F.R2 ↔ Test S.V S.h (2/F.κX) (S.V.act y) := by
  constructor
  · exact fun h₂ => test_of_R2 hk h₂ h₈ y
  · intro ht s hs u
    exact sutherland_of_test (F.aux s) F.κX (F.c s) hk
      (ht.all S.h_inv hy) (h₁ s hs).2 u

/-- Every family of the manuscript satisfies the physical two-site test. -/
theorem test_of_family {y : Fin N → ℝ} (h : IsLaxFamily y F) :
    ∀ v, Test S.V S.h (2/F.κX) (S.V.act v) :=
  test_of_R2 h.κX_pos.ne' h.r2 h.r8

end Family

end Kpz.Yangian
