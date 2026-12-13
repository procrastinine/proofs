import Kpz.Profile.ScatterInverseMoment
import Kpz.Profile.ScatterMiddleHS
import Kpz.Profile.WaveContactContraction

/-!
# A Hilbert–Schmidt estimate for the transported second charge

The shifted inverse factors through the inverse at zero, followed
by an operator with norm bounded by the reciprocal distance to the
strip boundary. The inverse moment therefore controls every shift
with only a single reciprocal distance factor.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {t : ℝ}

lemma shifted_hs {Z X Y : Mat ι} (hZ : Z.IsHermitian) (hg : AwayFromZero Z)
    (hu : IsUnit Z) (ht : |t| < 1) (he : (Z - (t:ℂ) • 1) * X = -(t:ℂ) • Y) :
    normalizedHS X ≤ |t| * normalizedHS (Ring.inverse Z) * ‖Y‖ / (1-|t|) := by
  obtain ⟨M,hM,hm⟩ := resolvent_exists hZ hg ht
  have hd : 0 < 1-|t| := sub_pos.mpr ht
  have h₁ : M = (1 + (t:ℂ) • M) * Ring.inverse Z := by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_eq_iff_eq_add] at hM
    rw [← hM,Matrix.mul_assoc,Ring.mul_inverse_cancel _ hu,Matrix.mul_one]
  have h₂ : ‖1 + (t:ℂ) • M‖ ≤ (1-|t|)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (abs_nonneg _))).trans_eq ?_
    field_simp
    ring
  have hx : X = -(t:ℂ) • (M * Y) := by
    rw [← Matrix.mul_smul,← he,← Matrix.mul_assoc,hM,Matrix.one_mul]
  rw [hx,hs_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  have h₃ : normalizedHS M ≤ (1-|t|)⁻¹ * normalizedHS (Ring.inverse Z) := by
    calc
      _ = normalizedHS ((1 + (t:ℂ) • M) * Ring.inverse Z) := congrArg normalizedHS h₁
      _ ≤ _ := (hs_mul_left _ _).trans (mul_le_mul_of_nonneg_right h₂ (normalizedHS_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((hs_mul_right _ _).trans
    (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))) (abs_nonneg _)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

def inverseFactor (d : ℕ) [NeZero d] := Real.sqrt (paired_inverse_moment d).choose

def chargeFactor (d : ℕ) [NeZero d] :=
  (d:ℝ)^2 * Real.sqrt d * (2*(d+1)) * inverseFactor d

def logarithm (s : ℕ) := Real.sqrt (Real.log (2*(s:ℝ)))

lemma inverseFactor_nonneg (d : ℕ) [NeZero d] : 0 ≤ inverseFactor d := Real.sqrt_nonneg _

lemma chargeFactor_nonneg (d : ℕ) [NeZero d] : 0 ≤ chargeFactor d := by
  unfold chargeFactor inverseFactor
  positivity

lemma logarithm_nonneg (s : ℕ) : 0 ≤ logarithm s := Real.sqrt_nonneg _

lemma logarithm_sq (hs : 1 ≤ s) : logarithm s ^ 2 = Real.log (2*(s:ℝ)) := by
  have h : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact Real.sq_sqrt (Real.log_nonneg (by linarith))

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

include ha₀ ha hs in
lemma totalSpin_hs :
    IsUnit R.totalSpin ∧ normalizedHS (Ring.inverse R.totalSpin) ≤
      inverseFactor d * logarithm s / s := by
  obtain ⟨hp,h⟩ := (paired_inverse_moment d).choose_spec
  obtain ⟨hu,hb⟩ := h ι ι a s s R R ha₀ ha hs le_rfl (Nat.le_succ _)
  refine ⟨hu,(sq_le_sq₀ (normalizedHS_nonneg _) (by unfold inverseFactor logarithm; positivity)).mp ?_⟩
  rw [div_pow,mul_pow,logarithm_sq hs,inverseFactor,Real.sq_sqrt hp.le]
  exact hb

def shiftCharge (q : Mat (Fin d)) (t : ℝ) :=
  R.stripMatrix ha₀ ha (-(t:ℂ)) * siteHom ι ι (R.action q) * R.stripMatrix ha₀ ha (t:ℂ)
    - siteHom ι ι (R.action q)

include hs in
lemma shiftCharge_bound {q : Mat (Fin d)} (htr : trace q = 0) (ht : |t| < 1) :
    normalizedHS (R.shiftCharge ha₀ ha q t) ≤
      chargeFactor d * logarithm s * ‖q‖ * |t| / (1-|t|) := by
  let V := R.stripMatrix ha₀ ha (t:ℂ)
  let W := R.stripMatrix ha₀ ha (-(t:ℂ))
  let A := auxHom (ι × ι) (Fin d)
  let Y := A W * flatten R.pairB * A V - flatten R.pairB
  have hcon : normalizedHS (R.shiftCharge ha₀ ha q t) ≤
      Cut.Contact.contractionCost q * normalizedHS Y := by
    have h := Cut.Contact.contraction q (conjugatedBlock W V R.pairB - R.pairB)
    rw [contract_sub,conjugatedBlock_contract,R.pairB_contract htr,map_sub,
      conjugatedBlock_flatten] at h
    exact h
  have he : (R.totalSpin - (t:ℂ) • 1) * Y = -(t:ℂ) • R.relativeSpin := by
    have h : |(t:ℂ).re| < 1 := ht
    have hv := R.exchange_transport ha₀ ha h
    have hc := R.exchange_commutes ha₀ ha h
    rw [← R.stripMatrix_eq ha₀ ha h] at hv hc
    apply hv.second_equation hc
    · rw [← map_mul, R.strip_inverse ha₀ ha h, map_one]
    rw [totalSpin, relativeSpin, pairZ, pairY, map_add, map_sub]
    module
  obtain ⟨hu,hb⟩ := R.totalSpin_hs ha₀ ha hs
  have hh := shifted_hs (R.total_hermitian ha.le) (R.total_gap ha₀ ha) hu ht he
  have hr := (R.relativeSpin_norm ha.le).trans
    (mul_le_mul_of_nonneg_left (halfWidth_bound ha hs) (by norm_num))
  have hδ := sub_pos.mpr ht
  have h₁ : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh' := hh.trans (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hr (norm_nonneg _)
    (by unfold inverseFactor logarithm; positivity)) hδ.le)
  refine hcon.trans ((mul_le_mul_of_nonneg_left hh'
    (Cut.Contact.contractionCost_nonneg q)).trans_eq ?_)
  unfold chargeFactor Cut.Contact.contractionCost
  field_simp

end RectangleModule
end Kpz.Profile.Scatter
