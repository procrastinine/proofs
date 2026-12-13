module

public import Mbl.Counting.PowerScale

/-!
# Parameters for the finite short-average comparison

The finite-volume accuracy needed for the loss depends on the angle
and distance. All coefficients on the main budget remain uniform as
the angle decreases or the distance increases.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Real

variable {C κ A u s b B Δ x y z E D e h : ℝ}

/-- Accuracy sufficient at each of the two averaging times. -/
def accuracy (κ A u : ℝ) := κ^4/(24*A^2*u)

lemma accuracy_le (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 1 ≤ A) (hu : 0 < u) :
    accuracy κ A u ≤ 1/u := by
  have hA : 0 < A := by linarith
  unfold accuracy
  rw [div_le_div_iff₀ (by positivity) hu]
  have h1 := pow_le_one₀ hk.le hk' (n := 4)
  have h2 := one_le_pow₀ ha (n := 2)
  exact (mul_le_mul_of_nonneg_right (by linarith only [h1,h2] : κ^4 ≤ 24*A^2) hu.le).trans_eq
    (by ring)

lemma time_budget (hc : 1 ≤ C) (hk : 0 < κ) (ha : 1 ≤ A) (hu : 0 < u)
    (hb : 1 ≤ u*B) (hd : 0 ≤ Δ) (he : y ≤ Δ + 2*accuracy κ A u)
    (hx : x ≤ 12*A^2*y) :
    √x ≤ 8*C*A*√Δ + κ^2*√B := by
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hB := nonneg_of_mul_nonneg_right (zero_le_one.trans hb) hu
  have h₁ : 12*A^2*(2*accuracy κ A u) ≤ κ^4*B := by
    have he' : 1/u ≤ B := by rwa [div_le_iff₀ hu,mul_comm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he' (by positivity))
    unfold accuracy
    field_simp
    ring
  have h₂ : x ≤ (8*C*A)^2*Δ + κ^4*B := by
    have hC' := one_le_pow₀ hc (n := 2)
    have hq : 12*A^2 ≤ (8*C*A)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hC' (sq_nonneg A),sq_nonneg A]
    refine hx.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hq hd) h₁
  refine sqrt_le_iff.mpr ⟨by positivity,h₂.trans ?_⟩
  rw [add_sq,mul_pow _ (√Δ),sq_sqrt hd,mul_pow _ (√B),sq_sqrt hB]
  linarith only [show 0 ≤ 2 * (8*C*A*√Δ) * (κ^2*√B) by positivity]

lemma angle_budget (hc : 1 ≤ C) (hk : 0 < κ) (ha : 1 ≤ A) (hu : 0 < u)
    (hb : 1 ≤ u*B) (hh : h = κ / √(A*u)) (he : e ≤ h^2)
    (hd : D ≤ u*B) (hz : z ≤ 3*C^2)
    (hx : x ≤ 16*e + 12*h^2*D + 8*h^2*z) :
    √x ≤ 8*C*κ*(1/√A)*√B := by
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hB := nonneg_of_mul_nonneg_right (zero_le_one.trans hb) hu
  have hC' := one_le_pow₀ hc (n := 2)
  have hB' : 0 ≤ u*B := by positivity
  have hh₁ : 16 + 12*(u*B) + 8*(3*C^2) ≤ 64*C^2*(u*B) := by
    linarith only [hb,hC',mul_le_mul_of_nonneg_right hC' hB',
      mul_le_mul_of_nonneg_left hb (sq_nonneg C)]
  have hx' : x ≤ h^2 * (64*C^2*(u*B)) := by
    refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh₁ (sq_nonneg _)))
    linarith only [he,mul_le_mul_of_nonneg_left hd (sq_nonneg h),
      mul_le_mul_of_nonneg_left hz (sq_nonneg h)]
  refine sqrt_le_iff.mpr ⟨by positivity,hx'.trans_eq ?_⟩
  rw [hh,div_pow,sq_sqrt (by positivity)]
  simp only [mul_pow,div_pow,one_pow,sq_sqrt hA.le,sq_sqrt hB]
  field_simp
  ring

lemma shifted_budget (hc : 1 ≤ C) (hs : 1 ≤ s) (hb : 1 ≤ s*B)
    (hy : y ≤ C*s*B) (he : e ≤ 2*C^2*B) (hz : z ≤ 1)
    (hx : x ≤ 6*y + 6*e + 6 + 3*z) :
    √x ≤ 8*C*√s*√B := by
  have hs' : 0 < s := by linarith
  have hC : 0 < C := by linarith
  have hB := nonneg_of_mul_nonneg_right (zero_le_one.trans hb) hs'
  have h1 : C*s*B ≤ C^2*(s*B) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : C^2*B ≤ C^2*(s*B) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB hs) (sq_nonneg _)
  have h3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc (n := 2)) hb
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hB,mul_pow,sq_sqrt hs'.le]
  linarith only [h1,h2,h3,hx,hy,he,hz]

lemma current_budget (hc : 1 ≤ C) (hs : 0 < s) (hb : 0 ≤ B) (hx : x ≤ C*s*B) :
    √x ≤ 8*C*√s*√B := by
  have hC : 0 < C := by linarith
  refine sqrt_le_iff.mpr ⟨by positivity,hx.trans ?_⟩
  rw [mul_pow,sq_sqrt hb,mul_pow,sq_sqrt hs.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hs.le) hb

lemma weight_budget (hc : 1 ≤ C) (hb : 0 ≤ B) (hx : x ≤ 2*B) :
    √x ≤ 8*C*√B := by
  have hC : 0 < C := by linarith
  refine sqrt_le_iff.mpr ⟨by positivity,hx.trans ?_⟩
  rw [mul_pow,sq_sqrt hb]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hb

end Mbl.Counting.Power
