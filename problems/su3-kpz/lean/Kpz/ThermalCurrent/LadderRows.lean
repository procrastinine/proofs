import Kpz.ThermalCurrent.ScaledRow
import Kpz.ThermalRegister.CurrentVariance
import Kpz.Yangian.LadderRigidity

/-!
# Rows over the exceptional sites

The quadratic gates of an auxiliary tower satisfy the size bounds
uniformly along the tower. Together with the interchange of two
registers they form one family of rows.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Lax
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α] {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Response (c_le trace_variance register_variance)

namespace Quadratic

/-- A bound for all coefficients of the quadratic gates divided by the size. -/
def rowCost (V : Rep G (Fin d)) (h : ℝ) : ℝ := ‖V.T‖/V.cT*size h+2*size h+h

variable (P : Quadratic V α s h)

lemma constant_split (hs : 1 ≤ s) : P.L 0 = ((s:ℂ)^2) • (P.even - Complex.I • P.scaled true) := by
  have hz : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have h₁ : (s:ℂ)^2*((s:ℂ)^2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz)
  unfold L even scaled C
  simp only [Complex.ofReal_zero,ite_true]
  linear_combination (norm := module) -h₁ • ((c s h:ℂ) • (1:PairM α (Fin d)) - (1/2:ℂ) • P.W^2 - Complex.I • P.Y)

lemma cost_parts (hv : 0 < V.cT) (hh : 0 < h) : 0 < rowCost V h ∧ 2*size h ≤ rowCost V h ∧ h ≤ rowCost V h ∧
    ‖V.T‖/V.cT*size h ≤ rowCost V h := by
  have h₁ := size_pos hh
  have h₂ : 0 ≤ ‖V.T‖/V.cT*size h := by positivity
  unfold rowCost
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

omit [Fintype α] [DecidableEq α] in
private lemma unscale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : E} {k : ℕ} {C : ℝ} (hs : 1 ≤ s)
    (hx : ‖((s:ℂ)^k)⁻¹ • X‖ ≤ C) : ‖X‖ ≤ C*(s:ℝ)^k := by
  have hs' : 0 < (s:ℝ)^k := pow_pos (by exact_mod_cast hs) k
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast,inv_mul_le_iff₀ hs',mul_comm] at hx
  exact hx

variable [Nonempty α] [NeZero d]

/-- A quadratic gate as a row with bounded coefficients. -/
def scaledRow (hv : 0 < V.cT) : ScaledRow V α s (rowCost V h) where
  toRow := P.asRow hv
  bracket := P.bracket
  pos := (cost_parts hv P.pos).1
  r := Quadratic.r s h
  r_pos := r_pos s P.pos
  norm := P.L_left
  r_lower u := by linarith [r_lower s h u,width_sub_pos s P.pos]
  r_upper hs u := by
    have hw := pow_le_pow_left₀ (width_pos s P.pos).le (width_le P.pos hs) 2
    rw [mul_pow] at hw
    have hc := mul_le_mul_of_nonneg_right (cost_parts hv P.pos).2.1 (sq_nonneg (s:ℝ))
    have hz := size_pos P.pos
    refine (r_upper s P.pos u).trans (add_le_add le_rfl (hw.trans ?_))
    change size h*(s:ℝ)^2 ≤ _
    nlinarith [sq_nonneg (s:ℝ)]
  skew := by
    change star (Complex.I*((h:ℂ)/2)) = -(Complex.I*((h:ℂ)/2))
    simp
  scalar_le hs := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    have hh := P.pos
    have hc := cost_parts hv hh
    change ‖Complex.I*((h:ℂ)/2)‖ ≤ _
    rw [norm_mul,Complex.norm_I,one_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
      Complex.norm_ofNat]
    exact (by linarith [hc.2.2.1] : h/2 ≤ rowCost V h).trans (le_mul_of_one_le_right hc.1.le hs')
  letter_le hs a := by
    have hx := (P.norm_letter hv hs false a).trans (cost_parts hv P.pos).2.2.2
    simpa only [pow_one] using unscale (k:=1) hs (by simpa only [pow_one] using! hx)
  linear_le hs := by
    have hz := size_pos P.pos
    have hx := (P.norm_scaled hs false).trans (by linarith [(cost_parts hv P.pos).2.1] : size h ≤ rowCost V h)
    have hw : ‖P.W‖ ≤ rowCost V h*s := by
      simpa only [pow_one] using unscale (k:=1) hs (by simpa only [pow_one] using! hx)
    change ‖Mixed.leading V P.T (Complex.I*((h:ℂ)/2))‖ ≤ _
    rw [P.mixed_leading,norm_smul,Complex.norm_I,one_mul]
    exact hw
  constant_le hs := by
    change ‖P.L 0‖ ≤ _
    rw [P.constant_split hs,norm_smul,norm_pow,Complex.norm_natCast,mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (sq_nonneg _)
    rw [norm_smul,Complex.norm_I,one_mul]
    linarith [P.norm_even hs,P.norm_scaled hs true,(cost_parts hv P.pos).2.1]

lemma row_gate (hv : 0 < V.cT) (u : ℝ) : (P.scaledRow hv).gate u = P.gate u := rfl

lemma row_variance [NeZero N] (hv : 0 < V.cT) : (P.scaledRow hv).variance = Kpz.ThermalRegister.Response.variance P := by
  have h₁ := (P.scaledRow hv).trace_orth 0 0
  have h₂ := Kpz.ThermalRegister.Response.trace_orth P 0 0
  rw [ite_eq_left rfl] at h₁ h₂
  exact Complex.ofReal_injective (h₁.symm.trans h₂)

end Quadratic

namespace ShortRoot.Ladder
variable [NeZero d] (T : Ladder V h) (Q : RationalSquare V)

/-- The registers of an auxiliary tower. -/
def rows : RowFamily V (Quadratic.rowCost V h) where
  Carrier := T.Carrier
  finite _ := inferInstance
  decidable _ := inferInstance
  inhabited _ := inferInstance
  register s := (T.register s).scaledRow T.positive
  positive := T.positive
  variance s := by
    by_cases hN : N = 0
    · subst hN
      have hx := register_variance T s
      simp only [Nat.cast_zero,mul_zero,zero_mul] at hx ⊢
      exact hx
    · have : NeZero N := ⟨hN⟩
      rw [Quadratic.row_variance]
      exact register_variance T s
  link u s t := (T.interchange Q s t (u*s) (u*t)).choose
  link_left u s t := (T.interchange Q s t (u*s) (u*t)).choose_spec.1
  link_right u s t := (T.interchange Q s t (u*s) (u*t)).choose_spec.2.1
  link_total u s t := (T.interchange Q s t (u*s) (u*t)).choose_spec.2.2.1
  link_cross u s t := (T.interchange Q s t (u*s) (u*t)).choose_spec.2.2.2

end ShortRoot.Ladder

end Kpz.ThermalCurrent
