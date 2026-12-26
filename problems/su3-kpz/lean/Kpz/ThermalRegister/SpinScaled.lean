import Kpz.ThermalRegister.SpinBands

/-!
# Scaled derivative and spin loss

A weighted square inequality preserves the leading coefficient
of the adjoint term up to a factor of one plus the inverse width.
The same scaling gives a lower bound for the spin loss.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {I J' : Type} [Fintype I] [Fintype J'] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)
  {C s L : ℝ} (hs : C ≤ s) (hc : 0 ≤ C)
  (hgap : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C)
  {r : ℝ} (hr : 1 ≤ r) (hsep : GradientBound P (s/(2*r)))
  (hcard : (Fintype.card I:ℝ)^4*r^2 ≤ L^4)

lemma ip_add_right (X Y Z : Matrix ι ι ℂ) : ip X (Y+Z) = ip X Y + ip X Z := by
  rw [ip_comm,ip_add,ip_comm Y,ip_comm Z]

lemma plus_square (X Y : Matrix ι ι ℂ) :
    hn (X+Y)^2 = hn X^2 + 2*ip X Y + hn Y^2 := by
  rw [← ip_self,ip_add,ip_add_right,ip_add_right,ip_self,ip_self,ip_comm Y X]
  ring

lemma scaled_square (s : ℝ) (X Y : Matrix ι ι ℂ) :
    s^5 * hn X^2 ≤ (s+1) * hn Y^2 +
      (s^2+s)*hn (((s^2:ℝ):ℂ) • X + Y)^2 := by
  have h (U V : Matrix ι ι ℂ) :
      s*hn (U-V)^2 ≤ (s+1)*hn V^2 + (s^2+s)*hn U^2 := by
    have h₀ := sq_nonneg (hn ((s:ℂ) • U+V))
    rw [plus_square,ip_scale,hn_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h₀
    rw [sq_sub]
    linarith
  have h₁ := h (((s^2:ℝ):ℂ) • X + Y) Y
  rw [add_sub_cancel_right,hn_smul,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),mul_pow] at h₁
  linarith

include hs hc hgap hr hsep hcard in
theorem derivative_scaled (hs₀ : 0 < s) (u : ℝ) (hb : IsAdjoint B) (Y : Matrix α α ℂ)
    (hy : A.cas Y = (c:ℂ) • Y) (h₀ : 0 ≤ c) :
    s^5 * (∑ b, hn (change (spectralGate h u) S.V Y b)^2) ≤
      (s+1) * (d*S.V.cT*hn (angleDerivative A B s u Y)^2) +
      (s^2+s) * (derivativeCost S C L * (c*(d*hn Y^2))) := by
  rw [Finset.mul_sum]
  apply (sum_le_sum fun b _ => scaled_square s (change (spectralGate h u) S.V Y b)
    (expand S (angleDerivative A B s u Y) b)).trans
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,expand_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (derivative_comparison h hs hc hgap hr hsep hcard hs₀ u hb Y hy h₀)
    (add_nonneg (sq_nonneg _) (hc.trans hs)))

lemma scaled_floor {a x u : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : 0 < s) (hc : 0 ≤ C)
    (h : a ≤ ((s+C)^2+4*u^2)*x) :
    angle s u*(s^2-angle s u*(2*C*s+C^2))*a ≤ s^4*x := by
  have hγ := angle_nonneg s u
  obtain ⟨E,hE⟩ : ∃ E, E = angle s u*(2*C*s+C^2) := ⟨_,rfl⟩
  have h₁ : angle s u*a ≤ (s^2+E)*x := by
    refine (mul_le_mul_of_nonneg_left h hγ).trans_eq ?_
    rw [hE]
    linear_combination x*angle_mul hs u
  rw [← hE,mul_assoc,mul_left_comm]
  by_cases ht : 0 ≤ s^2-E
  · refine (mul_le_mul_of_nonneg_left h₁ ht).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg E]) hx
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) (mul_nonneg hγ ha)).trans (by positivity)

include hc hgap in
theorem loss_scaled (u : ℝ) {z₀ : ℂ}
    (hz : ∀ b, trR (moved (spectralGate h u) S.V b) = z₀ • A.T b)
    (ha : 0 < N*A.cT) (hs' : 0 < s) :
    angle s u*(s^2-angle s u*(2*C*s+C^2))*(2*S.𝔤.Cadj*S.V.cT) ≤ s^4 * z₀.re := by
  have ht := spin_loss h u (W:=s+C) (fun i j hj => by
    linarith [(abs_le.mp (hgap hj)).2]) hz ha
  have hv := S.cV_pos
  have hg := S.𝔤.Cadj_pos
  have hx : 0 ≤ z₀.re := nonneg_of_mul_nonneg_right
    ((by positivity : (0:ℝ) ≤ 2*S.𝔤.Cadj*S.V.cT).trans ht)
      (by positivity : 0 < (s+C)^2+4*u^2)
  exact scaled_floor (by positivity) hx hs' hc ht

end Casimir

end Kpz.ThermalRegister
