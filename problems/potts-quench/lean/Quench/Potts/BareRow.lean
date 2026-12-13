module

public import Quench.Potts.Pressure.SineField
public import Quench.Potts.EigenDominance
public import Quench.Potts.Analytic.StripPower
public import Quench.Potts.Analytic.CentrePick

/-!
# The extensive normalization before the finite-size correction

The product with a row shifted by one rapidity has the inversion error
as its exact additive defect. This relation will allow a single
excited level to be compared with its endpoint data.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

def wideBand : Set ℂ := {z | -(1/2) < z.re ∧ z.re < 3/2}

variable {l : ℝ} {z : ℂ}

def Bulk.Wide (P : Bulk l) : Prop := AnalyticOnNhd ℂ P.φ wideBand

theorem Factor.Field.wide (F : Factor.Field) (hl : 0 ≤ l) (hl' : l < π/2) (h : F.Boundary l) :
    (F.bulk hl hl' h).Wide := by
  intro z hz
  have hw : Factor.curve z ∈ Factor.region := by
    obtain ⟨ha,hb⟩ := hz
    simp [Factor.region,Factor.curve]
    nlinarith [sq_nonneg z.im]
  exact (F.analytic _ hw).comp
    (show AnalyticAt ℂ Factor.curve z by unfold Factor.curve;fun_prop)

theorem Factor.normalization_wide (hl : 0 ≤ l) (hl' : l < π/2) : (normalization hl hl').Wide := by
  by_cases h : l = 0
  · subst l
    simpa [normalization,four] using (Field.single (le_refl 1)).wide le_rfl (by positivity) Field.rational
  have hp := lt_of_le_of_ne hl (Ne.symm h)
  simpa [normalization,h] using (sineField hp hl').wide hl hl' (sine_boundary hp hl')

namespace RowLine

variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  (L : RowLine C (finRotate n)) (P : Bulk l)

def bare (z : ℂ) := L.entireValue l z * Complex.exp (-(n:ℂ)*P.φ z)

def twice (z : ℂ) :=
  L.value ((shift (finRotate n)).map Complex.ofReal) * L.bare P z ^ 2

def correctedPair (z : ℂ) :=
  L.value ((shift (finRotate n)).map Complex.ofReal) * L.reduced P z ^ 2

omit [Nonempty C] in
theorem bare_analytic (h : P.Wide) (hz : z ∈ wideBand) :
    AnalyticAt ℂ (L.bare P) z :=
  ((L.entire_diff l).analyticAt z).mul
    ((analyticAt_const.mul (h z hz)).cexp)

omit [Nonempty C] in
theorem twice_analytic (h : P.Wide) (hz : z ∈ wideBand) :
    AnalyticAt ℂ (L.twice P) z :=
  analyticAt_const.mul ((L.bare_analytic P h hz).pow _)

omit [Nonempty C] in
theorem bare_reduced (z : ℂ) :
    L.bare P z = L.reduced P z * Complex.exp (correction C n z) := by
  rw [bare,reduced,mul_assoc, ← Complex.exp_add,sub_add_cancel]

omit [Nonempty C] in
theorem twice_pair (z : ℂ) :
    L.twice P z = L.correctedPair P z * Complex.exp (2 * correction C n z) := by
  rw [twice,L.bare_reduced P,correctedPair,mul_pow,← Complex.exp_nat_mul,Nat.cast_ofNat,mul_assoc]

theorem bare_reflection (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ band) :
    L.bare P (reflect z) = L.value ((shift (finRotate n).symm).map Complex.ofReal) *
      star (L.bare P z) := by
  rw [L.bare_reduced P,L.bare_reduced P,L.reduced_reflection P hq hl hl' hz,
    correction_reflect, star_mul,Complex.star_def,Complex.exp_conj]
  ring

theorem corrected_reflect (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ band) :
    L.correctedPair P z = L.reduced P z * star (L.reduced P (reflect z)) := by
  rw [correctedPair, L.reduced_reflection P hq hl hl' hz, star_mul, star_star]
  rw [L.physical_shift_exp,L.shift_exp,Complex.star_def,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  ring

theorem corrected_centre (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    L.correctedPair P (1/2) = (↑(‖L.reduced P (1/2)‖^2:ℝ):ℂ) := by
  rw [L.corrected_reflect P hq hl hl' centre_band,
    show reflect (1/2) = 1/2 by simp [reflect];ring,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem corrected_norm (z : ℂ) :
    ‖L.correctedPair P z‖ = ‖L.reduced P z‖^2 := by
  rw [correctedPair,norm_mul,L.shift_norm,one_mul,norm_pow]

omit [Nonempty C] in
theorem bare_zero (hl : 0 ≤ l) (hl' : l < π/2) : L.bare P 0 = 1 := by
  simp [bare,L.entire_zero hl hl',P.zero]

def rate : ℝ := 2 * (n * P.slope - L.initial l) / π

omit [Nonempty C] in
theorem bare_deriv (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (L.bare P) (-(↑(π*L.rate P/2:ℝ):ℂ)) 0 := by
  convert (L.entire_deriv hl hl').mul (P.deriv.const_mul (-(n:ℂ))).cexp using 1
  · rfl
  simp [L.entire_zero hl hl',P.zero,rate]
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring

omit [Nonempty C] in
theorem twice_deriv (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (L.twice P) (-(↑(π*L.rate P:ℝ):ℂ) * L.twice P 0) 0 := by
  convert ((L.bare_deriv P hl hl').pow 2).const_mul
    (L.value ((shift (finRotate n)).map Complex.ofReal)) using 1
  · rfl
  simp [twice,L.bare_zero P hl hl']
  ring

end RowLine

end Quench.Potts
end
