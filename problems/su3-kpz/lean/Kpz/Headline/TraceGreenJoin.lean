import Kpz.Headline.TraceGreenDyadic

/-!
# The temporal window and the spatial finite difference

Translating one of the spatial windows and taking the difference
removes the leading Green term. The negative rapidity derivative
then cancels the linear term, leaving only the second-order remainder
and the flux at the largest width.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set

namespace Kpz.Headline.Static.Comparison
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Cut.Jet
open Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Transport Kpz.LaxFamily

variable {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {Q q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}
  {C : Cutoff} {B k M N e c x t h c' : ℝ}


namespace Green

variable {p : Response d} {L δ E : ℝ}

def errorAt (p : Response d) (C : Cutoff) (δ L : ℝ) :=
  testedFlux (move p δ) C 0 L-testedFlux p C 0 L-δ*testedFlux p C 1 L

omit [NeZero d] in
lemma formula_join (p : Response d) (C : Cutoff) (N h x : ℝ) (hh : 0 < h) :
    (formula p C N h (x+1/h) 0 0+formula p C N h (-1/h) 0 h)-
      formula p C N h x (-1) 0 = -(N^2/h)*errorAt p C (h*N) (h*N) := by
  simp only [formula,errorAt,mul_zero,move_zero,zero_mul,add_zero,mul_comm N h]
  field_simp
  ring

lemma upper_flux (p : Response d) (hc : Derivatives C) (hd : 100*(d:ℝ) ≤ L)
    (hδ : 0 ≤ δ) (hl : δ ≤ L) : |errorAt p C δ L| ≤ 108000000/L^2 := by
  have h₁ := flux_size (move p δ) hc hd 0
  have h₂ := flux_size p hc hd 0
  have h₃ := flux_size p hc hd 1
  have h₀ : 0 < L := by linarith [wide_lower hd]
  norm_num at h₁ h₂ h₃
  unfold errorAt
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg hδ]
  exact (add_le_add (add_le_add h₁ h₂)
    (mul_le_mul hl h₃ (abs_nonneg _) h₀.le)).trans_eq (by field_simp; ring)

lemma Controlled.error (hd : 2 ≤ d) (hc : Derivatives C)
    (hm : 100*(d:ℝ) ≤ δ) (hl : δ ≤ L) (he : 0 ≤ E) (hf : Controlled p δ L E) :
    |errorAt p C δ δ| ≤ (48000+390*log (4*L/δ))*E*δ^2+108000000/L^2 := by
  have h₁ := hf.secant hd C hm hl he
  have h₂ := upper_flux p hc (hm.trans hl) (by linarith [Nat.cast_nonneg (α:=ℝ) d]) hl
  have h₃ := abs_sub_le (errorAt p C δ δ) (errorAt p C δ L) 0
  rw [sub_zero,sub_zero] at h₃
  refine h₃.trans (add_le_add ?_ h₂)
  rw [errorAt,errorAt,sub_sub_sub_comm,←mul_sub,
    sub_sub_sub_comm (testedFlux (move p δ) C 0 δ)]
  exact h₁

lemma Controlled.join (hd : 2 ≤ d) (hc : Derivatives C)
    (hm : 100*(d:ℝ) ≤ h*N) (hl : h*N ≤ L) (he : 0 ≤ E) (hf : Controlled p (h*N) L E)
    (hh : 0 < h) (x : ℝ) :
    |(formula p C N h (x+1/h) 0 0+formula p C N h (-1/h) 0 h)-
      formula p C N h x (-1) 0| ≤
      (48000+390*log (4*L/(h*N)))*E*h*N^4 + 108000000*N^2/(h*L^2) := by
  rw [formula_join _ _ _ _ _ hh,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ N^2/h)]
  exact (mul_le_mul_of_nonneg_left (hf.error hd hc hm hl he) (by positivity)).trans_eq
    (by field_simp)

end Green
end Kpz.Headline.Static.Comparison
