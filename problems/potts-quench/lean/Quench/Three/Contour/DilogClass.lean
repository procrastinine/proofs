module

public import Quench.Three.Contour.DilogCore

/-!
# The logarithmic dilogarithm including both endpoint choices

For exp A = 1−X and exp B = X, the derivative of the class below
is A dB. Its two expressions agree because the discrepancy is a
product of two branch differences. This description is global on
the complement of zero and one.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

def J (X A B : ℂ) := if X.re < 1 then res (li X + (A-log (1-X))*B)
  else res (-li (1-X)+log X*A+offset)

variable {X A B A' B' : ℂ}

theorem J_left (h : X.re < 1) : J X A B = res (li X + (A-log (1-X))*B) :=
  ite_eq_left h

theorem J_right (h : 0 < X.re) (ha : exp A = 1-X) (hb : exp B = X) :
    J X A B = res (-li (1-X)+log X*A+offset) := by
  by_cases he : X.re < 1
  · rw [J_left he, ← sub_eq_zero, ← map_sub]
    have hr := reflection (show X ∈ bridge from ⟨h,he⟩)
    rw [show li X + (A-log (1-X))*B - (-li (1-X)+log X*A+offset) =
      (A-log (1-X))*(B-log X) by linear_combination hr]
    exact res_change (ha.trans (exp_log (left_ne he)).symm)
      (hb.trans (exp_log (slitPlane_ne_zero (right_slit h))).symm)
  exact ite_eq_right he

theorem J_change (ha : exp A = 1-X) (hb : exp B = X)
    (ha' : exp A' = 1-X) (hb' : exp B' = X) :
    J X A' B' = J X A B + res ((A'-A)*B) := by
  by_cases he : X.re < 1
  · rw [J_left he, J_left he, ← map_add, ← sub_eq_zero, ← map_sub,
      show li X + (A'-log (1-X))*B' - (li X + (A-log (1-X))*B + (A'-A)*B)
      = (A'-log (1-X))*(B'-B) by ring]
    exact res_change (ha'.trans (exp_log (left_ne he)).symm) (hb'.trans hb.symm)
  have hp : 0 < X.re := by linarith
  rw [J_right hp ha' hb', J_right hp ha hb, ← map_add, ← sub_eq_zero, ← map_sub,
    show -li (1-X)+log X*A'+offset - (-li (1-X)+log X*A+offset + (A'-A)*B)
    = (A'-A)*(log X-B) by ring]
  exact res_change (ha'.trans ha.symm)
    ((exp_log (slitPlane_ne_zero (right_slit hp))).trans hb.symm)

section

variable {X A B : ℂ → ℂ} {z : ℂ}

theorem J_deriv_left (ha : BranchAt (fun w => 1-X w) A z) (hb : BranchAt X B z)
    (h : (X z).re < 1) :
    HasLocalDeriv (fun w => J (X w) (A w) (B w)) (A z*deriv B z) z := by
  have hx := hb.function_deriv
  have hl := (hx.const_sub (1:ℂ)).clog (left_slit h)
  have hm : HasDerivAt (fun w => A w - log (1-X w)) 0 z := by
    have hh := ha.hasDeriv
    rw [(hx.const_sub (1:ℂ)).deriv] at hh
    have h₀ := hh.sub hl
    rw [sub_self] at h₀
    exact h₀
  have hd := (HasDerivAt.comp z (li_deriv_ne h hb.ne) hx).add (hm.mul hb.diff.hasDerivAt)
  have hd' : HasDerivAt (fun w => li (X w) + (A w-log (1-X w))*B w) (A z*deriv B z) z := by
    convert hd using 1
    · rfl
    field_simp [hb.ne]
    ring
  refine (HasLocalDeriv.of_deriv hd').congr ?_
  filter_upwards [(continuous_re.continuousAt.comp hx.continuousAt).eventually
    (gt_mem_nhds h)] with w hw
  exact J_left hw

theorem J_deriv_right (ha : BranchAt (fun w => 1-X w) A z) (hb : BranchAt X B z)
    (h : 0 < (X z).re) :
    HasLocalDeriv (fun w => J (X w) (A w) (B w)) (A z*deriv B z) z := by
  have hx := hb.function_deriv
  have hl := hx.clog (right_slit h)
  have hd₁ := li_deriv_ne (right_left h) ha.ne
  rw [sub_sub_cancel] at hd₁
  have hh := ha.hasDeriv
  rw [(hx.const_sub (1:ℂ)).deriv] at hh
  have hd := ((HasDerivAt.comp z hd₁ (hx.const_sub (1:ℂ))).neg.add (hl.mul hh)).add_const offset
  have hd' : HasDerivAt (fun w => -li (1-X w) + log (X w)*A w + offset) (A z*deriv B z) z := by
    convert hd using 1
    · rfl
    field_simp [hb.ne,show 1-X z ≠ 0 from ha.ne]
    ring
  refine (HasLocalDeriv.of_deriv hd').congr ?_
  filter_upwards [(continuous_re.continuousAt.comp hx.continuousAt).eventually
    (lt_mem_nhds h),ha.lifts,hb.lifts] with w hw ha hb
  exact J_right hw ha hb

theorem J_deriv (ha : BranchAt (fun w => 1-X w) A z) (hb : BranchAt X B z) :
    HasLocalDeriv (fun w => J (X w) (A w) (B w)) (A z*deriv B z) z := by
  by_cases h : (X z).re < 1
  · exact J_deriv_left ha hb h
  exact J_deriv_right ha hb (by linarith)

end

end Quench.Potts.Contour
end
