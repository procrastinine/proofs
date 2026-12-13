module

public import Quench.Three.Contour.Domain
public import Quench.Three.Contour.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Logarithms on a rectangle and at individual endpoints

A logarithm at one point can be continued locally by taking the log
of the quotient by its value there. Two such choices have locally
constant difference. A holomorphic function without zeros has a single
logarithm on a rectangular domain.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

structure BranchAt (f A : ℂ → ℂ) (z : ℂ) : Prop where
  diff : DifferentiableAt ℂ A z
  lifts : ∀ᶠ w in 𝓝 z, exp (A w) = f w

variable {f g A B : ℂ → ℂ} {z a : ℂ} {U : Set ℂ}

namespace BranchAt

theorem eq (h : BranchAt f A z) : exp (A z) = f z := h.lifts.self_of_nhds

theorem ne (h : BranchAt f A z) : f z ≠ 0 := h.eq ▸ exp_ne_zero _

theorem function_deriv (h : BranchAt f A z) : HasDerivAt f (f z * deriv A z) z := by
  rw [← h.eq]
  exact h.diff.hasDerivAt.cexp.congr_of_eventuallyEq (h.lifts.mono fun _ h => h.symm)

theorem hasDeriv (h : BranchAt f A z) : HasDerivAt A (deriv f z / f z) z := by
  rw [h.function_deriv.deriv,mul_div_cancel_left₀ _ h.ne]
  exact h.diff.hasDerivAt

theorem of_value (hf : DifferentiableAt ℂ f z) (ha : exp a = f z) :
    BranchAt f (fun w => a + log (f w / f z)) z := by
  have hn : f z ≠ 0 := ha ▸ exp_ne_zero _
  refine ⟨((hf.div_const _).clog (by rw [div_self hn]; exact one_mem_slitPlane)).const_add _,?_⟩
  filter_upwards [hf.continuousAt.eventually_ne hn] with w hw
  rw [exp_add,ha,exp_log (div_ne_zero hw hn),mul_div_cancel₀ _ hn]

theorem principal (hf : DifferentiableAt ℂ f z) (hz : f z ∈ slitPlane) :
    BranchAt f (fun w => log (f w)) z := by
  have hn := slitPlane_ne_zero hz
  exact ⟨hf.clog hz,(hf.continuousAt.eventually_ne hn).mono fun _ h => exp_log h⟩

theorem const (a : ℂ) (z : ℂ) : BranchAt (fun _ => exp a) (fun _ => a) z :=
  ⟨differentiableAt_const _,Eventually.of_forall fun _ => rfl⟩

theorem add (h : BranchAt f A z) (h' : BranchAt g B z) :
    BranchAt (fun w => f w * g w) (fun w => A w + B w) z := by
  refine ⟨h.diff.add h'.diff, ?_⟩
  filter_upwards [h.lifts,h'.lifts] with w ha hb
  rw [exp_add,ha,hb]

theorem sub (h : BranchAt f A z) (h' : BranchAt g B z) :
    BranchAt (fun w => f w / g w) (fun w => A w - B w) z := by
  refine ⟨h.diff.sub h'.diff, ?_⟩
  filter_upwards [h.lifts,h'.lifts] with w ha hb
  rw [exp_sub,ha,hb]

theorem comp (h : BranchAt f A (g z)) (hg : DifferentiableAt ℂ g z) :
    BranchAt (f ∘ g) (A ∘ g) z := ⟨h.diff.comp z hg,hg.continuousAt.eventually h.lifts⟩

theorem congr (h : BranchAt f A z) (hg : f =ᶠ[𝓝 z] g) : BranchAt g A z :=
  ⟨h.diff,(h.lifts.and hg).mono fun _ e => e.1.trans e.2⟩

theorem gap (h : BranchAt f A z) (h' : BranchAt f B z) :
    ∀ᶠ w in 𝓝 z, A w - B w = A z - B z := by
  let F := fun w => (A w - B w) - (A z - B z)
  have hc : ContinuousAt (fun w => (F w).im) z :=
    continuous_im.continuousAt.comp ((h.diff.continuousAt.sub h'.diff.continuousAt).sub_const _)
  have hz : (F z).im ∈ Ioo (-Real.pi) Real.pi := by simp [F,Real.pi_pos]
  filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hz),h.lifts,h'.lifts] with w hw ha hb
  have he : exp (F w) = exp 0 := by
    unfold F
    rw [exp_sub,exp_sub,exp_sub,ha,hb,h.eq,h'.eq,div_self h.ne,
      div_self (show f w ≠ 0 from ha ▸ exp_ne_zero _),div_one,exp_zero]
  exact sub_eq_zero.mp (exp_inj_of_neg_pi_lt_of_le_pi hw.1 hw.2.le
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) he)

end BranchAt

theorem Rectangular.logarithm (h : Rectangular U) (hf : DifferentiableOn ℂ f U)
    (hne : ∀ z ∈ U, f z ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A U ∧ ∀ z ∈ U, exp (A z) = f z := by
  by_cases he : U.Nonempty
  · obtain ⟨z,hz⟩ := he
    obtain ⟨A,hA,hd⟩ := (h.exact ((hf.deriv h.opens).div hf hne)).with_val_at z (log (f z))
    have ha : DifferentiableOn ℂ A U := fun _ hv => (hd _ hv).differentiableAt.differentiableWithinAt
    refine ⟨A,ha.analyticOnNhd h.opens,?_⟩
    let F := fun w => f w / exp (A w)
    have hF (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
      have h₁ := (hf.differentiableAt (h.opens.mem_nhds hw)).hasDerivAt
      have h₂ := (hd _ hw).cexp
      convert h₁.div h₂ (exp_ne_zero _) using 1
      rw [Pi.div_apply]
      field_simp [hne w hw]
      ring
    intro w hw
    have h₀ : F w = F z := h.opens.is_const_of_deriv_eq_zero h.convex.isPreconnected
      (fun _ h => (hF _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (hF _ h).deriv) hw hz
    unfold F at h₀
    rw [hA,exp_log (hne _ hz),div_self (hne _ hz),div_eq_one_iff_eq (exp_ne_zero _)] at h₀
    exact h₀.symm
  exact ⟨0,fun _ hx => (he ⟨_,hx⟩).elim,fun _ hx => (he ⟨_,hx⟩).elim⟩

end Quench.Potts.Contour
end
