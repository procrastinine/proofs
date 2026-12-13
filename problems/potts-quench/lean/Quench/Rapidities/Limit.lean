module

public import Quench.Rapidities.Boundary
public import Quench.Rapidities.Weak
public import Quench.Rapidities.WeakPair

/-!
# The finite-size correction along a converging sequence of twists
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

def bareTerm (ξ : ℝ → ℝ) (u : Fin n → ℝ) :=
  2*(n:ℝ) * (∑ j, ξ (u j) - 2*(n:ℝ)*(∫ x, ξ x * density x))

def twistTerm (m c : ℝ) := π*(1/12 - (1-m)*c^2)

namespace Fills

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {U : (i : ι) → Fin (N i) → ℝ}
  {Z : ι → ℝ → ℝ} {C : ι → ℝ}
variable (h : Fills ξ K R l N U Z C) (g : CriticalKernel ξ K R m)

variable [l.IsCountablyGenerated]

include h g

theorem remainder_limit (hc : Tendsto C l (𝓝 c)) :
    Tendsto (fun i => ∫ x, tau x * (remainder R (discrepancy (U i) (Z i)) x *
      deviation (U i) (Z i) (C i) x)) l (𝓝 (m*c^2)) := by
  have hd : ∀ᶠ i in l, Measurable (discrepancy (U i) (Z i)) ∧
      ∀ x, ‖discrepancy (U i) (Z i) x‖ ≤ 1 := by
    filter_upwards [h.roots,h.twists] with i hi ht
    exact ⟨hi.measurable_D,hi.bound_D ht⟩
  have h₁ := oneMark_limit g.kernel_integrable hd (fun _ hf => h.shifted g hc hf)
  have h₂ := twoMarks_limit g.kernel_integrable hd (fun _ hf => h.shifted g hc hf)
  have hl := (h₂.div_const 2).sub (hc.mul h₁)
  rw [g.kernel_mass,show -2*m*c^2/2 - c*(-2*m*c) = m*c^2 by ring] at hl
  refine hl.congr' ?_
  filter_upwards [h.roots,h.twists] with i hi ht
  exact (g.symmetrize hi ht).symm

/-- A moving twist contributes only through its limit. This includes interior
twists tending to either forbidden-loop endpoint. -/
theorem bare_limit (hc : Tendsto C l (𝓝 c)) :
    Tendsto (fun i => bareTerm ξ (U i)) l (𝓝 (twistTerm m c)) := by
  have he := ((((h.second g pulse_integrable).div_const 2).sub (hc.pow 2)).add
    (h.remainder_limit g hc)).const_mul π
  rw [pulse_mass,show π * (2/12/2 - c^2 + m*c^2) = twistTerm m c by unfold twistTerm;ring] at he
  refine he.congr' ?_
  filter_upwards [h.roots,h.twists] with i hi ht
  exact (g.correction hi ht).symm

theorem error_limit (hc : Tendsto C l (𝓝 c)) :
    Tendsto (fun i => bareTerm ξ (U i) - twistTerm m (C i)) l (𝓝 0) := by
  have h₀ : Continuous (twistTerm m) := by unfold twistTerm;fun_prop
  simpa only [sub_self,Function.comp_apply] using (h.bare_limit g hc).sub (h₀.continuousAt.tendsto.comp hc)

end Fills

end Quench.Bethe
end
