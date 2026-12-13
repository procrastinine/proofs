module

public import Quench.Rapidities.Boundary
public import Quench.Rapidities.Convolution

/-!
# The constant in the dressed phase
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem count_top (u : Fin n → ℝ) :
    ∀ᶠ x in atTop, count u x = (n:ℝ)/2 := by
  filter_upwards [eventually_all.mpr (fun i => eventually_ge_atTop (u i))] with x hx
  simp [count,hx]
  ring

theorem count_bot (u : Fin n → ℝ) :
    ∀ᶠ x in atBot, count u x = -(n:ℝ)/2 := by
  filter_upwards [eventually_all.mpr (fun i => eventually_lt_atBot (u i))] with x hx
  simp [count,fun i => (hx i).not_ge];ring

namespace CriticalKernel

variable (g : CriticalKernel ξ K R m) (h : Filled ξ K R u z c)

include g

theorem resolvent_tail (x y : ℝ) :
    (∫ t in Ioi x, deriv R (t-y)) = -R (x-y) := by
  have ht : Tendsto R atTop (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun s _ => (g.smooth s).hasDerivAt)
    g.derivative.integrableOn g.resolvent.integrableOn
  have hl : Tendsto (fun t => t-y) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => (g.smooth (t-y)).hasDerivAt.comp_sub_const t y)
    (g.derivative.comp_sub_right _).integrableOn (ht.comp hl),zero_sub]

theorem convolution_tail {D : ℝ → ℝ} (hd : Integrable D) (x : ℝ) :
    (∫ t in Ioi x, remainder R D t) = -(∫ y, R (x-y) * D y) := by
  have hi := (convolution_integrable g.derivative hd).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := Set.Ioi x)) le_rfl)
  unfold remainder
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  simp only [integral_mul_const,g.resolvent_tail,neg_mul,integral_neg]

include h

theorem counting_top : Tendsto z atTop (𝓝 ((n:ℝ)/2)) := by
  have hl : Tendsto (count u) atTop (𝓝 ((n:ℝ)/2)) :=
    tendsto_const_nhds.congr' ((count_top u).mono fun _ ht => ht.symm)
  simpa only [discrepancy,zero_add,sub_add_cancel] using (g.discrepancy_top h).add hl

/-- The constant of integration is fixed at the right-hand end. -/
theorem dressed_phase (x : ℝ) :
    z x = 2*(n:ℝ)*cumulative x + ∫ y, R (x-y) * discrepancy u z y := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
    (fun t _ => (h.diff t).hasDerivAt) (g.phase_integrable h).integrableOn (g.counting_top h)
  simp_rw [h.slope] at he
  rw [integral_add (density_integrable.const_mul _).integrableOn
    (g.remainder_integrable h).integrableOn,integral_const_mul,density_tail_eq,tail,
    g.convolution_tail h.tail] at he
  linarith

end CriticalKernel

end Quench.Bethe
end
