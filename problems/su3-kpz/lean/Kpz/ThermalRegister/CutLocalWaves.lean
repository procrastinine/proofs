import Kpz.ThermalRegister.CutCurrentPrimitive
import Kpz.ThermalRegister.CutRealLocalization
import Kpz.ThermalTransport.TimeLimit

/-!
# Localizing current averages in real and imaginary time

The real-time integral starts at a radius proportional to the duration.
The imaginary-time average at a fixed inverse temperature is approximable
from radius one, so its primitive has uniformly bounded finite waves.
-/

noncomputable section

open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

theorem source_packets (J : Obs d 2) {w : ℝ → ℂ} (hw : UnitWeight w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k L, ‖G.equilibrium.packet k L (G.sourceLimit J hw)‖ ≤ D := by
  have ha : G.ApproximableFrom 1 1 (sourcePrice η β J 2) (1/2) (G.sourceLimit J hw) := by
    intro n hn
    rw [one_mul]
    exact ⟨_,source_support η β J w n,G.source_error J hw (q:=2) le_rfl hn⟩
  exact ha.uniform le_rfl (sourcePrice_nonneg _ _ _ (by norm_num)) (by norm_num) (by norm_num)

theorem primitive_packets (q : One d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k L, ‖G.equilibrium.packet k L (G.currentPrimitive q)‖ ≤ D := by
  obtain ⟨D,hD,he⟩ := G.source_packets (η.jcur2 q) UnitWeight.first
  refine ⟨‖-(β:ℂ)‖ * D,by positivity,fun k L => ?_⟩
  rw [currentPrimitive,map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (he k L) (norm_nonneg _)

theorem current_cone (q : One d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T : ℝ} {W : ℕ}, 1 ≤ T → C*T ≤ W →
      G.ApproximableFrom W 2 (T*C) (3/4)
        (timeSum G.form.U T (G.form.embed (spinCurrent η q))) := by
  obtain ⟨C,hC,he⟩ := G.integral_localization (η.jcur2 q)
  refine ⟨C,hC,?_⟩
  intro T W hT hW n hn
  have ht := zero_le_one.trans hT
  have hw : 1 ≤ W := by exact_mod_cast
    (show (1:ℝ) ≤ W from hT.trans ((le_mul_of_one_le_left ht hC).trans hW))
  obtain ⟨v,hv,hu⟩ := he n T (by
    rw [abs_of_nonneg ht]
    exact hW.trans (Nat.cast_le.mpr hn))
  rw [abs_of_nonneg ht,norm_sub_rev,← mul_assoc] at hu
  exact ⟨v,hv.grow (by omega),hu⟩

end Kpz.ThermalTransport.GibbsLimit
