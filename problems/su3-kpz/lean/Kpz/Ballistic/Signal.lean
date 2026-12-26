import Kpz.Ballistic.Atom

/-!
# Measuring the overlap with the physical spectrum

The Gibbs comparison bounds a physical observation with the register
attached by its standard deviation on the open chain. For an
integrated current on the central block, this gives a bound in terms
of the response at zero momentum.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder Kpz.Singlet

lemma block_size (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hq : qᴴ = q)
    (hχ : 0 < G.susceptibility q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ᶠ r : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ t →
      deviation (fieldEnergy η β ψ (volume r)) 1
        (drift (η.HZ 0 (volume r+1)) (blockCurrent η q r) s) ≤
        C * (r:ℝ)^2 * amplitude (G.charge q hc hχ).spectrum.symm t := by
  obtain ⟨S,C,hS,hC,h⟩ := current_size G hc hχ hq
  refine ⟨Real.sqrt C,by positivity,fun t ht => ?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (S*t))]
    with r hr hrt s hs hst
  have he := hr t 0 (strip (radius r+1) (r^4)) ht hrt le_rfl (by exact Subset.rfl)
    (by rw [strip_card,add_zero]) s hs hst
  rw [mul_zero,add_zero,Nat.cast_pow] at he
  refine (Real.le_sqrt_of_sq_le he).trans_eq ?_
  rw [Real.sqrt_mul hC.le,mul_assoc ((r:ℝ)^4),Real.sqrt_mul (by positivity),
    show (r:ℝ)^4 = ((r:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity),mul_assoc]
  rfl

namespace Jet
variable (J : Jet η R)

lemma block_evolution (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (hs : J.Sufficient ψ Q)
    (G : GibbsLimit η β ψ) (hχ : 0 < G.susceptibility q) :
    let X := (G.charge q hq.physical.conserved hχ).spectrum.symm
    ∃ A V : ℝ, 0 < A ∧ 0 < V ∧ ∀ t : ℝ, 1 ≤ t → ∀ᶠ r : ℕ in atTop,
      t * ‖J.currentPair β P ψ (volume r) (blockCurrent η q r)‖ ≤
        (A * (r:ℝ)^2 * amplitude X t) * (V * (r:ℝ)^2) +
        (A * (r:ℝ)^2 * amplitude X t * (‖J.E true‖+‖J.E false‖) + V * (r:ℝ)^2) * t := by
  intro X
  obtain ⟨C,hC,hc⟩ := block_size G hq.physical.conserved hq.physical.herm hχ
  obtain ⟨D,hD,hd⟩ := physical_size η β hp.physical.herm (J.field_herm hp.aux β false) false
  obtain ⟨V,hV,hv⟩ := J.extensive_size hp hs β
  refine ⟨D*C,5*V,by positivity,by positivity,fun t ht => ?_⟩
  have ht₀ := zero_le_one.trans ht
  filter_upwards [hc t ht,drift_local η q (J.C false) ht₀,eventually_ge_atTop 1]
    with r hr hl hr₁
  refine J.integrated hp β (window_herm η hq.physical.herm _ _ _) ht₀ ?_ ?_ hl
  · exact (hv _).trans ((mul_le_mul_of_nonneg_left (root_volume hr₁) hV.le).trans_eq (by ring))
  · intro s hs' hst
    refine (hd _ _).trans ((mul_le_mul_of_nonneg_left (hr s hs' hst) hD.le).trans_eq ?_)
    simp only [X,mul_assoc]

end Jet

end Kpz.Ballistic
