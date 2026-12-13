module

public import Quench.Potts.RowSeparation

/-!
# Bounded partition functions at every fixed positive thermal aspect ratio
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

/-- Partition function at time t in units of the inverse speed,
with the energy of the finite ring ground state subtracted. -/
def heatSize (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (l : ℝ) (n : ℕ) (t : ℝ) :=
  trace (heat (finRotate n) (ringVacuum C n).energy (t / velocity l) (C := C))

theorem heatSize_pos (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (l : ℝ) (n : ℕ) (t : ℝ) : 0 < heatSize C l n t :=
  heat_trace_pos _ _ _

namespace TorusBound

variable (H : TorusBound C P)

theorem compact (ha : 0 < a) (b : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hen : Even n) (hem : Even m) (h₁ : a*n ≤ (m:ℝ)) (h₂ : (m:ℝ) ≤ b*n)
    (hz : z.re = 1/2) (hy : |z.im| ≤ H.height) :
    rectangleTrace C P n m z ≤ exp (H.growth*b + H.growth/a) * H.bound := by
  refine (H.estimate hn hm hen hem z hz hy).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add ?_ ?_)) H.bound_pos.le)
  · rw [div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ H.nonneg
  rw [div_le_div_iff₀ (by positivity) ha,mul_assoc,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left h₁ H.nonneg

include D H in
theorem heat_even (ha : 0 < a) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ t : ℝ, a*n ≤ t → heatSize C l n t ≤ U := by
  let K := rectangleFactor H.height
  have hk : 0 < K := rectangleFactor_pos H.positive
  let r := a/(2*K)
  have hr : 0 < r := by unfold r; positivity
  let B := exp (H.growth*(2*r) + H.growth/r) * H.bound
  have hp : 0 < B := mul_pos (exp_pos _) H.bound_pos
  refine ⟨exp (a*penalty C) * B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,even_height hr] with n hn h
  obtain ⟨m,hm,hem,h₁,h₂⟩ := h
  intro hen t ht
  have hj : rectangleTime H.height m ≤ a*n := by
    rw [rectangleTime_eq]
    refine (mul_le_mul_of_nonneg_left h₂ hk.le).trans_eq ?_
    unfold r
    field_simp
  refine (RowSpectrum.heat_mono (ringVacuum C n) D.ang D.acute (hj.trans ht)).trans ?_
  have he : ∀ z : ℂ, z.re = 1/2 → |z.im| ≤ H.height → rectangleTrace C P n m z ≤ B :=
    fun _ hz hy => H.compact hr _ hn hm hen hem h₁ h₂ hz hy
  refine (D.heat_bound (ringVacuum C n) hn H.positive hp.le he).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hp.le)
  rw [div_le_iff₀ (by positivity),mul_right_comm a]
  exact mul_le_mul_of_nonneg_right hj (penalty_nonneg C)

end TorusBound

end Quench.Potts
end
