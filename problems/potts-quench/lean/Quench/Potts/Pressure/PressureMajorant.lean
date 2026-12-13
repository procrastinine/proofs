module

public import Quench.Potts.Pressure.PressureLimit

/-!
# An upper comparison for the normalized vacuum on all multiples of a ring
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Vacuum

open Real Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {n m : ℕ}
  (Ω : Vacuum (finRotate n) C) (P : Bulk l) {z : ℂ}

def majorant (z : ℂ) : ℝ := log (‖amplitude l (1-z)‖^2) - (P.φ z).re +
  cost C ‖weight l z‖ * (2 - Ω.energy / n)

omit [Nonempty C] in
theorem majorant_continuous (hl : 0 ≤ l) (hl' : l < π/2)
    (hm : z ∈ Inversion.strip) (hb : z ∈ band) : ContinuousAt (Ω.majorant P) z := by
  have ha : ContinuousAt (fun w => amplitude l (1-w)) z :=
    (amplitude_diff _).continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have hc := ((ha.norm.pow 2).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (amplitude_ne hl hl' hm)))).sub
    (Complex.continuous_re.continuousAt.comp (P.diff z hb).continuousAt)
  have hw := (weight_diff hl hl' hm).continuousAt.norm
  exact hc.add ((hw.add (((hw.pow 2).const_mul (q C)).div_const 2)).mul_const _)

theorem majorant_le (hn : 0 < n) (hm : 0 < m) (hl : 0 ≤ l) (hl' : l < π/2)
    (Y : Vacuum (finRotate (m*n)) C) (hs : z ∈ Inversion.strip) (hb : z ∈ band) :
    ‖Y.line.reduced P z‖ ≤ exp (Ω.majorant P z * (↑(m*n):ℝ)) := by
  rw [RowLine.reduced_norm, Y.line.entire_eq hl hl' hs, norm_mul, norm_pow, Fintype.card_fin]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Y.line_bound (weight l z)) (by positivity)) (by positivity)) ?_
  have hp := norm_pos_iff.mpr (amplitude_ne hl hl' hs)
  rw [← exp_log (pow_pos hp (2*(m*n))), Real.log_pow, ← exp_add, ← exp_add, exp_le_exp,
    majorant, Real.log_pow, Fintype.card_fin]
  have hc : 0 ≤ cost C ‖weight l z‖ := by unfold cost q; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_left (energy_multiples hn hm Ω Y) hc
  have hq := correction_re C (m*n) hb
  push_cast
  rw [add_mul, mul_assoc (cost C _), sub_mul (2:ℝ) (Ω.energy / n), mul_comm (m:ℝ) (n:ℝ),
    ← mul_assoc (Ω.energy / n), div_mul_cancel₀ _ hn'.ne']
  linarith

theorem majorant_nonneg (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) : 0 ≤ Ω.majorant P x := by
  have he : (x:ℂ) ≠ 1/2 := by
    intro he
    have h := congrArg Complex.re he
    norm_num at h
    exact hx'.ne h
  have hs : (x:ℂ) ∈ Inversion.strip := strip_mem.mpr ⟨by simp; linarith, hx'.le⟩
  have hb : (x:ℂ) ∈ band := ⟨hx.le, show x ≤ 1 by linarith⟩
  let r (i : ℕ) := (i+1)*n
  have hr (i : ℕ) : 0 < r i := Nat.mul_pos (Nat.succ_pos _) hn
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ hn)) tendsto_id
  let F (i : ℕ) := (ringVacuum C (r i)).line.reduced P
  refine saturated_arc he F (fun i => (r i:ℝ)) (fun i => by exact_mod_cast hr i)
    (fun i => (ringVacuum C (r i)).reduced_centre P hl hl')
    (fun i z hz => (RowLine.reduced_diff _ _ (hr i)
      (centre_disc hx hx' hz)).differentiableWithinAt)
    (fun i z hz => RowLine.reduced_contracts _ _ (hr i) hq hl hl' (centre_disc hx hx' hz))
    ((P.centre_limit hl hl' (Pressure.matches P hq hl hl')).comp ht) (Ω.majorant_continuous P hl hl' hs hb) ?_
  have hm : ∀ᶠ z in 𝓝 (x:ℂ), z.re ∈ Set.Ioo 0 (1/2) :=
    Complex.continuous_re.continuousAt (isOpen_Ioo.mem_nhds ⟨hx,hx'⟩)
  filter_upwards [hm] with w hw i
  obtain ⟨h₁,h₂⟩ := hw
  exact Ω.majorant_le P hn (Nat.succ_pos i) hl hl' (ringVacuum C (r i))
    (strip_mem.mpr ⟨by linarith,h₂.le⟩) ⟨h₁.le,by linarith⟩

end Quench.Potts.Vacuum
end
