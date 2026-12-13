module

public import Quench.Potts.RowPhase

/-!
# The lattice dispersion estimate, with derivatives to every fixed order
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Interpolation Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l m B : ℝ}
  {L : RowLine C (finRotate n)} {Ω : Vacuum (finRotate n) C} {P : Bulk l}
  {z : ℂ}

/-- The inverse correlation length at the square point. Its use as
a real quantity requires the square eigenvalue to be nonzero. -/
def RowLine.distance (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C) (l : ℝ) :=
  - log (L.square Ω l)

namespace Phase

variable (F : Phase L Ω l m B)

theorem exp_centre (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    exp (F.g (1/2)).re = L.square Ω l := by
  have h := congrArg norm (F.value _ (Cubic.centre_mem F.range))
  rw [Complex.norm_exp,L.pairRow_centre Ω hq hl hl',
    Complex.norm_of_nonneg (L.square_nonneg Ω l)] at h
  exact h

theorem centre_value (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    F.g (1/2) = -(L.distance Ω l : ℂ) := by
  rw [RowLine.distance,← F.exp_centre hq hl hl',log_exp]
  apply Complex.ext <;> simp only [Complex.ofReal_neg,neg_neg,Complex.ofReal_re,Complex.ofReal_im,F.centre]

include F in
theorem square_pos (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    0 < L.square Ω l := by rw [← F.exp_centre hq hl hl'];exact exp_pos _

include F in
theorem distance_gap (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    |L.distance Ω l - L.gap Ω l| ≤ 2 * bound B * m^3 := by
  have he := F.cubic _ (Cubic.centre_mem F.range)
  rw [F.centre_value hq hl hl',RowLine.leading_centre,neg_sub_neg,norm_sub_rev,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

theorem analytic_error : AnalyticOnNhd ℂ (fun z => F.g z - L.leading Ω l z) (compact (B+1)) :=
  fun w hw => (F.analytic w hw).sub (RowLine.leading_analytic w)

theorem derivative (hz : z ∈ band) (hi : |z.im| ≤ B) (k : ℕ) :
    ‖iteratedDeriv k (fun w => F.g w - L.leading Ω l w) z‖ ≤
      k.factorial * (2 * bound B * m^3) / (1/16:ℝ)^k :=
  compact_deriv hz (by linarith) F.analytic_error F.cubic k

end Phase

namespace Calibrated

variable (D : Calibrated C P) (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)

include D

theorem dispersion (hn : 0 < n) (hm : 1/(n:ℝ) ≤ m) (hr : m ≤ radius 0)
    (he : L.gap Ω l ≤ m ∨ 1-L.square Ω l ≤ m) :
    0 < L.square Ω l ∧ |L.distance Ω l - L.gap Ω l| ≤ 2 * bound 0 * m^3 := by
  obtain ⟨F⟩ := D.phase L Ω hn le_rfl hm hr he
  exact ⟨F.square_pos D.count D.ang D.acute,F.distance_gap D.count D.ang D.acute⟩

/-- A level near the vacuum, measured either by the normalized row pair
or by the Hamiltonian, has the same linear dispersion with cubic error. -/
theorem cubic (hn : 0 < n) (hb : 0 ≤ B) (hm : 1/(n:ℝ) ≤ m) (hr : m ≤ radius B)
    (he : L.gap Ω l ≤ m ∨ (0 < L.square Ω l ∧ L.distance Ω l ≤ m)) :
    0 < L.square Ω l ∧ |L.distance Ω l - L.gap Ω l| ≤ 2 * bound B * m^3 ∧
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (compact (B+1)) ∧
      (∀ z ∈ compact (B+1), Complex.exp (g z) = L.pairRow Ω l z) ∧
      (g (1/2)).im = 0 ∧
      ∀ z ∈ band, |z.im| ≤ B → ∀ k : ℕ,
        ‖iteratedDeriv k (fun w => g w - L.leading Ω l w) z‖ ≤
          k.factorial * (2 * bound B * m^3) / (1/16:ℝ)^k := by
  have hv : L.gap Ω l ≤ m ∨ 1-L.square Ω l ≤ m :=
    he.imp_right fun h => (show 1-L.square Ω l ≤ L.distance Ω l by
      rw [RowLine.distance];linarith [log_le_sub_one_of_pos h.1]).trans h.2
  obtain ⟨F⟩ := D.phase L Ω hn hb hm hr hv
  exact ⟨F.square_pos D.count D.ang D.acute,F.distance_gap D.count D.ang D.acute,F.g,
    F.analytic,F.value,F.centre,fun _ hz hi k => F.derivative hz hi k⟩

end Calibrated

end Quench.Potts
end
