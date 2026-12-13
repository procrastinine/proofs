module

public import Quench.Matrices.TraceWeights
public import Quench.Potts.Rectangles.ObliqueDecay
public import Quench.Potts.RowTraceHeat

/-!
# Rotation and reduction of the Potts trace at oblique angles
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

open TraceBound

variable {Y d g : ℝ} {N : ℕ}

/-- At most one excitation-free line contributes to the full trace.
The bound measures energy from the bulk term, so rotation is exact. -/
def excitedBound (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (P : Bulk l)
    (z : ℂ) (d : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → Even n → ∀ L : RowLine C (finRotate n),
    0 < L.gap (ringVacuum C n) l → ‖L.bare P z‖^2 ≤ exp (-d/n)

theorem RowSpectrum.sum_eq (S : RowSpectrum C n) (D : Calibrated C P) (m : ℕ)
    (hz : z.re = 1/2) :
    rectangleTrace C P n m z = ∑ i, (‖(S.line i).bare P z‖^2)^m := by
  simp only [S.expansion D m hz,pow_mul]

include D in
theorem Calibrated.bounds (hN : 0 < N) (hd : 0 < d)
    (hz : z.re = 1/2) (hg : penalty C * exp (π*|z.im|) ≤ g)
    (hh : excitedBound C P z d N) :
    Bounds (fun n m => rectangleTrace C P n m z) (q C) g d N := by
  have hp : 0 ≤ g := (mul_nonneg (penalty_nonneg C) (exp_pos _).le).trans hg
  have hL {n : ℕ} (hn : 0 < n) (L : RowLine C (finRotate n)) : ‖L.bare P z‖^2 ≤ exp (g/n) :=
    (D.bare_bound L hn (Pressure.centre_band_of_re hz)).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right hg (by positivity)))
  refine ⟨Inversion.one_le_q,hp,hd,hN,fun hn hm => rectangle_rotate C P hn hm z,
    fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le,?_,?_,?_⟩
  · intro n m hn
    obtain ⟨S⟩ := row_spectrum C n
    rw [S.sum_eq D m hz]
    refine le_trans (sum_le_sum fun i _ => power_upper (sq_nonneg _) (hL hn (S.line i)) m) ?_
    simp [q]
  · intro n m k hn hm
    obtain ⟨S⟩ := row_spectrum C n
    rw [S.sum_eq D m hz,S.sum_eq D k hz,mul_sum]
    exact sum_le_sum fun i _ => power_rel hp (sq_nonneg _) (hL hn (S.line i)) hm
  intro n m k hn he hm
  have hn₀ := hN.trans_le hn
  obtain ⟨S⟩ := row_spectrum C n
  rw [S.sum_eq D m hz,S.sum_eq D k hz]
  exact sum_drop (E := fun i => (S.line i).gap (ringVacuum C n) l)
    (u := fun i => ‖(S.line i).bare P z‖^2) hd hn₀
    (S.ground_count (ringVacuum C n) D.ang D.acute)
    (fun _ => sq_nonneg _) (fun i => hL hn₀ (S.line i)) (fun i => hh n hn he (S.line i)) hm

end Quench.Potts
end
