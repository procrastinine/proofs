module

public import Quench.Potts.RowGround
public import Quench.Matrices.TraceComparison

/-!
# Comparison of the actual Potts heat trace with oblique torus traces
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

open TraceBound

variable {Y K : ℝ}

theorem window_band (hz : z ∈ TraceBound.window (1/2) Y) : z ∈ band :=
  ⟨hz.1,by linarith [hz.2.1]⟩

theorem edge_height (hz : z ∈ TraceBound.window (1/2) Y) : |z.im| ≤ Y :=
  abs_le.mpr hz.2.2

theorem RowLine.reduced_le_bare (L : RowLine C (finRotate n)) (P : Bulk l) (hz : z ∈ band) :
    ‖L.reduced P z‖ ≤ ‖L.bare P z‖ := by
  rw [L.bare_reduced P,norm_mul,Complex.norm_exp]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (correction_re C n hz))

theorem RowLine.deficit_gap (L : RowLine C (finRotate n)) (P : Bulk l)
    (hl : 0 ≤ l) (hl' : l < π/2) :
    L.deficit P = π/2 * L.gap Ω l + Ω.line.deficit P := by
  rw [L.deficit_eq P Ω,RowLine.gap,velocity]
  have hc := clock_pos hl hl'
  have hp := pi_pos
  field_simp

/-- A row-pair power m controls the heat trace at this time in units of
inverse velocity. The proportionality constant is independent of m and n. -/
def rectangleTime (Y : ℝ) (m : ℕ) := time (1/2) Y (2*m) * (π/2)

def rectangleFactor (Y : ℝ) := π / TraceBound.slope (1/2) Y

theorem rectangleTime_eq (Y : ℝ) (m : ℕ) :
    rectangleTime Y m = rectangleFactor Y * m := by
  unfold rectangleTime rectangleFactor time
  push_cast
  ring

theorem rectangleFactor_pos (hy : 0 < Y) : 0 < rectangleFactor Y :=
  div_pos pi_pos (slope_pos (by norm_num) hy)

namespace Calibrated

include D

theorem sum_heat (S : RowSpectrum C n) (hn : 0 < n) (hy : 0 < Y)
    (h : ∀ z : ℂ, z.re = 1/2 → |z.im| ≤ Y → rectangleTrace C P n m z ≤ K) :
    (∑ i, exp (-(time (1/2) Y (2*m) * (S.line i).deficit P))) ≤ K := by
  have he := TraceBound.power (a := 1/2) (Y := Y) (w := fun _ : Fin n → C => (1:ℝ))
    (D := fun i => (S.line i).deficit P) (f := fun i => (S.line i).reduced P)
    (C := K) (by norm_num) hy (fun _ => zero_le_one)
    (fun i _ hz => ((S.line i).reduced_diff P hn (window_band hz)).differentiableWithinAt)
    (fun i _ hz => (S.line i).reduced_contracts P hn D.count D.ang D.acute (window_band hz))
    (fun i => (S.line i).reduced_zero P D.ang D.acute)
    (fun i => (S.line i).reduced_deriv P hn D.ang D.acute) (2*m)
  simp only [one_mul] at he
  apply he
  intro z hz hx
  have hb := h z hx (edge_height hz)
  rw [S.expansion D m hx] at hb
  exact le_trans (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((S.line i).reduced_le_bare P (window_band hz)) _) hb

theorem heat_bound (hn : 0 < n) (hy : 0 < Y) (hk : 0 ≤ K)
    (h : ∀ z : ℂ, z.re = 1/2 → |z.im| ≤ Y → rectangleTrace C P n m z ≤ K) :
    trace (heat (finRotate n) Ω.energy (rectangleTime Y m / velocity l) (C := C)) ≤
      exp (rectangleTime Y m * ((q C - 1)/2) / n) * K := by
  obtain ⟨S⟩ := row_spectrum C n
  let t := time (1/2) Y (2*m)
  have hv := mul_le_mul_of_nonneg_left (Ω.deficit_le P hn D.count D.ang D.acute)
    (time_nonneg (by norm_num : (0:ℝ) < 1/2) hy (2*m))
  have hu : exp (t * Ω.line.deficit P) ≤ exp (rectangleTime Y m * ((q C - 1)/2) / n) := by
    rw [exp_le_exp,rectangleTime]
    exact hv.trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.sum_heat S hn hy h) (exp_pos _).le)
  rw [S.heat_trace Ω l _,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← exp_add,(S.line i).deficit_gap Ω P D.ang D.acute,rectangleTime,exp_le_exp]
  unfold t
  exact le_of_eq (by ring)

end Calibrated

end Quench.Potts
end
