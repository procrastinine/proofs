module

public import Quench.Potts.BandGrowth
public import Quench.Potts.Analytic.BoundarySpeed

/-!
# A contraction on the physical strip for every common eigenline
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

/-- Scalar boundary problem for the extensive part of the normalization. -/
structure Bulk (l : ℝ) where
  φ : ℂ → ℂ
  slope : ℝ
  analytic : ∀ z ∈ band, AnalyticAt ℂ φ z
  zero : φ 0 = 0
  deriv : HasDerivAt φ (slope:ℂ) 0
  edge : ∀ z : ℂ, z.re = 0 → (φ z).re = 2 * log ‖amplitude l (1-z)‖
  nonneg : ∀ z ∈ band, 0 ≤ (φ z).re
  symmetry : ∀ z ∈ band, φ (reflect z) = star (φ z)
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ band, (φ z).re ≤ B*(1+|z.im|)

theorem Bulk.diff {l : ℝ} (P : Bulk l) (z : ℂ) (hz : z ∈ band) :
    DifferentiableAt ℂ P.φ z := (P.analytic _ hz).differentiableAt

theorem reflect_band {z : ℂ} (hz : z ∈ band) : reflect z ∈ band := by
  obtain ⟨ha,hb⟩ := hz
  simp [band,reflect]
  constructor <;> linarith

theorem band_of_left {z : ℂ} (hz : z.re = 0) : z ∈ band := by simp [band,hz]

theorem band_of_right {z : ℂ} (hz : z.re = 1) : z ∈ band := by simp [band,hz]

theorem band_of_open {z : ℂ} (hz : z ∈ Pick.strip) : z ∈ band :=
  ⟨hz.1.le,hz.2.le⟩

namespace RowLine

variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ}
  (L : RowLine C (finRotate n)) (P : Bulk l) {z : ℂ}

def reduced (z : ℂ) : ℂ :=
  L.entireValue l z * Complex.exp (-(n:ℂ) * P.φ z - correction C n z)

def deficit : ℝ := n * P.slope + (q C - 1)/4*π/n - L.initial l

omit [Nonempty C] in
theorem reduced_diff (hn : 0 < n) (hz : z ∈ band) :
    DifferentiableAt ℂ (L.reduced P) z :=
  (L.entire_diff l z).mul
    (((P.diff z hz).const_mul _ |>.sub (correction_diff C hn hz)).cexp)

omit [Nonempty C] in
theorem reduced_zero (hl : 0 ≤ l) (hl' : l < π/2) : L.reduced P 0 = 1 := by
  simp [reduced, L.entire_zero hl hl', P.zero]

omit [Nonempty C] in
theorem reduced_deriv (hn : 0 < n) (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (L.reduced P) (-(L.deficit P:ℂ)) 0 := by
  have h := ((P.deriv.const_mul (-(n:ℂ))).sub (correction_deriv C hn)).cexp
  convert (L.entire_deriv hl hl').mul h using 1
  · rfl
  simp [L.entire_zero hl hl', P.zero, deficit]
  ring

omit [Nonempty C] in
theorem reduced_norm (z : ℂ) : ‖L.reduced P z‖ = ‖L.entireValue l z‖ *
    exp (-(n:ℝ) * (P.φ z).re - (correction C n z).re) := by
  rw [reduced, norm_mul, Complex.norm_exp]
  simp

theorem reduced_reflection (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ band) :
    L.reduced P (reflect z) = L.value ((shift (finRotate n).symm).map Complex.ofReal) *
      star (L.reduced P z) := by
  rw [reduced, P.symmetry _ hz, correction_reflect, reflect, L.entire_reflection hq hl hl',
    reduced, star_mul, mul_comm (star (Complex.exp _)), Complex.star_def,
    ← Complex.exp_conj]
  simp [mul_assoc]

theorem reduced_one (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    L.reduced P 1 = L.value ((shift (finRotate n).symm).map Complex.ofReal) := by
  simpa [reflect, L.reduced_zero P hl hl'] using
    L.reduced_reflection P hq hl hl' (band_of_left (z := 0) rfl)

theorem reduced_symmetric (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ band) : ‖L.reduced P (reflect z)‖ = ‖L.reduced P z‖ := by
  rw [L.reduced_reflection P hq hl hl' hz, norm_mul, L.physical_shift_norm, one_mul, norm_star]

theorem reduced_vertical : Vertical (L.reduced P) := by
  obtain ⟨B,hB,b⟩ := L.entire_vertical l
  refine ⟨B,hB,fun z hz => le_trans ?_ (b z hz)⟩
  rw [L.reduced_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
    (sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (by simp) (P.nonneg z hz))
      (correction_re C n hz))))

theorem reduced_edge (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 0) : ‖L.reduced P z‖ ≤ 1 := by
  have hm : z ∈ Inversion.strip := by simp [Inversion.strip,hz]
  have he : 0 < ‖amplitude l (1-z)‖ := norm_pos_iff.mpr (amplitude_ne hl hl' hm)
  have h := Inversion.imaginary_cost L hn hq hl hl' hz
  rw [L.reduced_norm, L.entire_eq hl hl' hm, norm_mul, norm_pow,
    Fintype.card_fin, P.edge _ hz, correction_edge C n hz]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) ?_
  rw [← Real.exp_log (pow_pos he (2*n)), Real.log_pow, ← exp_add, ← exp_add, exp_le_one_iff]
  push_cast
  linarith

theorem reduced_contracts (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ band) : ‖L.reduced P z‖ ≤ 1 := by
  refine (L.reduced_vertical P).maximum
    (fun _ h => (L.reduced_diff P hn h).differentiableWithinAt)
    (fun _ h => L.reduced_edge P hn hq hl hl' h) ?_ hz
  intro z hz
  rw [← L.reduced_symmetric P hq hl hl' (band_of_right hz)]
  exact L.reduced_edge P hn hq hl hl' (by simp [reflect,hz])

theorem endpoint_distance (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) :
    π * ‖1 - L.value ((shift (finRotate n).symm).map Complex.ofReal)‖ ≤ 2 * L.deficit P := by
  rw [← L.reduced_one P hq hl hl']
  exact Pick.strip_speed
    (fun z hz => (L.reduced_diff P hn (band_of_open hz)).differentiableWithinAt)
    (fun z hz => L.reduced_contracts P hn hq hl hl' (band_of_open hz))
    (L.reduced_zero P hl hl') (L.reduced_deriv P hn hl hl')
    (L.reduced_diff P hn (band_of_right rfl)).continuousAt
    (fun z hz => L.reduced_symmetric P hq hl hl' (band_of_open hz))

end RowLine

end Quench.Potts
end
