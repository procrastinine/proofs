module

public import Quench.Potts.CentrePressure
public import Quench.Potts.Analytic.StripPower

/-!
# The vacuum eigenvalue as a polynomial with positive coefficients
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

def bead (l : ℝ) (z : ℂ) :=
  amplitude l (1-z) * (amplitude l z / (2 * (cos l : ℂ)))

theorem amplitude_identity (hl : 0 ≤ l) (hl' : l < π/2) (z : ℂ) :
    amplitude l (1-z)^2 + amplitude l z^2 +
      2 * (cos l : ℂ) * amplitude l (1-z) * amplitude l z = 1 := by
  have h := wave_one_ne hl hl'
  unfold amplitude
  field_simp
  by_cases h₀ : l = 0
  · simp [wave,h₀]
    ring
  simp only [wave,ite_eq_right h₀,mul_one,mul_sub,Complex.sin_sub,Complex.ofReal_cos]
  linear_combination
    -(Complex.sin (l*z))^2 * Complex.sin_sq_add_cos_sq (l:ℂ) +
    (Complex.sin l)^2 * Complex.sin_sq_add_cos_sq (l*z)

theorem bead_symmetric (l : ℝ) (z : ℂ) : bead l (reflect z) = star (bead l z) := by
  simp only [bead,reflect,sub_sub_cancel,star_mul,star_div₀,star_ofNat,
    ← amplitude_star,star_sub,star_one,Complex.star_def,Complex.conj_ofReal]
  ring

theorem bead_pos (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 1/2) :
    ∃ t : ℝ, 0 < t ∧ bead l z = (t:ℂ) := by
  have hr : z ∈ Inversion.strip := by norm_num [Inversion.strip,hz]
  have hm : z = star (1-z) := by apply Complex.ext <;> simp [hz];ring
  have hn := norm_pos_iff.mpr (amplitude_ne hl hl' hr)
  have hc := Inversion.cos_pos hl hl'
  refine ⟨‖amplitude l (1-z)‖^2/(2*cos l), by positivity,?_⟩
  have he : amplitude l z = star (amplitude l (1-z)) := by
    rw [← amplitude_star,← hm]
  rw [bead,he,← mul_div_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

def cell (l : ℝ) (b : Bool) (z : ℂ) : ℂ := (if b then 1 else 0) + bead l z

omit [DecidableEq C] [Nonempty C] in
theorem cell_entry (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (b : Bool) (z : ℂ) :
    (amplitude l (1-z) * (if b then 1 else 0) + amplitude l z / (2 * (cos l : ℂ))) *
      (amplitude l (1-z) + (Fintype.card C : ℂ) * (amplitude l z / (2 * (cos l : ℂ))) *
        (if b then 1 else 0)) = cell l b z := by
  have hc : (2 * (cos l : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (Inversion.cos_pos hl hl').ne')
  have he : (Fintype.card C : ℂ) = (2 * (cos l:ℂ))^2 := by exact_mod_cast hq
  rw [he,cell,bead]
  cases b
  · simp;ring
  · simp only [ite_true,mul_one]
    conv_rhs => lhs; rw [← amplitude_identity hl hl' z]
    have hcc : (cos l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Inversion.cos_pos hl hl').ne'
    field_simp
    ring

omit [Nonempty C] in
theorem row_entry (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (a : C) (d : Fin n → C) (z : ℂ) :
    entireRow C (finRotate n) l z (fun _ => a) d =
      ∏ i, cell l (decide (d i = a)) z := by
  let f (i : Fin n) := amplitude l (1-z) +
    (Fintype.card C : ℂ) * (amplitude l z / (2 * (cos l : ℂ))) * (if d i = a then 1 else 0)
  rw [entireRow,homogeneous,Matrix.of_apply,prod_mul_distrib]
  rw [show (∏ i, f (finRotate n i)) = ∏ i, f i from Equiv.prod_comp _ f,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simpa [f] using cell_entry hq hl hl' (decide (d i = a)) z

/-- At a constant output colour the oblique factors can be permuted
independently of the vertical ones. All coefficients of this polynomial
are positive vacuum components or sums of them. -/
theorem polynomial (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (a : C) (z : ℂ) :
    Ω.line.entireValue l z * (Ω.x (fun _ => a) : ℂ) =
      ∑ d : Fin n → C, (∏ i, cell l (decide (d i = a)) z) * (Ω.x d : ℂ) := by
  have he := congrFun (Ω.line.homogeneous_eigen (amplitude l (1-z))
    (amplitude l z / (2 * (cos l : ℂ)))) (fun _ => a)
  change (∑ d : Fin n → C, entireRow C (finRotate n) l z (fun _ => a) d *
    (Ω.x d : ℂ)) = Ω.line.entireValue l z * (Ω.x (fun _ => a) : ℂ) at he
  simpa only [row_entry hq hl hl'] using he.symm

end Quench.Potts.Pressure
end
