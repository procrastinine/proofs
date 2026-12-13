module

public import Squeezing.WaveQuantumHolstein

@[expose] public section

/-!
# Exact spin and canonical transverse quadratures
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

variable {s : ℝ} {k : ℕ}

def phase (axial : Bool) : ℂ :=
  if axial then -Complex.I/(Real.sqrt 2:ℂ) else 1/(Real.sqrt 2:ℂ)

theorem phase_norm (a : Bool) : ‖phase a‖ ≤ 1 := by
  have ht : 1 ≤ Real.sqrt 2 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [hs,Real.sqrt_nonneg 2]
  have hh := (one_div_le_one_div_of_le zero_lt_one ht).trans (by norm_num : (1:ℝ)/1 ≤ 1)
  cases a <;> simp only [phase,Bool.false_eq_true,↓reduceIte,norm_div,norm_neg,
    Complex.norm_I,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    <;> exact hh

def quadrature (a : Bool) (L : Bool → Mode E) :=
  phase a • L false + star (phase a) • L true

def free (a : Bool) : Mode E := quadrature a letter

def physical (s : ℝ) (a : Bool) : Mode E := quadrature a (spin s)

theorem form_quadrature (a : Bool) (L : Bool → Mode E)
    (h : ∀ b, Form R D m n c (L b)) : Form R D m n (2*c) (quadrature a L) := by
  apply (((h false).scale (phase a)).add ((h true).scale (star (phase a)))).grow le_rfl
  rw [norm_star,two_mul]
  exact add_le_add (mul_le_of_le_one_left (h false).positive (phase_norm a))
    (mul_le_of_le_one_left (h true).positive (phase_norm a))

theorem form_free (a : Bool) : Form R D m 2 (2*amplitude R) (free a : Mode E) :=
  form_quadrature a _ (fun b => (Form.basic b).grow (by decide) le_rfl)

theorem form_error (hR : 0 < R) (hm : (m:ℝ) ≤ R) (hs : 8*R ≤ s) (a : Bool) :
    Form R (rate R m) m 2 (8*(R/s)*amplitude R) (physical s a - free a : Mode E) := by
  have hh := form_quadrature a (fun b => spin s b - letter b : Bool → Mode E)
    (form_delta hR hm hs)
  rw [quadrature,smul_sub,smul_sub,show 2*(4*(R/s)*amplitude R)=8*(R/s)*amplitude R by ring]
    at hh
  rw [physical,free,quadrature,quadrature,add_sub_add_comm]
  exact hh

theorem form_physical (hR : 0 < R) (hm : (m:ℝ) ≤ R) (hs : 8*R ≤ s) (a : Bool) :
    Form R (rate R m) m 2 (4*amplitude R) (physical s a : Mode E) := by
  have hh := (form_error (E:=E) hR hm hs a).add (form_free a)
  rw [sub_add_cancel] at hh
  apply hh.grow le_rfl
  have hf : R/s ≤ 1/8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (amplitude_nonneg _)

theorem local_free (hR : 0 < R) (k : ℕ) (a : Bool) :
    Local R k (2*amplitude R) (wrap R k (free a : Mode E)) :=
  local_wrap hR (show 2 ≤ 6 by decide) (fun _ _ => form_free _)

theorem local_error (hR : 0 < R) (hk : (k:ℝ) ≤ R) (hs : 8*R ≤ s) (a : Bool) :
    Local R k (8*(R/s)*amplitude R) (wrap R k (physical s a - free a : Mode E)) :=
  local_wrap hR (show 2 ≤ 6 by decide) (fun _ hm =>
    form_error hR ((by exact_mod_cast hm : (_:ℝ) ≤ k).trans hk) hs _)

theorem local_physical (hR : 0 < R) (hk : (k:ℝ) ≤ R) (hs : 8*R ≤ s) (a : Bool) :
    Local R k (4*amplitude R) (wrap R k (physical s a : Mode E)) :=
  local_wrap hR (show 2 ≤ 6 by decide) (fun _ hm =>
    form_physical hR ((by exact_mod_cast hm : (_:ℝ) ≤ k).trans hk) hs _)

theorem product_cost (hR : 0 < R) (s : ℝ) :
    8*(R/s)*amplitude R*(4*amplitude R) + 2*amplitude R*(8*(R/s)*amplitude R) =
      192*(R^2/s) := by
  rw [show 8*(R/s)*amplitude R*(4*amplitude R) + 2*amplitude R*(8*(R/s)*amplitude R) =
    48*(R/s)*amplitude R^2 by ring,amplitude_sq hR]
  ring

theorem local_square (hR : 0 < R) (hk : (k:ℝ) ≤ R) (hs : 8*R ≤ s) (a : Bool) :
    Local R k (192*(R^2/s)) (wrap R k (physical s a^2 - free a^2 : Mode E)) := by
  apply local_wrap hR (show 2+2 ≤ 6 by decide)
  intro m hm
  have hl : (m:ℝ) ≤ R := (by exact_mod_cast hm : (m:ℝ) ≤ k).trans hk
  have h := form_error (E:=E) hR hl hs a
  have hh := (h.mul (form_physical hR hl hs a)).add ((form_free a).mul h)
  rw [product_cost hR,sub_mul,mul_sub,sub_add_sub_cancel,←sq,←sq] at hh
  exact hh

end Squeezing.WaveQuantum
