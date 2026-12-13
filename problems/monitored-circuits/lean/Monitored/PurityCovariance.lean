module

public import Monitored.PurityDrift

/-!
# Contraction of isotropic matrix entry covariances
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

namespace Monitored.Purity

variable {I Ω : Type} [Fintype I] [Fintype Ω]
   {R : Matrix I I ℂ} {A : Ω → Matrix I I ℂ} {μ : Ω → ℝ} {h b : ℝ}

def mean (μ : Ω → ℝ) (f : Ω → ℝ) := ∑ i, μ i * f i
def weighted (μ : Ω → ℝ) (f : Ω → ℂ) := ∑ i, (μ i : ℂ) * f i

theorem mean_coe (f : Ω → ℝ) :
    (mean μ f : ℂ) = weighted μ (fun i => ↑(f i)) := by simp [mean, weighted]

theorem weighted_sum {J : Type} [Fintype J] (f : J → Ω → ℂ) :
    weighted μ (fun i => ∑ j, f j i) = ∑ j, weighted μ (f j) := by
  unfold weighted
  simp only [Finset.mul_sum]
  rw [sum_comm]

theorem weighted_mul (z : ℂ) (f : Ω → ℂ) :
    weighted μ (fun i => z * f i) = z * weighted μ f := by
  unfold weighted
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem weighted_pair (z t : ℂ) (f g : Ω → ℂ) :
    weighted μ (fun i => z * f i * (t * g i)) = z*t * weighted μ (fun i => f i * g i) := by
  unfold weighted
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The covariance is imposed on the unnormalized reference perturbation A. -/
def Cov (μ : Ω → ℝ) (A : Ω → Matrix I I ℂ) (R : Matrix I I ℂ) (h b : ℝ) :=
  ∀ i j k l, weighted μ (fun o => A o i j * A o k l) =
    (h:ℂ)*(R i l * R k j - (b:ℂ)*R i j * R k l)

namespace Cov

variable (C : Cov μ A R h b)
include C

theorem square :
    weighted μ (fun o => (A o * A o).trace) =
      (h:ℂ)*(R.trace^2 - b*(R*R).trace) := by
  simp only [trace, diag_apply, Matrix.mul_apply, weighted_sum,
    pow_two, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [C]
  ring

theorem product (X Y : Matrix I I ℂ) :
    weighted μ (fun o => (X*A o).trace * (Y*A o).trace) =
      (h:ℂ)*((X*(R*(Y*R))).trace - b*(X*R).trace*(Y*R).trace) := by
  rw [show (X*(R*(Y*R))).trace = (Y*(R*(X*R))).trace by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]]
  simp only [trace, diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, weighted_sum,
    weighted_pair, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [C]
  ring

end Cov

section
variable [DecidableEq I]

def moment (R : Matrix I I ℂ) (n : ℕ) := (R^n).trace.re
def mixed (R A : Matrix I I ℂ) := (R*A).trace.re

theorem moment_coe (h : R.IsHermitian) (n : ℕ) :
    (↑(moment R n) : ℂ) = (R ^ n).trace := tr_real (h.pow n)

namespace Cov

variable (C : Cov μ A R h b) (S : ∀ o, Split R (A o))
    (hu : R.trace = 1) (hr : R.IsHermitian)
include C S hu hr

omit [DecidableEq I] in
theorem norm_mean : mean μ (fun o => mass (A o)) = h * (1-b*mass R) := by
  apply Complex.ofReal_injective
  rw [mean_coe]
  simp only [mass_sq (S _).herm, C.square, hu, one_pow]
  push_cast
  rw [mass_sq hr]

theorem bias_mean : mean μ (fun o => bias (A o)^2) = h * (mass R - b) := by
  apply Complex.ofReal_injective
  have he := C.product 1 1
  rw [mean_coe]
  simp only [bias, Complex.ofReal_mul, tr_real (S _).herm, pow_two]
  push_cast
  rw [mass_sq hr]
  simpa [hu] using he

theorem mixed_mean :
    mean μ (fun o => bias (A o) * mixed R (A o)) =
      h * (moment R 3 - b * mass R) := by
  apply Complex.ofReal_injective
  rw [mean_coe]
  simp only [bias, mixed, Complex.ofReal_mul, tr_real (S _).herm, tr_product (S _).herm hr]
  push_cast
  rw [mass_sq hr, moment_coe hr]
  simpa [hu, pow_succ, Matrix.mul_assoc] using C.product 1 R

omit hu in
theorem mixed_square :
    mean μ (fun o => mixed R (A o)^2) = h * (moment R 4 - b * mass R^2) := by
  apply Complex.ofReal_injective
  rw [mean_coe]
  simp only [mixed, Complex.ofReal_mul, tr_product (S _).herm hr, pow_two]
  push_cast
  rw [mass_sq hr, moment_coe hr]
  simpa [pow_succ, Matrix.mul_assoc, mul_assoc] using C.product R R

theorem q_mean :
    mean μ (fun o => q R (A o)) = h*(1-2*moment R 3+mass R^2) := by
  calc
    _ = mean μ (fun o => mass (A o)) -
        2 * mean μ (fun o => bias (A o)*mixed R (A o)) +
        mean μ (fun o => bias (A o)^2) * mass R := by
      simp only [mean, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun o _ => ?_
      rw [(S o).q_eval, mixed]
      ring
    _ = _ := by
      rw [C.norm_mean S hu hr, C.mixed_mean S hu hr, C.bias_mean S hu hr]
      ring

theorem y_mean :
    mean μ (fun o => y R (A o)^2) =
      h * (moment R 4 - 2*mass R * moment R 3 + mass R^3) := by
  calc
    _ = mean μ (fun o => mixed R (A o)^2) -
        (2 * mass R) * mean μ (fun o => bias (A o)*mixed R (A o)) +
        mean μ (fun o => bias (A o)^2) * mass R^2 := by
      simp only [mean, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun o _ => ?_
      rw [(S o).y_eval, mixed]
      ring
    _ = _ := by
      rw [C.mixed_square S hr, C.mixed_mean S hu hr, C.bias_mean S hu hr]
      ring

end Cov

def drift (R : Matrix I I ℂ) :=
  (2*mass R+32)*(1-2*moment R 3+mass R^2)+
    4*(moment R 4-2*mass R*moment R 3+mass R^3)

theorem Cov.identity (C : Cov μ A R h b) (S : ∀ o, Split R (A o))
    (hu : R.trace = 1) (hr : R.IsHermitian) :
    mean μ (fun o => gain R (A o) score) - h * drift R =
      mean μ (fun o => remainder R (A o)) := by
  have he : h * drift R =
      (2*mass R+32)*mean μ (fun o => q R (A o)) +
      4 * mean μ (fun o => y R (A o)^2) := by
    rw [C.q_mean S hu hr, C.y_mean S hu hr, drift]
    ring
  rw [he]
  simp only [mean, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun o _ => by unfold remainder; ring

omit [DecidableEq I] in
theorem mean_mono {f g : Ω → ℝ} (hm : ∀ o, 0 ≤ μ o) (he : ∀ o, f o ≤ g o) :
    mean μ f ≤ mean μ g := sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (he o) (hm o)

omit [DecidableEq I] in
theorem mean_scale (k : ℝ) (f : Ω → ℝ) :
    mean μ (fun o => k*f o) = k*mean μ f := by
  simp only [mean, Finset.mul_sum]
  exact sum_congr rfl fun o _ => by ring

omit [DecidableEq I] in
theorem mean_add (f g : Ω → ℝ) :
    mean μ (fun o => f o+g o) = mean μ f + mean μ g := by
  simp only [mean, mul_add, sum_add_distrib]

end

theorem Cov.binary_defect [LinearOrder I] (C : Cov μ A R h b) (S : ∀ o, Split R (A o))
    (hu : R.trace = 1) (hr : R.PosSemidef) (hm : ∀ o, 0 ≤ μ o) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    mean μ (fun o => correction (bias (A o)) (q R (A o))) / 2 ≤
      mean μ (fun o => gain R (A o) score) - h * drift R ∧
    mean μ (fun o => gain R (A o) score) - h * drift R ≤
      70 * mean μ (fun o => correction (bias (A o)) (q R (A o))) ∧
    mean μ (fun o => correction (bias (A o)) (q R (A o))) ≤ 28*h := by
  have hl := mean_mono hm (fun o => (S o).defect.1)
  have hh' := mean_mono hm (fun o => (S o).defect.2)
  have hb' := mean_mono hm (fun o =>
    (correction_bounds (bias (A o)) (q R (A o)) (S o).r_nonneg (mass_nonneg _) (S o).q_le).2)
  rw [mean_scale] at hh'
  rw [mean_add, mean_scale, mean_scale, C.q_mean S hu hr.isHermitian,
    C.bias_mean S hu hr.isHermitian] at hb'
  rw [C.identity S hu hr.isHermitian]
  refine ⟨?_, hh', hb'.trans ?_⟩
  · rw [div_eq_inv_mul, ← mean_scale]
    simpa only [div_eq_inv_mul] using hl
  · have ht : 0 ≤ moment R 3 := (Complex.nonneg_iff.mp (hr.pow 3).trace_nonneg).1
    have hp : mass R ≤ 1 := by simpa [hu] using mass_le_trace_sq hr
    have hs : mass R ^ 2 ≤ 1 := pow_le_one₀ (mass_nonneg _) hp
    linarith [mul_le_mul_of_nonneg_left hs hh, mul_nonneg hh ht,
      mul_le_mul_of_nonneg_left hp hh, mul_nonneg hh hb]

theorem Cov.binary_lower [LinearOrder I] (C : Cov μ A R h b) (S : ∀ o, Split R (A o))
    (hu : R.trace = 1) (hr : R.IsHermitian) (hm : ∀ o, 0 ≤ μ o) :
    mean μ (fun o => q R (A o)^2)/2 ≤ mean μ (fun o => gain R (A o) score) - h * drift R := by
  rw [C.identity S hu hr, div_eq_inv_mul, ← mean_scale]
  exact mean_mono hm (fun o => by simpa only [div_eq_inv_mul] using (S o).bounded.1)

end Monitored.Purity
