module

public import Quench.Three.Spin.TiltCell
public import Quench.Potts.Marks.Incoming
public import Quench.Three.Spin.TraceLimit

/-!
# Control of high levels for the oblique two-point function

In the error from approximating one power by a shorter square
power, sum the opposite power first. Parseval removes all states
on the side where the exponential error occurs, which keeps the
bound independent of the dimension of the row space.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum Modular

variable {n : ℕ} [NeZero n] {S : RowSpectrum Colour n} {f : Colour → ℝ}
  {A w B : ℝ} {s t u v : ℕ}

local notation "X" => (Fin n → Colour)

private theorem atom_sum (ho : S.Orthonormal) (hv : spinVariance f = 1) (ha : 0 < A)
    (b : X → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ p : PairIndex n, atom S f A p * b p.1 ≤ (∑ i, b i) * (q Colour / A) ∧
    ∑ p : PairIndex n, atom S f A p * b p.2 ≤ (∑ i, b i) * (q Colour / A) := by
  have h : ∑ i, ∑ j, ‖S.spin f i j‖^2 / A * b i ≤ (∑ i, b i) * (q Colour / A) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul,← Finset.sum_div,mul_comm]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (ho.spin_row f (unit_spin_bound hv) i) ha.le) (hb _)
  simp only [Fintype.sum_prod_type,atom]
  refine ⟨h,?_⟩
  rw [sum_comm]
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun i _ => le_of_eq ?_) h
  rw [spin,S.entry_swap,norm_star]
  rfl

private theorem single_tilt (h : exp (π*|w|) ≤ 2) (ha : 0 < A)
    (hs : (s:ℝ) ≤ B*n) (ht : (t:ℝ) ≤ B*n)
    (hu : 4*u ≤ s) (hv : 4*v ≤ t) (k : ℕ) (p : PairIndex n) :
    let K := exp (2*penalty Colour*B)
    ‖tiltedSignal S f A w s t k p‖ ≤
      K^2 * charge S f A u v p +
      (K * exp (-(s:ℝ)/4)) * (atom S f A p * S.tiltBase normalization w p.2 ^ t) +
      (K^2 * exp (-(t:ℝ)/4)) * (atom S f A p * S.base normalization p.1 ^ u) := by
  intro K
  rw [tilted_norm _ _ ha,← atom_propagator,smul_eq_mul,propagator]
  have h₁ := S.tilt_square calibrated (NeZero.pos _) h hs hu p.1
  have h₂ := S.tilt_square calibrated (NeZero.pos _) h ht hv p.2
  have h₃ := pow_nonneg (S.tilt_nonneg normalization w p.2) t
  have h₄ := pow_nonneg (S.base_nonneg normalization p.1) u
  have h₅ : 0 ≤ atom S f A p := div_nonneg (sq_nonneg _) ha.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ h₃) h₅).trans ?_
  have hh := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ atom S f A p * K * S.base normalization p.1^u by unfold K; positivity)
  unfold K at *
  linarith only [hh]

theorem tilted_residual (ho : S.Orthonormal) (hf : spinVariance f = 1)
    (h : exp (π*|w|) ≤ 2) (ha : 0 < A)
    (hs : (s:ℝ) ≤ B*n) (ht : (t:ℝ) ≤ B*n)
    (hu : 4*u ≤ s) (hv : 4*v ≤ t) (k : ℕ) (F : Finset (PairIndex n)) :
    let K := exp (2*penalty Colour*B)
    ∑ p ∈ F, ‖tiltedSignal S f A w s t k p‖ ≤
      K^2 * (∑ p ∈ F, charge S f A u v p) +
      (K * exp (-(s:ℝ)/4)) * (rectangleTrace Colour normalization n t (obliquePoint w) *
        (q Colour / A)) +
      (K^2 * exp (-(t:ℝ)/4)) * (rectangleTrace Colour normalization n u (obliquePoint 0) *
        (q Colour / A)) := by
  intro K
  refine (sum_le_sum fun p _ => single_tilt (S := S) (f := f) h ha hs ht hu hv k p).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    S.sum_eq calibrated _ (oblique_re w),S.sum_eq calibrated _ (oblique_re 0)]
  have h₁ := (atom_sum ho hf ha (fun i => S.tiltBase normalization w i ^ t)
    (fun i => pow_nonneg (S.tilt_nonneg _ _ _) _)).2
  have h₂ := (atom_sum ho hf ha (fun i => S.base normalization i ^ u)
    (fun i => pow_nonneg (S.base_nonneg _ _) _)).1
  have hh (p : PairIndex n) : 0 ≤ atom S f A p := div_nonneg (sq_nonneg _) ha.le
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun p _ _ =>
      mul_nonneg (hh p) (pow_nonneg (S.tilt_nonneg _ _ _) _)).trans h₁
  · simp only [obliquePoint,Complex.ofReal_zero,zero_mul,add_zero]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun p _ _ =>
      mul_nonneg (hh p) (pow_nonneg (S.base_nonneg _ _) _)).trans h₂

end Quench.Potts.Three.Magnetic
