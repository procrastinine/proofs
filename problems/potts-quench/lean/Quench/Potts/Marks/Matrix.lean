module

public import Quench.Potts.Marks.BaseWindow

/-!
# Squared spin matrix elements below energy cutoffs

Parseval gives a bound by the number of states in the smaller
window. More precise estimates can then be obtained from two-time
functions when the transfer weights retain the chosen windows.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {l K H A : ℝ} {S : RowSpectrum C n} (h : S.Orthonormal)

local notation "X" => (Fin n → C)

omit [Nonempty C] [DecidableEq C] in
theorem squared_norm (v : X → ℂ) :
    (∑ x, ‖v x‖^2 : ℝ) = (star v ⬝ᵥ v).re := by
  simp only [dotProduct,Complex.re_sum,Pi.star_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

include h

omit [Nonempty C] in
theorem Orthonormal.parseval (v : X → ℂ) :
    (∑ a, ‖star (S.line a).v ⬝ᵥ v‖^2 : ℝ) = ∑ x, ‖v x‖^2 := by
  have he := congrArg (fun u => (star u ⬝ᵥ v).re) (h.resolve v)
  rw [← squared_norm v] at he
  simp only [star_sum,star_smul,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Complex.re_sum] at he
  refine Eq.trans (sum_congr rfl fun a _ => ?_) he
  rw [mul_comm, Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [Nonempty C] in
theorem Orthonormal.unit_norm (a : X) : ∑ x, ‖(S.line a).v x‖^2 = 1 := by
  rw [squared_norm,h a a,ite_eq_left rfl,Complex.one_re]

variable [NeZero n]
omit [Nonempty C] in
theorem Orthonormal.spin_row (f : C → ℝ) (hf : ∀ c, (f c)^2 ≤ A) (a : X) :
    ∑ b, ‖S.spin f a b‖^2 ≤ A := by
  let v := (diagonal (fun x : X => f (x 0))).map Complex.ofReal *ᵥ (S.line a).v
  have he (b : X) : ‖S.spin f a b‖^2 = ‖star (S.line b).v ⬝ᵥ v‖^2 := by
    rw [spin, S.entry_swap, norm_star]
    rfl
  have hv (x : X) : v x = (f (x 0):ℂ) * (S.line a).v x := by
    simp [v,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul]
  simp_rw [he]
  rw [h.parseval]
  have hx (x : X) : ‖v x‖^2 ≤ A * ‖(S.line a).v x‖^2 := by
    rw [hv,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)
  refine (sum_le_sum fun x _ => hx x).trans_eq ?_
  rw [← Finset.mul_sum,h.unit_norm,mul_one]

omit h

def column (S : RowSpectrum C n) (f : C → ℝ) (l K H : ℝ) :=
  ∑ i ∈ S.below l K, ∑ j ∈ S.below l H, ‖S.spin f i j‖^2

def channel (S : RowSpectrum C n) (f : C → ℝ) (l K H : ℝ) (ω : ℂ) :=
  ∑ i ∈ S.below l K, ∑ j ∈ S.below l H,
    if S.ratio i j = ω then ‖S.spin f i j‖^2 else 0

theorem channel_le (S : RowSpectrum C n) (f : C → ℝ) (l K H : ℝ) (ω : ℂ) :
    S.channel f l K H ω ≤ S.column f l K H := by
  unfold channel column
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact sq_nonneg _

include h in
theorem Orthonormal.column_rank (f : C → ℝ) (hf : ∀ c, (f c)^2 ≤ A) (l K H : ℝ) :
    S.column f l K H ≤ (S.below l K).card * A := by
  have he := sum_le_sum (s := S.below l K)
    (fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ (S.below l H))
      (fun j _ _ => sq_nonneg ‖S.spin f i j‖)).trans (h.spin_row f hf i))
  simpa only [column,sum_const,nsmul_eq_mul] using he

variable {P : Bulk l} {s t : ℕ} (D : Calibrated C P)

omit [NeZero n] in
theorem unweight {b c x d : ℝ} (h : exp (-d) ≤ b*c) (hx : 0 ≤ x) :
    x ≤ exp d * (b*c*x) := by
  rw [← mul_assoc]
  apply le_mul_of_one_le_left hx
  exact le_trans (le_of_eq (by rw [← exp_add, add_neg_cancel,exp_zero] :
    1 = exp d * exp (-d))) (mul_le_mul_of_nonneg_left h (exp_pos _).le)

include h D

theorem Orthonormal.column_weight (f : C → ℝ) {d : ℝ}
    (he : ∀ i ∈ S.below l K, ∀ j ∈ S.below l H,
      exp (-d) ≤ S.base P i^s * S.base P j^t) :
    S.column f l K H ≤ exp d * SpinTorus.axis P f n t s := by
  rw [SpinTorus.axis_expansion D h, column]
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.below l K))
    (fun i _ _ => mul_nonneg (exp_pos _).le
      (sum_nonneg (fun j _ => S.strength_nonneg P f t s i j))))
  refine sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  exact (sum_le_sum fun j hj => unweight (he i hi j hj) (sq_nonneg _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (exp_pos _).le (S.strength_nonneg P f t s i j)))

omit h D in
theorem channel_weight (S : RowSpectrum C n) (f : C → ℝ) {d : ℝ}
    (he : ∀ i ∈ S.below l K, ∀ j ∈ S.below l H,
      exp (-d) ≤ S.base P i^s * S.base P j^t) (ω : ℂ) :
    S.channel f l K H ω ≤ exp d * S.mode P f t s ω := by
  have hp (i j : X) : 0 ≤ if S.ratio i j = ω then S.strength P f t s i j else 0 :=
    ite_nonneg (S.strength_nonneg _ _ _ _ _ _) le_rfl
  rw [channel, mode, Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.below l K))
    (fun i _ _ => mul_nonneg (exp_pos _).le (sum_nonneg (fun j _ => hp i j))))
  refine sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.below l H))
    (fun j _ _ => mul_nonneg (exp_pos _).le (hp i j)))
  refine sum_le_sum fun j hj => ?_
  split
  · exact unweight (he i hi j hj) (sq_nonneg _)
  simp

end Quench.Potts.RowSpectrum
