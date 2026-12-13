module

public import Quench.Three.Short.Patch
public import Quench.Three.Line.Period

/-!
# An angular average through contact

Rotation allows the spatial displacement estimate to be summed
over the integration variable. The resulting modulus has a positive
exponent even at zero displacement, uniformly in the period.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u a C : ℝ}

open Heat RowSpectrum Period Modular

variable [NeZero n]


theorem row_identity (f : Colour → ℝ) (j : Fin n) :
    Period.row f n j.val = (n:ℝ)⁻¹ * ∑ i : Fin n, SpinTorus.correlation normalization f i j := by
  rw [Period.row,dite_eq_left j.isLt,intervalMean]
  refine congrArg ((n:ℝ)⁻¹ * ·) (sum_congr rfl fun i _ => ?_)
  exact point_swap _ _ _ _ _

theorem square_row {S : RowSpectrum Colour n} (ho : S.Orthonormal)
    (f : Colour → ℝ) (hj : j < n) :
    S.squareMode ell f 0 j (n-j) * growth Colour normalization n ^ n = Period.row f n j := by
  let i : Fin n := ⟨j,hj⟩
  have he := ho.project calibrated f i (harmonic_period 0 n)
  simp only [harmonic_zero,one_pow,one_mul,show i.val = j by rfl] at he
  have h : S.squareMode ell f 0 j (n-j) * growth Colour normalization n ^ n =
      S.mode normalization f j (n-j) 1 := by
    simpa only [Nat.add_sub_of_le hj.le,harmonic_zero] using
      S.squareMode_mul calibrated f 0 j (n-j)
  rw [h,Period.row,dite_eq_left hj,intervalMean]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    he,inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne n)]

theorem Patch.row_bound (h : Patch f u C) (hu : 0 ≤ u) (hu' : u < 1) (hC : 0 < C)
    (hj : j < n) : Period.row f n j ≤ C*(2/(1-u)) * meanSpin normalization f n := by
  have hn := NeZero.pos n
  let p : Fin n := ⟨j,hj⟩
  have h₀ := meanSpin_nonneg calibrated f n
  have hh := sum_le_sum (s := univ) fun i _ => (le_abs_self _).trans (h.bound i p)
  rw [← Finset.mul_sum] at hh
  rw [show j = p.val from rfl,row_identity]
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (circular_sum hu hu') (by positivity))) (by positivity)).trans_eq ?_
  field_simp

theorem Patch.row_difference (h : Patch f u C) (hu : 0 ≤ u) (hC : 0 < C)
    (ha : 0 ≤ a) (ha' : u+a < 1) (hj : j < n) :
    |Period.row f n 0 - Period.row f n j| ≤ (moveCost*C*(2/(1-(u+a)))) * ((j:ℝ)/n)^a *
      meanSpin normalization f n := by
  have hn := NeZero.pos n
  let p : Fin n := ⟨j,hj⟩
  have h₀ := meanSpin_nonneg calibrated f n
  have hm := moveCost_pos
  have hh := sum_le_sum (s := univ) fun i _ => h.modulus hu (by linarith) hC ha (by linarith) i p
  rw [← Finset.mul_sum] at hh
  have hrow := row_identity f (0:Fin n)
  rw [Fin.val_zero] at hrow
  rw [show j = p.val from rfl,hrow,row_identity,
    ← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (hh.trans
    (mul_le_mul_of_nonneg_left (circular_sum (add_nonneg hu ha) ha') (by positivity))))
    (by positivity)).trans_eq ?_
  field_simp

/-- A single constant and positive exponent valid at every length. -/
def RowModulus (f : Colour → ℝ) (a C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (j : ℕ), j < n →
    Period.row f n j ≤ C * meanSpin normalization f n ∧
    |Period.row f n 0 - Period.row f n j| ≤ C * ((j:ℝ)/n)^a * meanSpin normalization f n

theorem ShortSquare.rows (h : ShortSquare f) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hu : 59/60 < u) (ha : 0 ≤ a) (ha' : u+a < 1) :
    ∃ C : ℝ, 0 < C ∧ RowModulus f a C := by
  obtain ⟨C,hC,hc⟩ := h.patch hf hv hu (by linarith)
  have hu' : 0 < 1-u := by linarith
  let D := C*(2/(1-u))
  let K := moveCost*C*(2/(1-(u+a)))
  have hd : 0 < D := by unfold D;positivity
  refine ⟨max D K,hd.trans_le (le_max_left _ _),fun n _ j hj => ?_⟩
  have h₀ := meanSpin_nonneg calibrated f n
  exact ⟨(hc.row_bound (by linarith) (by linarith) hC hj).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀),
    (hc.row_difference (by linarith) hC ha ha' hj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) h₀)⟩

end Quench.Potts.Three.Magnetic
end
