module

public import Quench.Potts.Marks.BoxExpansion
public import Quench.Potts.Torus.BoxBlock

/-!
# Spatial averaging preserves the positive spectral expansion of two box marks
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Matrix SpinTorus
variable {C : Type*} [Fintype C] [DecidableEq C]
    {n m j k t s : ℕ} {l : ℝ} {P : Bulk l} {S : RowSpectrum C n}
local notation "X" => (Fin n → C)
local notation "B" => SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l)

open Heat

def boxPhase (S : RowSpectrum C n) (k : ℕ) (a b : X) :=
  ‖(k:ℂ)⁻¹ * ∑ p : Fin k, S.ratio a b ^ p.val‖^2

theorem boxPhase_nonneg (S : RowSpectrum C n) (k : ℕ) (a b : X) :
    0 ≤ S.boxPhase k a b := sq_nonneg _

variable [Nonempty C]

theorem boxPhase_le (S : RowSpectrum C n) (k : ℕ) (a b : X) :
    S.boxPhase k a b ≤ 1 := by
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simpa [norm_pow,S.ratio_norm] using (inv_mul_le_one : (k:ℝ)⁻¹*k ≤ 1)

theorem boxPhase_self (S : RowSpectrum C n) [NeZero k] (a : X) :
    S.boxPhase k a a = 1 := by
  have he : S.ratio a a = 1 := by
    rw [ratio,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      phase_norm]
    norm_num
  simp [boxPhase,he,NeZero.ne k]

variable [NeZero n] [NeZero m] (D : Calibrated C P)
include D

theorem Orthonormal.box_two (ho : S.Orthonormal) (Y : BoxMark C j)
    (i : Fin m) (p q : ℕ) (hi : j < i.val) (hm : j+i.val < m) :
    (Y.pair P i (Fin.ofNat n q - Fin.ofNat n p) : ℂ) =
      ∑ a, ∑ b, (S.boxWeight P Y (i.val-(j+1)) (m-i.val-(j+1)) a b : ℂ) *
        (S.ratio a b ^ p * star (S.ratio a b ^ q)) := by
  have ht : Y.pair P i (Fin.ofNat n q - Fin.ofNat n p) =
      trace (Y.matrix P (Fin.ofNat n p) * B ^ (i.val-(j+1)) *
        (Y.matrix P (Fin.ofNat n q) * B ^ (m-i.val-(j+1)))) := by
    rw [BoxMark.matrix,BoxMark.matrix,Local.insert_trace _ _ _ hi hm]
    conv_lhs => rw [← sub_zero i,← Y.pair_shift]
    simp only [Y.atSite_segment,Fin.val_zero,SpinTorus.weight]
  rw [ht,ho.pair_expansion D _ _ (Y.symmetric D _)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [S.box_shift D Y a b p,S.box_shift D Y a b q,boxWeight,star_mul,
    ← Complex.normSq_eq_norm_sq,Complex.ofReal_mul _ (Complex.normSq _),← Complex.mul_conj]
  simp only [Complex.star_def]
  ring

theorem Orthonormal.box_line (ho : S.Orthonormal) (Y : BoxMark C j)
    (k : ℕ) (i : Fin m) (hi : j < i.val) (hm : j+i.val < m) :
    Y.line P n k i =
      ∑ a, ∑ b, S.boxWeight P Y (i.val-(j+1)) (m-i.val-(j+1)) a b *
        S.boxPhase k a b := by
  apply Complex.ofReal_injective
  simp only [BoxMark.line,intervalMean,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_sum,ho.box_two D Y i _ _ hi hm]
  have hs (f : Fin k → X → ℂ) :
      (k:ℂ)⁻¹ * ∑ p, ∑ a, f p a = ∑ a, (k:ℂ)⁻¹ * ∑ p, f p a := by
    rw [sum_comm,Finset.mul_sum]
  simp only [hs]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [boxPhase,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [← Finset.mul_sum,← Finset.sum_mul,Complex.star_def,map_mul,map_inv₀,map_natCast,
    map_sum]
  ring

end Quench.Potts.RowSpectrum
