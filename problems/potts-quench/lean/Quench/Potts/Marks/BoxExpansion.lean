module

public import Quench.Potts.Marks.BoxMatrix

/-!
# The positive two-term expansion between disjoint box marks

The removed powers equal the side length plus one. The extra
edge on each end makes time reflection an ordinary transpose.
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

variable [NeZero n]

def boxEntry (S : RowSpectrum C n) (P : Bulk l) (Y : BoxMark C j) :=
  S.element (Y.matrix P 0)

def boxWeight (S : RowSpectrum C n) (P : Bulk l) (Y : BoxMark C j) (t s : ℕ) (a b : X) :=
  (S.base P a ^ s * S.base P b ^ t) * ‖S.boxEntry P Y a b‖^2

theorem boxWeight_nonneg (S : RowSpectrum C n) (P : Bulk l) (Y : BoxMark C j)
    (t s : ℕ) (a b : X) : 0 ≤ S.boxWeight P Y t s a b :=
  mul_nonneg (mul_nonneg (pow_nonneg (S.base_nonneg _ _) _) (pow_nonneg (S.base_nonneg _ _) _))
    (sq_nonneg _)

variable [Nonempty C] (D : Calibrated C P)
include D

theorem box_swap (S : RowSpectrum C n) (Y : BoxMark C j) (a b : X) :
    S.boxEntry P Y b a = star (S.boxEntry P Y a b) :=
  S.element_swap (Y.symmetric D 0) a b

theorem Orthonormal.box_center (ho : S.Orthonormal) (Y : BoxMark C j) (c : ℝ) (a b : X) :
    S.boxEntry P (Y.center c) a b =
      S.boxEntry P Y a b - c * ((S.base P b:ℂ)^(j+1)*(if a=b then 1 else 0)) := by
  rw [boxEntry,BoxMark.center_matrix,S.element_sub,S.element_smul,ho.element_power D,boxEntry]

theorem box_rotate (S : RowSpectrum C n) (Y : BoxMark C j) (a b : X) (p : Fin n) :
    S.element (Y.matrix P (finRotate n p)) a b =
      S.ratio a b * S.element (Y.matrix P p) a b := by
  rw [← Y.matrix_rotate D]
  exact S.element_perm _ _ _ _ (S.vector_rotate a) (S.vector_rotate b)

theorem box_shift (S : RowSpectrum C n) (Y : BoxMark C j) (a b : X) (p : ℕ) :
    S.element (Y.matrix P (Fin.ofNat n p)) a b =
      S.ratio a b ^ p * S.boxEntry P Y a b := by
  induction p with
  | zero => simp [boxEntry,Fin.ofNat_eq_cast]
  | succ p ih =>
    rw [show Fin.ofNat n (p+1) = Fin.ofNat n p + 1 from Fin.ext (Nat.add_mod p 1 n),
      ← finRotate_apply,S.box_rotate D,ih,pow_succ',mul_assoc]

theorem box_site (S : RowSpectrum C n) (Y : BoxMark C j) (a b : X) (p : Fin n) :
    S.element (Y.matrix P p) a b = S.ratio a b ^ p.val * S.boxEntry P Y a b := by
  simpa only [Fin.ofNat_val_eq_self] using S.box_shift D Y a b p.val

variable [NeZero m]

theorem Orthonormal.box_expansion (ho : S.Orthonormal) (Y : BoxMark C j)
    (i : Fin m) (p : Fin n) (hi : j < i.val) (hm : j+i.val < m) :
    (Y.pair P i p : ℂ) =
      ∑ a, ∑ b, (S.boxWeight P Y (i.val-(j+1)) (m-i.val-(j+1)) a b : ℂ) *
        star (S.ratio a b ^ p.val) := by
  rw [Y.pair_trace _ _ _ hi hm,ho.pair_expansion D _ _ (Y.symmetric D p)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [S.box_site D Y a b p,boxWeight,boxEntry,star_mul,← Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul _ (Complex.normSq _),← Complex.mul_conj]
  simp only [Complex.star_def]
  ring

theorem Orthonormal.box_axis (ho : S.Orthonormal) (Y : BoxMark C j)
    (i : Fin m) (hi : j < i.val) (hm : j+i.val < m) :
    Y.pair P i (0:Fin n) =
      ∑ a, ∑ b, S.boxWeight P Y (i.val-(j+1)) (m-i.val-(j+1)) a b := by
  apply Complex.ofReal_injective
  rw [ho.box_expansion D _ _ _ hi hm]
  simp

theorem Orthonormal.box_bound (ho : S.Orthonormal) (Y : BoxMark C j)
    (i : Fin m) (p : Fin n) (hi : j < i.val) (hm : j+i.val < m) :
    |Y.pair P i p| ≤ Y.pair P i (0:Fin n) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,ho.box_expansion D _ _ _ hi hm,
    ho.box_axis D _ _ hi hm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
  rw [norm_mul,Complex.norm_of_nonneg (S.boxWeight_nonneg _ _ _ _ _ _),
    norm_star,norm_pow,S.ratio_norm,one_pow,mul_one]

end Quench.Potts.RowSpectrum
