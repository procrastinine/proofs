module

public import Quench.Potts.Marks.Spectrum
public import Quench.Potts.Torus.SquareChords

/-!
# Translation law for a local spin and its finite spatial average

The phase ratio is fixed by the orientation of physical translation.
On each matrix element a block average therefore differs from one
site by at most the side length times a pair of momentum chords.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C]
  {n k : ℕ} (S : RowSpectrum C n)

local notation "X" => (Fin n → C)

def ratio (S : RowSpectrum C n) (i j : Fin n → C) :=
  star (phase (S.line i)) * phase (S.line j)

def spin (S : RowSpectrum C n) [NeZero n] (f : C → ℝ) (i j : Fin n → C) :=
  S.entry (fun x => f (x 0)) i j

variable [Nonempty C]

theorem ratio_norm (i j : X) : ‖S.ratio i j‖ = 1 := by
  rw [ratio,norm_mul,norm_star,phase_norm,phase_norm,mul_one]

theorem ratio_chord (i j : X) :
    ‖1 - S.ratio i j‖ ≤ chord (S.line i) + chord (S.line j) := by
  let a := phase (S.line i)
  let b := phase (S.line j)
  have he : (1:ℂ) - S.ratio i j = star (1-a) + star a * (1-b) := by
    rw [star_sub,star_one]
    change (1:ℂ) - star a * b = _
    ring
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_star,norm_star,show ‖a‖ = 1 from phase_norm _,one_mul]
  rfl

theorem ratio_power (i j : X) (k : ℕ) :
    ‖1 - S.ratio i j ^ k‖ ≤ (k:ℝ) * (chord (S.line i) + chord (S.line j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 1 - S.ratio i j^(k+1) =
        (1-S.ratio i j^k) + S.ratio i j^k * (1-S.ratio i j) := by ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [norm_mul,norm_pow,S.ratio_norm,one_pow,one_mul]
    exact S.ratio_chord i j

theorem vector_rotate (i : X) (x : X) :
    (S.line i).v (x ∘ (finRotate n).symm) = phase (S.line i) * (S.line i).v x := by
  rw [← shift_apply _ (S.line i).v]
  exact congrFun (S.line i).physical_shift_eigen x

theorem entry_rotate (f : C → ℝ) (i j : X) (p : Fin n) :
    S.entry (fun x => f (x (finRotate n p))) i j =
      S.ratio i j * S.entry (fun x => f (x p)) i j := by
  let e := (finRotate n).arrowCongr (Equiv.refl C)
  rw [entry_sum,entry_sum,Finset.mul_sum]
  refine Fintype.sum_equiv e.symm _ _ fun x => ?_
  generalize hu : e.symm x = y
  have hx : x = y ∘ (finRotate n).symm := (e.symm_apply_eq.mp hu)
  rw [hx,S.vector_rotate,S.vector_rotate,star_mul,Function.comp_apply,Equiv.symm_apply_apply,ratio]
  ring

variable [NeZero n]

theorem spin_shift (f : C → ℝ) (i j : X) (p : ℕ) :
    S.entry (fun x => f (x (Fin.ofNat n p))) i j = S.ratio i j ^ p * S.spin f i j := by
  induction p with
  | zero => simp [spin,Fin.ofNat_eq_cast]
  | succ p ih =>
    rw [show Fin.ofNat n (p+1) = Fin.ofNat n p + 1 from Fin.ext (Nat.add_mod p 1 n),
      ← finRotate_apply, S.entry_rotate, ih, pow_succ', mul_assoc]

theorem spin_site (f : C → ℝ) (i j : X) (p : Fin n) :
    S.entry (fun x => f (x p)) i j = S.ratio i j ^ p.val * S.spin f i j := by
  simpa only [show Fin.ofNat n p.val = p from Fin.ext (Nat.mod_eq_of_lt p.isLt)]
    using S.spin_shift f i j p.val

theorem spin_average (f : C → ℝ) (i j : X) (k : ℕ) :
    S.entry (Heat.sample k f) i j =
      (k:ℂ)⁻¹ * ∑ p : Fin k, S.ratio i j ^ p.val * S.spin f i j := by
  simp only [← S.spin_shift,entry_sum,Heat.sample,Heat.intervalMean,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  ring

theorem spin_approximation (f : C → ℝ) (i j : X) (hk : 0 < k) :
    ‖S.spin f i j - S.entry (Heat.sample k f) i j‖ ≤
      (k:ℝ) * (chord (S.line i) + chord (S.line j)) * ‖S.spin f i j‖ := by
  have he : S.spin f i j - S.entry (Heat.sample k f) i j =
      (k:ℂ)⁻¹ * ∑ p : Fin k, (1 - S.ratio i j^p.val) * S.spin f i j := by
    rw [S.spin_average]
    simp only [sub_mul,one_mul,sum_sub_distrib, sum_const, card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_sub,← mul_assoc,inv_mul_cancel₀ (show (k:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk.ne'),one_mul]
  rw [he,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have hsum (r : ℝ) : k*r = ∑ _p : Fin k, r := by simp
  rw [hsum]
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((S.ratio_power i j p.val).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.isLt.le)
      (add_nonneg (chord_nonneg _) (chord_nonneg _)))) (norm_nonneg _)

end Quench.Potts.RowSpectrum
