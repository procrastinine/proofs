module

public import Quench.Potts.Marks.BoxLineMono
public import Quench.Potts.Marks.Damping

/-!
# Control of a spatial point by a short block and a damped remainder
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
variable [Nonempty C] (D : Calibrated C P)

theorem boxPhase_approx (S : RowSpectrum C n) (a b : X) (hk : 0 < k) :
    1 ≤ S.boxPhase k a b + 2 * (k * (chord (S.line a) + chord (S.line b))) := by
  let z := (k:ℂ)⁻¹ * ∑ p : Fin k, S.ratio a b ^ p.val
  have he : 1-z = (k:ℂ)⁻¹ * ∑ p : Fin k, (1 - S.ratio a b^p.val) := by
    simp only [z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,mul_sub,inv_mul_cancel₀ (show (k:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk.ne')]
  have hh : ‖1-z‖ ≤ ((k:ℝ) * (chord (S.line a) + chord (S.line b))) * ‖(1:ℂ)‖ := by
    rw [he,norm_mul,norm_inv,Complex.norm_natCast,norm_one,mul_one,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    have hsum (r : ℝ) : k*r = ∑ _p : Fin k, r := by simp
    rw [hsum]
    exact sum_le_sum fun p _ => (S.ratio_power a b p.val).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.isLt.le)
        (add_nonneg (chord_nonneg _) (chord_nonneg _)))
  simpa only [norm_one,one_pow,mul_one,z,boxPhase] using square_approximation
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (chord_nonneg _) (chord_nonneg _))) hh

variable [NeZero n] {d : ℕ}
include D

theorem damped_box (S : RowSpectrum C n) (Y : BoxMark C j)
    (hd : 0 < d) (hn : d ≤ n) (hk : 0 < k) (hkd : phaseScale * k ≤ d) (t s : ℕ) :
    (∑ a, ∑ b, S.boxWeight P Y (t+d) (s+d) a b) ≤
      (∑ a, ∑ b, S.boxWeight P Y (t+d) (s+d) a b * S.boxPhase k a b) +
        1/8 * (∑ a, ∑ b, S.boxWeight P Y t s a b) := by
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hp := mul_nonneg (pow_nonneg (S.base_nonneg P a) d) (pow_nonneg (S.base_nonneg P b) d)
  have he := mul_le_mul_of_nonneg_left (S.boxPhase_approx a b hk) hp
  rw [mul_one,mul_add] at he
  have hv := he.trans (add_le_add le_rfl (S.damped_pair D a b hd hn hkd))
  have hu := mul_le_mul_of_nonneg_right hv (S.boxWeight_nonneg P Y t s a b)
  simp only [boxWeight,pow_add] at hu ⊢
  convert hu using 1 <;> ring

theorem Orthonormal.box_step (ho : S.Orthonormal) (Y : BoxMark C j)
    [NeZero m] {u : ℕ} [NeZero u]
    (hp : ∀ (i : Fin m) (p : Fin n), 0 ≤ Y.pair P i p)
    (hk : 4*(j+1) ≤ k) (ht : k ≤ t) (hm : 2*t ≤ m)
    (hd : 0 < d) (hn : d ≤ n) (hkd : phaseScale*k ≤ d)
    (hdt : j+d < t) (hu : u = m-2*d) :
    Y.pair P (Fin.ofNat m t) (0:Fin n) ≤ 2 * Y.block P n m k +
      1/8 * Y.pair P (Fin.ofNat u (t-d)) (0:Fin n) := by
  have h₁ : (Fin.ofNat m t).val = t := Nat.mod_eq_of_lt (by omega)
  have h₂ : (Fin.ofNat u (t-d)).val = t-d := Nat.mod_eq_of_lt (by omega)
  refine le_trans ?_ (add_le_add (ho.line_block D Y hp hk
    (Fin.ofNat m t) (by omega) (by omega)) le_rfl)
  rw [ho.box_axis D _ _ (by omega) (by omega),ho.box_line D _ _ _ (by omega) (by omega),
    ho.box_axis D _ _ (by omega) (by omega),h₁,h₂,
    show t-(j+1)=t-d-(j+1)+d by omega,
    show m-t-(j+1)=u-(t-d)-(j+1)+d by omega]
  exact S.damped_box D Y hd hn (by omega) hkd _ _

end Quench.Potts.RowSpectrum
