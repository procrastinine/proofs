module

public import Quench.Potts.Torus.SpinRectangle

/-!
# Projection onto one physical momentum difference

Translation of the second real spin produces the conjugate phase
ratio. Multiplying by a character and summing therefore selects
the corresponding momentum difference, including degeneracies.
The projected trace is nonnegative.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {m n : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P)
  {S : RowSpectrum C n} (h : S.Orthonormal) {ω : ℂ}

local notation "X" => (Fin n → C)

theorem phase_period (L : RowLine C (finRotate n)) :
    phase L ^ n = 1 := by
  have he : ((finRotate n).symm : Equiv.Perm (Fin n))^n = 1 := by
    change (finRotate n)⁻¹ ^ n = 1
    rw [inv_pow,finRotate_period,inv_one]
  exact L.perm_period L.physical_shift_eigen he

theorem ratio_period (S : RowSpectrum C n) (a b : X) : S.ratio a b ^ n = 1 := by
  rw [ratio, mul_pow, ← star_pow,phase_period,phase_period,star_one,one_mul]

theorem ratio_exp (S : RowSpectrum C n) (a b : X) :
    S.ratio a b = Complex.exp (((S.line b).momentum - (S.line a).momentum : ℝ) * Complex.I) := by
  rw [ratio,phase,phase,(S.line a).physical_shift_exp,(S.line b).physical_shift_exp,
    Complex.star_def,← Complex.exp_conj,← Complex.exp_add,Complex.ofReal_sub]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

theorem ratio_sum (S : RowSpectrum C n) (a b : X) (hω : ω^n = 1) :
    (∑ p : Fin n, ω^p.val * star (S.ratio a b ^ p.val)) =
      if S.ratio a b = ω then (n:ℂ) else 0 := by
  have he : S.ratio a b * star (S.ratio a b) = 1 := by
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,S.ratio_norm]
  simp only [star_pow,← mul_pow]
  split
  · rename_i h₁
    simp only [← h₁,he,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rename_i h₁
  have hn : ω * star (S.ratio a b) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro hz
    exact h₁ (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one he) (he.trans hz.symm))
  rw [Fin.sum_univ_eq_sum_range (fun p => (ω * star (S.ratio a b))^p)]
  apply mul_right_cancel₀ hn
  rw [geom_sum_mul,mul_pow,hω,← star_pow,S.ratio_period,star_one,one_mul,sub_self,zero_mul]

variable [NeZero n]

def strength (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (t s : ℕ) (a b : Fin n → C) :=
  S.base P a ^ s * S.base P b ^ t * ‖S.spin f a b‖^2

def mode (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (t s : ℕ) (ω : ℂ) :=
  ∑ a, ∑ b, if S.ratio a b = ω then S.strength P f t s a b else 0

omit [Nonempty C] in
theorem strength_nonneg (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (t s : ℕ) (a b : X) : 0 ≤ S.strength P f t s a b :=
  mul_nonneg (mul_nonneg (pow_nonneg (S.base_nonneg _ _) _)
    (pow_nonneg (S.base_nonneg _ _) _)) (sq_nonneg _)

omit [Nonempty C] in
theorem mode_nonneg (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (t s : ℕ) (ω : ℂ) : 0 ≤ S.mode P f t s ω :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    ite_nonneg (S.strength_nonneg P f t s a b) le_rfl

variable [NeZero m]
include h D

theorem Orthonormal.correlation_expansion (f : C → ℝ) (i : Fin m) (p : Fin n) :
    (correlation P f i p : ℂ) =
      ∑ a, ∑ b, (S.strength P f i.val (m-i.val) a b : ℂ) *
        star (S.ratio a b ^ p.val) := by
  change ((Heat.spinWord (SpinTorus.transfer C n (scale P) (bond l)) (fun x => f (x 0))
    (fun x => f (x p)) i.val (m-i.val) : ℝ) : ℂ) = _
  rw [h.expansion D]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [S.spin_site f a b p, star_mul, strength, Complex.ofReal_mul]
  change _ * (S.spin f a b * _) = _
  have he : S.spin f a b * star (S.spin f a b) = ((‖S.spin f a b‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_mul,← he]
  ring

theorem Orthonormal.project (f : C → ℝ) (i : Fin m) (hω : ω^n = 1) :
    (∑ p : Fin n, ω^p.val * (correlation P f i p : ℂ)) =
      (n:ℂ) * (S.mode P f i.val (m-i.val) ω : ℂ) := by
  simp only [h.correlation_expansion D,mode,Complex.ofReal_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [mul_left_comm _ (↑(S.strength P f i.val (m-i.val) a b):ℂ)]
  rw [← Finset.mul_sum,S.ratio_sum a b hω]
  split <;> simp [mul_comm]

theorem Orthonormal.mode_bound (f : C → ℝ) (i : Fin m) (hω : ω^n = 1) :
    S.mode P f i.val (m-i.val) ω ≤
      (∑ p : Fin n, |correlation P f i p|) / n := by
  have hn := NeZero.pos n
  have h₁ : ‖ω‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow,hω,norm_one,one_pow]
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he := norm_sum_le univ (fun p : Fin n => ω^p.val * (correlation P f i p : ℂ))
  rw [h.project D f i hω, norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (S.mode_nonneg _ _ _ _ _)] at he
  simpa only [norm_mul,norm_pow,h₁,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs] using he

end Quench.Potts.RowSpectrum
