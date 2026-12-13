module

public import Quench.Kubo.Channels
public import Quench.Potts.RowCharges

/-!
# The real Fourier basis on a ring

Conjugate momenta probe the same even response. Summing their
cosine coefficients over the complete ring recovers the site
values including the origin and, when present, the antipode.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} [NeZero n]


/-- Angular momentum in lattice units. -/
def wave {n : ℕ} (k : Fin n) := 2*π*k.val/n

theorem wave_period (k : Fin n) : wave k * n = 2*π*k.val :=
  div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n)

theorem wave_allowed (k : Fin n) : ∃ l : ℤ, wave k * n = 2*π*l :=
  ⟨k.val,by rw [Int.cast_natCast,wave_period]⟩

omit [NeZero n] in
theorem wave_interchange (i k : Fin n) : wave i * k.val = wave k * i.val := by
  rw [wave,wave]
  ring

omit [NeZero n] in
theorem wave_principal (k : Fin n) : character (wave k) = principalCharge n ^ k.val := by
  rw [character,wave,principalCharge,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem wave_orthogonal (i j : Fin n) :
    (∑ k : Fin n, cos (wave k*i.val - wave k*j.val)) =
      if i = j then (n:ℝ) else 0 := by
  let a := character (wave i) * star (character (wave j))
  have ha (k : Fin n) : cos (wave k*i.val-wave k*j.val) = (a^k.val).re := by
    rw [wave_interchange k i,wave_interchange k j]
    have h : a^k.val = Complex.exp ((wave i*k.val-wave j*k.val:ℝ) * Complex.I) := by
      dsimp only [a,character]
      rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add,← Complex.exp_nat_mul]
      push_cast
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
      congr 1
      ring
    rw [h,Complex.exp_ofReal_mul_I_re]
  have he (k : Fin n) : character (wave k)*star (character (wave k)) = 1 := by
    simp [character,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [ha,← Complex.re_sum]
  split_ifs with hij
  · subst j
    simp [a,he]
  have h₀ : a ≠ 1 := by
    intro hx
    have h' := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (he j)) (hx.trans (he j).symm)
    rw [wave_principal,wave_principal] at h'
    exact hij (Fin.ext ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_inj i.isLt j.isLt h'))
  have hn : a^n = 1 := by
    rw [show a = _ from rfl,mul_pow,← star_pow,character_period (wave_allowed i),
      character_period (wave_allowed j),star_one,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun k => a^k),geom_sum_eq h₀,hn]
  simp

theorem wave_neg (k i : Fin n) :
    cos (wave k*(-i).val) = cos (wave k*i.val) ∧
      sin (wave k*(-i).val) = -sin (wave k*i.val) := by
  by_cases hi : i=0
  · simp [hi]
  rw [Fin.val_neg,ite_eq_right hi,Nat.cast_sub i.isLt.le,mul_sub,wave_period,
    mul_comm (2*π),cos_nat_mul_two_pi_sub,sin_nat_mul_two_pi_sub]
  simp

theorem wave_invert (g : Fin n → ℝ) (he : ∀ i, g (-i) = g i) (j : Fin n) :
    (∑ k : Fin n, cos (wave k*j.val) * (∑ i : Fin n, cos (wave k*i.val)*g i)) =
      n * g j := by
  have hz (k : Fin n) : ∑ i : Fin n, sin (wave k*i.val)*g i = 0 := by
    have h := Equiv.sum_comp (Equiv.neg (Fin n)) (fun i => sin (wave k*i.val)*g i)
    simp only [Equiv.neg_apply,fun i => (wave_neg k i).2,he,neg_mul,sum_neg_distrib] at h
    linarith
  have h (k : Fin n) :
      cos (wave k*j.val) * (∑ i : Fin n, cos (wave k*i.val)*g i) =
        ∑ i : Fin n, cos (wave k*j.val-wave k*i.val)*g i := by
    simp only [cos_sub,add_mul,sum_add_distrib,mul_assoc,← Finset.mul_sum,hz,mul_zero,add_zero]
  simp only [h]
  rw [sum_comm]
  simp only [← Finset.sum_mul,wave_orthogonal,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

end Quench.Potts.Kubo
end
