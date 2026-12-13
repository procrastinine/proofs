module

public import Squeezing.WardPrepared
public import Squeezing.SpectrumRadius
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Finite pointer readout

A discrete Fourier transform preserves the unconditional quantum channel.
Phase resolution is controlled by a first difference before the transform.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N n : ℕ} [NeZero n]

def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

theorem primitive (n : ℕ) [NeZero n] : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne _)

def phase (j : Fin n) := root n ^ j.val

theorem phase_norm (j : Fin n) : ‖phase j‖ = 1 := by
  rw [phase,norm_pow,(primitive n).norm'_eq_one (NeZero.ne _),one_pow]

theorem phase_star (j : Fin n) : star (phase j) * phase j = 1 := by
  rw [Complex.star_def,RCLike.conj_mul,phase_norm]
  simp

theorem phase_pow (j : Fin n) : phase j ^ n = 1 := by
  rw [phase,←pow_mul,mul_comm,pow_mul,(primitive n).pow_eq_one,one_pow]

def entry (j i : Fin n) : ℂ := (↑(Real.sqrt n))⁻¹ * phase i ^ j.val

omit [NeZero n] in
theorem entry_eq (j i : Fin n) :
    entry j i = (↑(Real.sqrt n))⁻¹ * phase j ^ i.val := by
  simp only [entry,phase,←pow_mul]
  rw [Nat.mul_comm]

omit [NeZero n] in
theorem entry_product (i k j : Fin n) :
    star (entry j i) * entry j k = (n:ℂ)⁻¹ * (star (phase i) * phase k)^j.val := by
  have hn : (↑(Real.sqrt n) : ℂ)^2 = (n:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  simp only [entry,star_mul,star_pow,Complex.star_def,map_inv₀,Complex.conj_ofReal,mul_pow]
  conv_rhs => lhs; rw [←hn,sq,mul_inv]
  ring

theorem orthogonal (i k : Fin n) :
    ∑ j, star (entry j i) * entry j k = if i = k then 1 else 0 := by
  simp_rw [entry_product]
  rw [←Finset.mul_sum]
  split
  next h =>
    subst k
    simp only [phase_star,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne _))
  next h =>
    have hn : star (phase i) * phase k ≠ 1 := by
      intro he
      have eq : phase i = phase k := by
        calc phase i = phase i * (star (phase i)*phase k) := by rw [he,mul_one]
          _ = (star (phase i)*phase i)*phase k := by ring
          _ = phase k := by rw [phase_star,one_mul]
      exact h (Fin.ext ((primitive n).pow_inj i.isLt k.isLt eq))
    rw [Fin.sum_univ_eq_sum_range (fun j => (star (phase i)*phase k)^j) n]
    have hs := mul_geom_sum (star (phase i)*phase k) n
    rw [mul_pow,←star_pow,phase_pow,phase_pow,star_one,mul_one,sub_self] at hs
    rw [(mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hn),mul_zero]

def fourier (A : Fin n → Op N) (j : Fin n) := ∑ i, entry j i • A i

theorem star_total {ι : Type*} [Fintype ι] (A : ι → Op N) :
    star (∑ i, A i) = ∑ i, star (A i) := star_sum Finset.univ A

theorem channel (A : Fin n → Op N) (T : Op N) :
    ∑ j, star (fourier A j)*T*fourier A j = ∑ i, star (A i)*T*A i := by
  simp only [fourier,star_total,star_const,Finset.sum_mul,Finset.mul_sum,
    scalar_mul,mul_scalar,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul]
  simp_rw [mul_comm (entry _ _) (star _),orthogonal]
  simp

theorem square_total {ι : Type*} [Fintype ι] (A : ι → Op N) (v : Space N) :
    (inner ℂ v ((∑ i, star (A i)*A i) v)).re = ∑ i, ‖A i v‖^2 := by
  simp only [sum_apply,inner_sum,Complex.re_sum,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,norm_square]

theorem parseval (A : Fin n → Op N) (v : Space N) :
    ∑ j, ‖fourier A j v‖^2 = ∑ i, ‖A i v‖^2 := by
  have hc := channel A 1
  simp only [mul_one] at hc
  rw [←square_total,hc,square_total]

theorem entry_next (j i : Fin n) : entry j (i+1) = phase j * entry j i := by
  have hp : phase j ^ (i+1).val = phase j^i.val * phase j := by
    cases n with
    | zero => exact (Fin.elim0 i)
    | succ n =>
      rw [Fin.val_add_one]
      split
      next h =>
        subst i
        rw [Fin.val_last,←pow_succ,phase_pow,pow_zero]
      next => exact pow_succ _ _
  rw [entry_eq,entry_eq,hp]
  ring

theorem difference (A : Fin n → Op N) (U : Op N) (j : Fin n) :
    U*fourier A j - star (phase j) • fourier A j =
      fourier (fun i => U*A i - A (i+1)) j := by
  simp only [fourier,Finset.mul_sum,mul_scalar,smul_sub,Finset.sum_sub_distrib]
  congr 1
  conv_lhs => arg 2; rw [←Equiv.sum_comp (Equiv.addRight (1 : Fin n))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change star (phase j) • (entry j (i+1) • A (i+1)) = _
  rw [entry_next,smul_smul,←mul_assoc,phase_star,one_mul]

theorem difference_energy (A : Fin n → Op N) (U : Op N) (v : Space N) :
    ∑ j, ‖(U*fourier A j - star (phase j) • fourier A j) v‖^2 =
      ∑ i, ‖(U*A i - A (i+1)) v‖^2 := by
  simp_rw [difference]
  exact parseval _ _

end Squeezing.Velocity.Pointer
