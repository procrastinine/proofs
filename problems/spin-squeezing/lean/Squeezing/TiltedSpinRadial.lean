module

public import Squeezing.TiltedSpinWords

@[expose] public section

/-!
# Fluctuation words on a fixed radial eigenspace

Each term in the commutator has the original word length. Iteration
therefore costs a factor linear in the length added to the eigenvalue
of the sum of squares.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry Velocity GraphCost TowerIdentity
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open GraphEnergy (ad ad_eq ad_mul)

variable {f R : ℝ} {v : Space N}

theorem Word.commutator (hm : 0 ≤ m) (h : Word m k U) (j : Word m l V)
    (hb : ∀ W : Op N, Word m (l+k) W → ‖W v‖ ≤ R) :
    ‖(V * ad (fluctuationOp N m) U) v‖ ≤ k*(2*N*m*R) := by
  induction h generalizing V l with
  | unit => simp [ad_eq]
  | @cons k A W ha hw ih =>
    obtain ⟨B,z,hB,hz,he⟩ := ha.replace hm
    have hi := ih (j.append ha.word) (by rw [show l+1+k = l+(k+1) by omega]; exact hb)
    have hj := hb _ (j.append (Word.cons hB hw))
    rw [ad_mul,he,mul_add,scalar_mul,mul_scalar,←mul_assoc V A,add_apply,
      smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hi,mul_le_mul hz hj (norm_nonneg _) (by positivity)]

theorem Letter.next (h : Letter m T) (he : fluctuationOp N m v = (f:ℂ) • v) (U : Op N) :
    ‖(T*U) v‖^2 ≤ f*‖U v‖^2 + ‖U v‖ * ‖ad (fluctuationOp N m) U v‖ := by
  have hi : fluctuationOp N m (U v) = (f:ℂ) • (U v) + ad (fluctuationOp N m) U v := by
    rw [ad_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,he,map_smul]
    abel
  rw [mul_apply_eq_comp]
  refine (h.dominated _).trans ?_
  rw [expval,hi,inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,
    Ward.norm_square]
  exact add_le_add_right ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) _

theorem uniform_word (hm : 0 ≤ m) (hv : ‖v‖ = 1) (hf : 0 ≤ f)
    (he : fluctuationOp N m v = (f:ℂ) • v) (hR : 0 ≤ R) (k : ℕ)
    (hb : f + 2*N*m*k ≤ R^2) (T : Op N) (h : Word m k T) : ‖T v‖ ≤ R^k := by
  induction k generalizing T with
  | zero => cases h; simp [hv]
  | succ k ih =>
    cases h with
    | @cons _ A W ha hw =>
      have hb' : f + 2*N*m*k ≤ R^2 := by
        push_cast at hb
        linarith only [hb,mul_nonneg (by positivity : (0:ℝ) ≤ 2*N) hm]
      have hi := ih hb'
      have hj := hw.commutator hm Word.unit (by rw [zero_add]; exact hi)
      rw [one_mul] at hj
      have hu := hi W hw
      apply le_of_sq_le_sq _ (by positivity)
      refine (ha.next he W).trans ?_
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hf)
        (mul_le_mul hu hj (norm_nonneg _) (by positivity))).trans ?_
      rw [pow_succ R k]
      linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg (R^k))]

theorem Word.radial (h : Word m k T) (hm : 0 ≤ m) (hv : ‖v‖ = 1) (hf : 0 ≤ f)
    (he : fluctuationOp N m v = (f:ℂ) • v) :
    ‖T v‖^2 ≤ (f+2*N*m*k)^k := by
  have hu : 0 ≤ f+2*N*m*k := by positivity
  have hh := uniform_word hm hv hf he (Real.sqrt_nonneg _) k (Real.sq_sqrt hu).symm.le T h
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by rw [←pow_mul,mul_comm k 2,pow_mul,
    Real.sq_sqrt hu])

end Squeezing.TiltedSpin
