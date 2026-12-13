module

public import Squeezing.GraphEnergyClippedPathClip
public import Squeezing.GraphEnergyClippedPathOdd

@[expose] public section

/-!
# The clipped test on a spin interval

Its expected value dominates the negative bond observable up to a
single boundary contribution. Its squared norm costs at most a
constant times the squared length.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable (q : Fin (r+1) ↪ Fin N) (e : Fin r)

theorem diff_eval (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    ‖diff q e y z v‖^2/2 =
      1/4 - expval (field y z (q e.castSucc) * field y z (q e.succ)) v := by
  have hf := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (field_star y z (q e.castSucc))
  rw [diff,norm_sub_sq (𝕜:=ℂ),field_norm_sq h,field_norm_sq h,hv,
    hf.apply_clm,expval,mul_apply_eq_comp,RCLike.re_to_complex]
  ring

theorem diff_total (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    (∑ f : Fin r, ‖diff q f y z v‖^2/2) -
      ∑ i, ‖field y z (q i) v‖^2 = -bonds q v y z - 1/4 := by
  simp only [diff_eval q _ h hv,field_norm_sq h,hv,sum_sub_distrib,bonds,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem diff_bound (h : y^2+z^2=1) (hv : ‖v‖ = 1) : ‖diff q e y z v‖^2/2 ≤ 1/2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (diff_norm q e h v) 2
  rw [hv] at he
  linarith

namespace Spectrum
variable (s : Spectrum r)

def mask (q : Fin (r+1) ↪ Fin N) (v : Space N) (y z : ℝ) (f : Fin r) :=
  s.test (s.clip (fun i => field y z (q i) v)) f

theorem mask_eval (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    -bonds q v y z - 1/4 ≤
      ∑ f : Fin r, ((s.mask q v y z f f.castSucc - s.mask q v y z f f.succ) *
        (‖diff q f y z v‖^2/2) - ⟪diff q f y z v,sample q y z (s.mask q v y z f) v⟫_ℝ) := by
  rw [←diff_total q h hv]
  simp only [mask,s.test_diff]
  exact s.clipped_error (fun i => field y z (q i) v) (fun f => diff_bound q f h hv)

theorem mask_even_bound (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    ‖evenSample q e y z (s.mask q v y z e) v‖^2 ≤
      2*‖sample q y z (s.mask q v y z e) v‖^2 + 1/2 := by
  let a := s.mask q v y z e
  have hu : |(a e.castSucc-a e.succ)/2| ≤ 1/2 := by
    unfold a mask
    rw [s.test_diff,abs_of_nonneg (div_nonneg (s.gain_nn _ _) (by norm_num))]
    linarith only [s.gain_le (s.clip (fun i => field y z (q i) v)) e]
  have hw : ‖evenSample q e y z a v‖ ≤ ‖sample q y z a v‖ + 1/2 := by
    unfold evenSample
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hu (diff_norm q e h v) (norm_nonneg _) (by norm_num)).trans_eq
      (by rw [hv,mul_one])
  have he := pow_le_pow_left₀ (norm_nonneg _) hw 2
  change ‖evenSample q e y z a v‖^2 ≤ 2*‖sample q y z a v‖^2 + 1/2
  linarith only [he,sq_nonneg (‖sample q y z a v‖-1/2)]

theorem mask_cost (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    ∑ f : Fin r, ‖evenSample q f y z (s.mask q v y z f) v‖^2 ≤
      3/2*(r:ℝ)*(r+1) := by
  refine (sum_le_sum (s := univ) fun f _ => s.mask_even_bound q f h hv).trans ?_
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ht : ∑ f, ‖sample q y z (s.mask q v y z f) v‖^2 ≤ (r:ℝ)*(r+1)/2 :=
    s.clipped_cost (fun i => field y z (q i) v)
  linarith only [ht,sq_nonneg (r:ℝ)]

end Spectrum

end Path

end Squeezing.GraphEnergy.Clipped
