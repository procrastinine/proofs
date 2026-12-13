module

public import Mbl.Counting.RarePatternScale

/-!
# Exceptional fractions from weighted exponential moments

A sector or energy window can have polynomially small mass in the
reference state. The exponential moment bound gives an estimate for
the total weight of the exceptional vectors. The lower bound on the
weight of each vector then gives an estimate relative to the dimension
of the prescribed space, even for an incomplete orthonormal family.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.MultipleCuts

open Finset Real Filter

variable {ι : Type*} [Fintype ι] {w u : ι → ℝ} {M r D G N p ε δ : ℝ}

/-- No normalization of the weights of this family is required. -/
theorem chernoff (hw : ∀ i, 0 ≤ w i)
    (hmgf : ∑ i, w i * exp (u i) ≤ exp M) (S : Finset ι)
    (hs : ∀ i ∈ S, M+r ≤ u i) :
    ∑ i ∈ S, w i ≤ exp (-r) := by
  apply le_of_mul_le_mul_right _ (exp_pos (M+r))
  rw [sum_mul,← exp_add,show -r+(M+r) = M by ring]
  refine (sum_le_sum (g := fun i => w i * exp (u i)) fun i hi =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hs i hi)) (hw i)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg (hw i) (exp_pos _).le)).trans hmgf

/-- D is the ambient dimension. The lower bound can vary over the
members of the orthonormal family as long as it is uniform from below. -/
theorem exceptional_count (hD : 0 ≤ D) (hG : 0 < G) (hN : 0 < N)
    (hw : ∀ i, 0 ≤ w i) (hmin : ∀ i, G*N^(-p) ≤ D*w i)
    (hmgf : ∑ i, w i * exp (u i) ≤ exp M) (S : Finset ι)
    (hs : ∀ i ∈ S, M+r ≤ u i)
    (hr : N^(1-ε) + p*log N - log G ≤ r) :
    (S.card:ℝ) ≤ D*exp (-(N^(1-ε))) := by
  have h : exp (-r) ≤ exp (-(N^(1-ε))) * (G*N^(-p)) := by
    rw [rpow_def_of_pos hN (-p),← exp_log hG,← exp_add,← exp_add,exp_le_exp]
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < G*N^(-p) by positivity)
  rw [← nsmul_eq_mul,← sum_const,mul_assoc]
  refine (sum_le_sum (g := fun i => D*w i) fun i _ => hmin i).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((chernoff hw hmgf S hs).trans h) hD

private theorem dominates_log {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, log n ≤ (n:ℝ)^a := by
  have hs := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop ha).bound (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hs,eventually_ge_atTop 1] with n hl hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simpa only [one_mul,norm_of_nonneg (log_nonneg hp),
    norm_of_nonneg (zero_le_one.trans (one_le_rpow hp ha.le))] using hl

/-- A polynomial loss is harmless for any fixed power of the clean
length. The size threshold is uniform over all larger collections
of cuts, all lengths up to log N and all ambient dimensions. -/
theorem room (hε : 0 < ε) (he : ε < 1) (hδ : 0 < δ) (G : ℝ) (hp : 0 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ L m : ℝ, 0 < L → L ≤ log n → (n:ℝ)^(1-ε/2) ≤ m →
      (n:ℝ)^(1-ε) + p*log n - log G ≤ m*L^(-δ) := by
  have ha : 0 < ε/4 := by positivity
  have hu := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1+p+|log G|))
  filter_upwards [hu,dominates_log (show 0 < 1-ε by linarith),
    dominates_log (div_pos ha hδ),eventually_ge_atTop 1] with n hn hs ht hn₀
  intro L m hL hl hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
  have h₀ := zero_lt_one.trans_le hn'
  have h₁ := one_le_rpow hn' (show 0 ≤ 1-ε by linarith)
  change 1+p+|log G| ≤ (n:ℝ)^(ε/4) at hn
  have h₂ : L^δ ≤ (n:ℝ)^(ε/4) := by
    refine (rpow_le_rpow hL.le (hl.trans ht) hδ.le).trans_eq ?_
    rw [← rpow_mul h₀.le, div_mul_cancel₀ _ hδ.ne']
  have h₃ : (n:ℝ)^(1-ε) + p*log n - log G ≤ (n:ℝ)^(1-ε) * (n:ℝ)^(ε/4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hs hp,neg_le_abs (log G),
      le_mul_of_one_le_left (abs_nonneg (log G)) h₁]
  rw [rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hL _)]
  refine le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
    ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  rw [← rpow_add h₀,← rpow_add h₀,show 1-ε+ε/4+ε/4 = 1-ε/2 by ring]
  exact hm

end Mbl.Counting.MultipleCuts
