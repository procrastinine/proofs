import Kpz.Profile.WaveAbelBrillouin

/-!
# Replacing a product of phases by a sum of imaginary parts

For a unit complex number the approximation by the exponential of
its imaginary part costs at most three times its real loss. This
extends to arbitrary signed multiplicities.
-/

noncomputable section
namespace Kpz.Profile.Cut.Abel

lemma phase_add (p q : ℝ) : phase (p + q) = phase p * phase q := by
  rw [phase_exp,phase_exp,phase_exp,← Complex.exp_add,Complex.ofReal_add,neg_add_rev,add_mul,add_comm]

lemma phase_zero : phase 0 = 1 := by simp [phase_exp]

lemma phase_negative (p : ℝ) : phase (-p) = (phase p)⁻¹ := by
  rw [phase_exp,phase_exp,Complex.ofReal_neg,neg_neg,neg_mul,Complex.exp_neg,inv_inv]

lemma phase_lipschitz (p q : ℝ) : ‖phase p - phase q‖ ≤ |p-q| := by
  have he : phase p - phase q = (phase (p-q)-1)*phase q := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [he,norm_mul,phase_norm,mul_one,norm_sub_rev,phase_gap]
  exact Dk_le_abs _

lemma phase_linear {p : ℝ} (h : |p| ≤ 1) : |(phase p).im + p| ≤ p^2 := by
  have hn : ‖-(p:ℂ) * Complex.I‖ = |p| := by simp
  have he := Complex.norm_exp_sub_one_sub_id_le (x := -(p:ℂ)*Complex.I) (by rwa [hn])
  rw [hn,sq_abs,←phase_exp] at he
  have hm := (Complex.abs_im_le_norm _).trans he
  simpa using hm

lemma approx_single {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - phase (-z.im)‖ ≤ 3*(1-z.re) := by
  have hm : |z.im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hz
  have hr : z.re ≤ 1 := (Complex.re_le_norm _).trans_eq hz
  have hn : ‖(z.im:ℂ) * Complex.I‖ = |z.im| := by simp
  have he := Complex.norm_exp_sub_one_sub_id_le (x := (z.im:ℂ)*Complex.I) (by rwa [hn])
  rw [hn,sq_abs] at he
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,hz,one_pow] at h
  have hi : z.im^2 ≤ 2*(1-z.re) := by nlinarith [sq_nonneg (1-z.re)]
  have ha : ‖z-(1+z.im*Complex.I)‖ = 1-z.re := by
    rw [show z-(1+z.im*Complex.I) = ((z.re-1:ℝ):ℂ) by
      push_cast; linear_combination -(Complex.re_add_im z)]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hr),neg_sub]
  rw [phase_exp,Complex.ofReal_neg,neg_neg]
  refine (norm_sub_le_norm_sub_add_norm_sub z (1+z.im*Complex.I) _).trans ?_
  rw [ha,norm_sub_rev (1+z.im*Complex.I),← sub_sub]
  linarith

lemma multiply_error {a b c d : ℂ} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,ha,hd,mul_one,one_mul])

lemma phase_nat {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z^k - phase (-((k:ℝ)*z.im))‖ ≤ 3*k*(1-z.re) := by
  induction k with
  | zero => simp [phase_zero]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,neg_add_rev,add_comm _ (-((k:ℝ)*z.im)),phase_add,pow_succ]
    have hu : ‖z^k‖ = 1 := by rw [norm_pow,hz,one_pow]
    exact (multiply_error hu (phase_norm _)).trans ((add_le_add ih
      (approx_single hz)).trans_eq (by ring))

lemma phase_integer {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    ‖z^k - phase (-((k:ℝ)*z.im))‖ ≤ 3*|(k:ℝ)| *(1-z.re) := by
  cases k with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast,zpow_natCast,Nat.abs_cast]
    exact phase_nat hz k
  | negSucc k =>
    rw [Int.negSucc_eq,← Nat.cast_succ,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast,neg_mul,phase_negative,
      zpow_neg,zpow_natCast]
    have ha : ‖z^(k+1)‖ = 1 := by rw [norm_pow,hz,one_pow]
    have hb := phase_norm (-(((k+1:ℕ):ℝ)*z.im))
    have ha' := norm_pos_iff.mp (zero_lt_one.trans_eq ha.symm)
    have hb' := norm_pos_iff.mp (zero_lt_one.trans_eq hb.symm)
    rw [← dist_eq_norm,dist_inv_inv₀ ha' hb',ha,hb,one_mul,div_one,dist_eq_norm]
    simpa using phase_nat hz (k+1)

lemma phase_product {α : Type} (I : Finset α) (z : α → ℂ) (h : ∀ i, ‖z i‖ = 1)
    (t : α → ℝ) (C : α → ℝ) (he : ∀ i, ‖z i - phase (t i)‖ ≤ C i) :
    ‖(∏ i ∈ I, z i) - phase (∑ i ∈ I, t i)‖ ≤ ∑ i ∈ I, C i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,phase_add]
    exact (multiply_error (h i) (phase_norm _)).trans (add_le_add (he i) ih)

end Kpz.Profile.Cut.Abel
