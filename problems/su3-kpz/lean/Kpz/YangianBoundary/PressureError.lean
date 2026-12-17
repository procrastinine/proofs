import Kpz.YangianBoundary.CrossSpectrum

/-!
# Uniform linearization of a quantum Gibbs pressure

For each pair of eigenstates the scalar relative entropy admits an
elementary quadratic bound. The term containing the normalization
difference cancels after summation. This yields a dimension-free
estimate for any two Hermitian energies.
-/

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState

namespace EnergyBasis

private lemma scalar_lower {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p-q ≤ p * (Real.log p - Real.log q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have ht := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at ht
  linarith

private lemma positive_side {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : q ≤ p) (x : ℝ) :
    2*(p-q)*x ≤ (p-q)*(Real.log p-Real.log q) + (p+q)*x^2 := by
  have h := mul_le_mul_of_nonneg_left (scalar_lower hp hq) (sub_nonneg.mpr hd)
  apply le_of_mul_le_mul_left _ hp
  linarith [sq_nonneg (p-q-p*x),mul_nonneg (mul_nonneg hp.le hq.le) (sq_nonneg x)]

private lemma scalar_bound {p q x y t w : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : Real.log p - Real.log q = x+t) (hy : y = -x) (hw : 0 ≤ w) :
    let D := p*x*w + t*(p*w) - (p*w-q*w)
    0 ≤ D ∧ D ≤ p*x^2*w + q*y^2*w + (2*t)*(p*w-q*w) := by
  have ha := scalar_lower hp hq
  have hb := scalar_lower hq hp
  have hs : 2*(p-q)*x ≤ (p-q)*(Real.log p-Real.log q) + (p+q)*x^2 := by
    rcases le_total q p with h|h
    · exact positive_side hp hq h x
    · linarith [positive_side hq hp h (-x)]
  rw [he] at ha hs
  rw [show Real.log q-Real.log p = -(x+t) by linarith] at hb
  subst y
  exact ⟨by linarith [mul_le_mul_of_nonneg_right ha hw],
    by linarith [mul_le_mul_of_nonneg_right hb hw,mul_le_mul_of_nonneg_right hs hw]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H K : Matrix ι ι ℂ}

theorem remainder (hh : Hᴴ = H) (hk : Kᴴ = K) :
    let r := logZ K - logZ H + (gibbs H 1 (K-H)).re
    0 ≤ r ∧ r ≤ (gibbs H 1 ((K-H)*(K-H))).re + (gibbs K 1 ((H-K)*(H-K))).re := by
  obtain ⟨A⟩ := exists_basis hh
  obtain ⟨B⟩ := exists_basis hk
  let t := logZ K - logZ H
  let f := fun i j => A.prob i * A.gap B i j * A.overlap B i j +
    t*(A.prob i*A.overlap B i j) - (A.prob i*A.overlap B i j-B.prob j*B.overlap A j i)
  let g := fun i j => A.prob i * A.gap B i j^2 * A.overlap B i j +
    B.prob j * B.gap A j i^2 * B.overlap A j i +
    (2*t)*(A.prob i*A.overlap B i j-B.prob j*B.overlap A j i)
  have h (i j) : 0 ≤ f i j ∧ f i j ≤ g i j := by
    unfold f g
    rw [overlap_swap A B]
    exact scalar_bound (Real.exp_pos _) (Real.exp_pos _)
      (by rw [prob,prob,Real.log_exp,Real.log_exp]; unfold gap t; ring)
      (by unfold gap; ring) (Complex.normSq_nonneg _)
  have h₁ : ∑ i, ∑ j, B.prob j * B.overlap A j i = 1 := by rw [sum_comm,B.mass A hk]
  have h₂ : ∑ i, ∑ j, B.prob j * B.gap A j i ^ 2 * B.overlap A j i =
      (gibbs K 1 ((H-K)*(H-K))).re := by rw [sum_comm,← B.square A hk hh]
  have hA := A.mass B hh
  simp only [← Finset.mul_sum] at hA
  have hf : ∑ i, ∑ j, f i j = t + (gibbs H 1 (K-H)).re := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      hA,h₁,← A.mean B hh]
    ring
  have hg : ∑ i, ∑ j, g i j = (gibbs H 1 ((K-H)*(K-H))).re +
      (gibbs K 1 ((H-K)*(H-K))).re := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      hA,h₁,← A.square B hh hk,h₂]
    ring
  change 0 ≤ t + _ ∧ t + _ ≤ _
  rw [← hf,← hg]
  exact ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (h i j).1,
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).2⟩

end EnergyBasis

open EnergyBasis

theorem pressure_error {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H D : Matrix ι ι ℂ} (hh : Hᴴ = H) (hd : Dᴴ = D) :
    |Real.log (partition (H+D) 1).re - Real.log (partition H 1).re + (gibbs H 1 D).re| ≤
      2 * ‖D‖^2 := by
  have hk : (H+D)ᴴ = H+D := by rw [conjTranspose_add,hh,hd]
  obtain ⟨h₁,h₂⟩ := EnergyBasis.remainder hh hk
  rw [add_sub_cancel_left,show H-(H+D) = -D by abel,neg_mul_neg] at h₂
  rw [add_sub_cancel_left] at h₁
  have h {A : Matrix ι ι ℂ} (ha : Aᴴ = A) :
      (gibbs A 1 (D*D)).re ≤ ‖D‖^2 :=
    (Complex.re_le_norm _).trans ((norm_gibbs_le _ _ _ ha).trans
      ((norm_mul_le ..).trans_eq (sq _).symm))
  unfold logZ at h₁
  rw [abs_of_nonneg h₁,two_mul]
  exact h₂.trans (add_le_add (h hh) (h hk))

end Kpz.ThermalState
