module

public import Squeezing.DiagonalPressureMeasurement

@[expose] public section

/-!
# Diagonal tests and relative entropy
-/

noncomputable section
namespace Squeezing.DiagonalPressure
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity GibbsSymmetry Ward
open scoped InnerProductSpace
variable {N : ℕ} {ρ σ A B D : Op N} {p q x s : ℝ}

variable {ι : Type*} [Fintype ι]
  (a : Frame ρ A) (b : Frame σ B) (e : OrthonormalBasis ι ℂ (Space N))

theorem expansion (hd : D.toLinearMap.IsSymmetric) :
    mean ρ (D*B*D) - mean ρ (D^2*A) =
      ∑ z, a.p z.1*‖element a b D z‖^2*(Real.log (b.p z.2)-Real.log (a.p z.1)) := by
  rw [a.diagonal,a.diagonal,←Finset.sum_sub_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := WeightedTorque.expval_shift hd _ (a.log_eigen i) 0
  rw [Complex.ofReal_zero,show (0:ℂ) • (1:Op N) = 0 by ext v; simp,add_zero,add_zero] at h
  rw [WeightedTorque.expval_pull hd,h,diagonal_form _ b.basis _ b.log_eigen,
    ←b.basis.sum_sq_norm_inner_right (D (a.basis i)),Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [element]
  ring

include a b in
/-- An arbitrary diagonal test in the comparison of two faithful states. -/
theorem diagonal (x : ι → ℝ) (he : ∀ i, D (e i) = (x i : ℂ) • e i) :
    mean ρ (D*B*D) - mean ρ (D^2*A) ≤
    ∑ k, expval ρ (e k)*(x k)^2*(Real.log (expval σ (e k))-Real.log (expval ρ (e k))) := by
  have h : D = spectral e x := on_basis e (fun i => (he i).trans (spectral_level e x i).symm)
  rw [h,expansion a b (fun v w => (spectral_move e x v w).symm)]
  exact measured a b e x

include a b in
theorem relative :
    ∑ k, expval ρ (e k)*(Real.log (expval ρ (e k))-Real.log (expval σ (e k))) ≤
      mean ρ (A-B) := by
  have h := diagonal a b e (D:=1) (fun _ => 1)
    (fun i => by rw [one_apply_eq_self,Complex.ofReal_one,one_smul])
  rw [one_pow,one_mul,mul_one,one_mul] at h
  rw [mean_sub,←neg_le_neg_iff,←Finset.sum_neg_distrib,neg_sub]
  simpa only [one_pow,mul_one,←mul_neg,neg_sub] using h

/-- The scalar logarithmic sum bound, also for tests with zeros. -/
theorem log_sum (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (h : ∑ i, q i = 1) :
    (∑ i, p i*(Real.log (q i)-Real.log (p i))) ≤
      - (∑ i, p i)*Real.log (∑ i, p i) := by
  let z := ∑ i, p i
  have hz : 0 ≤ z := Finset.sum_nonneg fun i _ => hp i
  have h₀ (i) : p i*(Real.log (q i)-Real.log (p i)) ≤
      z*q i-p i-p i*Real.log z := by
    rcases (hp i).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul,sub_zero,sub_zero]
      exact mul_nonneg hz (hq i).le
    have ht : 0 < z := h.trans_le (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i))
    have hu := Real.log_le_sub_one_of_pos (show 0 < z*q i/p i by have := hq i; positivity)
    rw [Real.log_div (mul_pos ht (hq i)).ne' h.ne',Real.log_mul ht.ne' (hq i).ne',
      le_sub_iff_add_le,le_div_iff₀ h] at hu
    linarith only [hu]
  refine (Finset.sum_le_sum (fun i _ => h₀ i)).trans_eq ?_
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,h,mul_one,←Finset.sum_mul]
  dsimp [z]
  ring

include a b in
theorem tested (x : ι → ℝ) (he : ∀ i, D (e i) = (x i : ℂ) • e i) :
    mean ρ (D*B*D) - mean ρ (D^2*A) -
      mean ρ (D^2*spectral e (fun i => Real.log ((x i)^2))) ≤
    - mean ρ (D^2)*Real.log (mean ρ (D^2)) := by
  have hd : ∀ i, (D^2) (e i) = ((x i^2:ℝ):ℂ) • e i := fun i => by
    rw [sq,mul_apply_eq_comp,he,map_smul,he,smul_smul,Complex.ofReal_pow,sq]
  have hl : ∀ i, (D^2*spectral e (fun i => Real.log ((x i)^2))) (e i) =
      ((x i^2*Real.log ((x i)^2):ℝ):ℂ) • e i := fun i => by
    rw [mul_apply_eq_comp,spectral_level,map_smul,hd,smul_smul,Complex.ofReal_mul,mul_comm]
  rw [Density.mean_eigen e hl,Density.mean_eigen e hd]
  apply le_trans (sub_le_sub (diagonal a b e x he) le_rfl)
  rw [←Finset.sum_sub_distrib]
  refine le_trans (b := ∑ i, (expval ρ (e i)*x i^2) *
    (Real.log (expval σ (e i))-Real.log (expval ρ (e i)*x i^2))) ?_
    (log_sum _ _ (fun i => mul_nonneg (pos e i a).le (sq_nonneg _))
      (fun i => pos e i b) (b.density.trace_in e))
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  by_cases hh : x i = 0
  · simp [hh]
  rw [Real.log_mul (pos e i a).ne' (pow_ne_zero 2 hh)]
  ring

end Squeezing.DiagonalPressure
