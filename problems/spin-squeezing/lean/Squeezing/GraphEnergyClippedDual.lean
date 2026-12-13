module

public import Squeezing.GraphEnergyClippedLaw

@[expose] public section

/-!
# Assembling the Fourier dual inequality

The input is a Cauchy–Schwarz estimate on each bond. Summing these
estimates preserves the total energy rather than a worst-case bond cost.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
variable {ι : Type} [Fintype ι] {ρ : ι → ℝ} {z : ι → Γ → ℝ}


theorem combine {w f a b : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hf : ∀ x, f x ^ 2 ≤ a x * b x) :
    (∑ x, w x * f x)^2 ≤ (∑ x, w x*a x) * (∑ x, w x*b x) := by
  have he (x : ι) : |f x| ≤ Real.sqrt (a x)*Real.sqrt (b x) := by
    rw [←Real.sqrt_mul (ha x)]
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (hf x))
  have hu := weighted_cauchy hw (fun x => Real.sqrt (a x)) (fun x => Real.sqrt (b x))
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hu
  rw [←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans hu
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (he x) (hw x)

namespace Walk
variable (p : Walk Γ)

theorem test_total (ρ : ι → ℝ) (z : ι → Γ → ℝ) (h : Mode Γ → ℝ) :
    (∑ e, p.w e * ∑ i, expect ρ (fun x => test e h (z x) i)) =
      2*∑ k, p.rate k * h k * (p.mixture (spectrum ρ z) k - spectrum ρ z k) := by
  have he (k : Mode Γ) : p.rate k * h k * (p.mixture (spectrum ρ z) k - spectrum ρ z k) =
      (∑ e, p.w e * step e k * bond (spectrum ρ z) e) * h k -
        p.rate k * h k * spectrum ρ z k := by
    rw [←p.mixture_eq]
    ring
  simp only [he]
  simp only [edge_test,rate,Finset.sum_mul,←sum_sub_distrib,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem square_total (hp : ∀ x, 0 ≤ ρ x) (ht : ∑ x, ρ x = 1)
    (hz : ∀ x i, (z x i)^2 = 1/4) (h : Mode Γ → ℝ) :
    (∑ e, p.w e * ∑ i, expect ρ (fun x => (test e h (z x) i)^2)) ≤
      ∑ k, p.rate k * (h k)^2 * (4*spectrum ρ z k+2) := by
  have hh (e : Γ) : p.w e * (∑ i, expect ρ (fun x => (test e h (z x) i)^2)) ≤
      p.w e * (∑ k, step e k * (h k)^2 * (4*spectrum ρ z k+2)) := by
    by_cases he : e = 0
    · simp [he,p.zero]
    refine mul_le_mul_of_nonneg_left (edge_square hp ht he h ?_) (p.nonneg e)
    intro x i
    rw [diff]
    have hu (j : Γ) : |z x j| ≤ 1/2 := le_of_sq_le_sq (by rw [sq_abs,hz];norm_num)
      (by norm_num)
    exact (abs_sub _ _).trans (by linarith only [hu i,hu (i+e)])
  refine (sum_le_sum fun e _ => hh e).trans_eq ?_
  simp only [rate,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

theorem of_edges (hp : ∀ x, 0 ≤ ρ x) (ht : ∑ x, ρ x = 1) (hz : ∀ x i, (z x i)^2 = 1/4)
    {c : Γ → Γ → ℝ} (hc : ∀ e i, 0 ≤ c e i)
    (hs : ∀ (e i : Γ) (h : Mode Γ → ℝ), (expect ρ (fun x => test e h (z x) i))^2 ≤
      (4*c e i) * expect ρ (fun x => (test e h (z x) i)^2)) :
    p.Estimate (spectrum ρ z) (∑ e, p.w e * ∑ i, c e i) := by
  have hn : 0 ≤ ∑ e, p.w e * ∑ i, c e i :=
    sum_nonneg fun e _ => mul_nonneg (p.nonneg e) (sum_nonneg fun i _ => hc e i)
  refine ⟨spectrum_valid hp ht hz,hn,fun h => ?_⟩
  have hh (e i : Γ) : 0 ≤ expect ρ (fun x => (test e h (z x) i)^2) :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  have hu (e : Γ) : (∑ i, expect ρ (fun x => test e h (z x) i))^2 ≤
      (4*∑ i, c e i) * (∑ i, expect ρ (fun x => (test e h (z x) i)^2)) := by
    simpa only [one_mul,←Finset.mul_sum] using combine (w:=fun _ => 1)
      (fun _ => zero_le_one) (fun i => mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hc e i))
      (hh e) (fun i => hs e i h)
  have hv := combine p.nonneg (fun e => mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (sum_nonneg (s:=univ) fun i _ => hc e i))
    (fun e => sum_nonneg (s:=univ) fun i _ => hh e i) hu
  rw [p.test_total,show (∑ e, p.w e * (4 * ∑ i, c e i)) =
    4*(∑ e, p.w e * ∑ i, c e i) by
      rw [Finset.mul_sum  _ _ (4:ℝ)]; exact sum_congr rfl fun _ _ => by ring] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left (p.square_total hp ht hz h) hn]

end Walk


end Squeezing.GraphEnergy.Clipped
