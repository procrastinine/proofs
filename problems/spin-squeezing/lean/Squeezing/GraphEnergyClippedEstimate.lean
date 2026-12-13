module

public import Squeezing.GraphEnergyClippedOverlap

@[expose] public section

/-!
# Measuring the deficit with a state-dependent test

A mode contributes to the test precisely when its intensity falls below
its mixture of bond intensities. On those modes the intensity is at most
one half. This yields a trace of the inverse Laplacian in place of the
largest inverse eigenvalue.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)


structure Estimate (p : Walk Γ) (A : Mode Γ → ℝ) (E : ℝ) : Prop extends Valid A where
  energy : 0 ≤ E
  dual : ∀ h : Mode Γ → ℝ,
    (∑ k, p.rate k * h k * (p.mixture A k - A k))^2 ≤
      E * (∑ k, p.rate k * (h k)^2 * (4*A k+2))

def inverse (μ : ℝ) (k : Mode Γ) := if k = 0 then 0 else (p.rate k + μ)⁻¹
def trace (μ : ℝ) := ∑ k, p.inverse μ k

def clip (A : Mode Γ → ℝ) (μ : ℝ) (k : Mode Γ) :=
  if A k < p.mixture A k then p.inverse μ k else 0

theorem inverse_nonneg (hμ : 0 ≤ μ) (k : Mode Γ) : 0 ≤ p.inverse μ k := by
  rw [inverse]
  split
  · exact le_rfl
  exact inv_nonneg.mpr (add_nonneg (p.rate_nonneg k) hμ)

theorem trace_nonneg (hμ : 0 ≤ μ) : 0 ≤ p.trace μ :=
  sum_nonneg fun k _ => p.inverse_nonneg hμ k

theorem clip_error (ha : Valid A) (hμ : 0 ≤ μ) (hr : ∀ k, k ≠ 0 → 0 < p.rate k+μ)
    (k : Mode Γ) :
    p.excess A k ≤ p.rate k * p.clip A μ k * (p.mixture A k-A k) + μ/2*p.inverse μ k := by
  have hu := p.inverse_nonneg hμ k
  rw [excess,clip]
  split
  · rename_i h
    have hk : k ≠ 0 := by
      rintro rfl
      rw [p.mixture_zero] at h
      exact (ha.nonneg _).not_gt h
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    have he : (p.rate k + μ) * p.inverse μ k = 1 := by
      rw [inverse,ite_eq_right hk,mul_inv_cancel₀ (hr k hk).ne']
    have hh := mul_le_mul_of_nonneg_left (show p.mixture A k - A k ≤ 1/2 from
      (sub_le_self _ (ha.nonneg k)).trans (p.mixture_le ha k)) (mul_nonneg hμ hu)
    linarith only [hh,congrArg (fun x => x*(p.mixture A k-A k)) he]
  rename_i h
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),mul_zero,zero_mul,zero_add]
  positivity

theorem clip_weight (ha : Valid A) (hμ : 0 ≤ μ) (k : Mode Γ) :
    p.rate k * (p.clip A μ k)^2 * (4*A k+2) ≤ 4*p.inverse μ k := by
  have hu := p.inverse_nonneg hμ k
  have ht := p.rate_nonneg k
  have hv : p.rate k * p.inverse μ k ≤ 1 := by
    rw [inverse]
    split
    · simp
    by_cases he : p.rate k+μ = 0
    · simp [he]
    rw [←div_eq_mul_inv,div_le_one (lt_of_le_of_ne (add_nonneg ht hμ) (Ne.symm he))]
    exact le_add_of_nonneg_right hμ
  rw [clip]
  split
  · rename_i h
    have hh : 4*A k+2 ≤ 4 := by linarith only [h,p.mixture_le ha k]
    apply (mul_le_mul_of_nonneg_left hh (mul_nonneg ht (sq_nonneg _))).trans
    linarith only [mul_le_mul_of_nonneg_right hv hu]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
  positivity

theorem clipped (z : p.Estimate A E) (hμ : 0 ≤ μ) (hr : ∀ k, k ≠ 0 → 0 < p.rate k+μ) :
    p.deficit A ≤ 2*Real.sqrt (E*p.trace μ) + μ/2*p.trace μ := by
  have he := sum_le_sum (s:=univ) fun k _ => p.clip_error z.toValid hμ hr k
  rw [sum_add_distrib,←Finset.mul_sum] at he
  refine he.trans (add_le_add ?_ le_rfl)
  have hb := sum_le_sum (s:=univ) fun k _ => p.clip_weight z.toValid hμ k
  rw [←Finset.mul_sum] at hb
  have ht := (z.dual (p.clip A μ)).trans (mul_le_mul_of_nonneg_left hb z.energy)
  have hn := mul_nonneg z.energy (p.trace_nonneg hμ)
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt hn]; unfold trace; linarith only [ht]) (by positivity)


/-- Optimizing over all real multipliers, with no inverse trace. -/
theorem residual (z : p.Estimate A E) :
    ∑ k, p.rate k * (p.mixture A k - A k)^2/(4*A k+2) ≤ E := by
  let h := fun k => (p.mixture A k-A k)/(4*A k+2)
  have he (k : Mode Γ) : p.rate k * h k * (p.mixture A k - A k) =
      p.rate k * (p.mixture A k - A k)^2/(4*A k+2) := by
    unfold h
    ring
  have hf (k : Mode Γ) : p.rate k * (h k)^2 * (4*A k+2) =
      p.rate k * (p.mixture A k - A k)^2/(4*A k+2) := by
    have hk := z.nonneg k
    unfold h
    field_simp
  have hi := z.dual h
  simp only [he,hf] at hi
  rw [sq] at hi
  by_contra! hc
  exact hc.not_ge (le_of_mul_le_mul_right hi (z.energy.trans_lt hc))

end Walk


end Squeezing.GraphEnergy.Clipped
