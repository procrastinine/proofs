module

public import Kpz.Profile.WaveUniformDeleted

/-!
# The largest stretch in every block

The largest singular value of an inverse projection is bounded
by its Frobenius norm. The entries of the inverse Gram diagonal
are inverse squared distances to the remaining columns. A first
moment of the inverse distances, followed by Cauchy–Schwarz over
blocks, controls all the omitted peaks.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n t : ℕ}
  {P : Groups n t} {d f : Ξ × Fin n → ℝ}

lemma count_le (P : Groups n t) : t ≤ n := by
  have hi : Function.Injective P.peak := Function.LeftInverse.injective P.section_eq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective P.peak hi

lemma count_pos (P : Groups n t) (hn : 0 < n) : 0 < t := (P.label ⟨0,hn⟩).pos

def extra (n t : ℕ) (y : ℝ) :=
  √(2*√t)/2 + t/(2*√(2*√t)*n) * √y

private lemma price {n t Y : ℝ} (hn : 0 < n) (ht : 0 < t) (hy : 0 ≤ Y) :
    √t * √Y ≤ n*(√(2*√t)/2) + t/(2*√(2*√t)*n)*Y := by
  let A := √(2*√t)
  have ha : 0 < A := by unfold A; positivity
  have hh : (√t * √Y)^2 = t*Y := by rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hy]
  change _ ≤ n*(A/2)+t/(2*A*n)*Y
  field_simp
  nlinarith only [sq_nonneg (n*A-√t*√Y),hh]

omit [MeasurableSpace Ξ] in
lemma with_peaks (hn : 0 < n) (P : Groups n t) (f d : Ξ × Fin n → ℝ) (ξ : Ξ)
    (hf : ∀ i : Fin n, 0 ≤ f (ξ,i))
    (hd : ∀ b, f (ξ,P.peak b)^2 ≤ ∑ i ∈ P.block b, d (ξ,i))
    (hd₀ : ∀ i : Fin n, 0 ≤ d (ξ,i)) :
    ∑ i : Fin n, √(f (ξ,i)) ≤
      ∑ i : Fin n, (√(P.rest f (ξ,i)) + extra n t (d (ξ,i))) := by
  have h₀ (b : Fin t) : f (ξ,P.peak b) ≤ ∑ i ∈ P.block b, √(d (ξ,i)) := by
    have he := Real.sqrt_le_sqrt (hd b)
    rw [Real.sqrt_sq (hf _)] at he
    refine he.trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _),?_⟩
    have hs := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := P.block b) (f := fun i => √(d (ξ,i))) (fun i _ => Real.sqrt_nonneg _)
    simpa only [Real.sq_sqrt (hd₀ _)] using hs
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin t => (1:ℝ))
    (fun b => √(f (ξ,P.peak b)))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (hf _)] at h₁
  have h₂ : ∑ b, f (ξ,P.peak b) ≤ ∑ i, √(d (ξ,i)) :=
    (Finset.sum_le_sum fun b _ => h₀ b).trans_eq (P.blocks_sum _)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _))
  have h₄ := h₃.trans (price (by exact_mod_cast hn : 0 < (n:ℝ))
    (by exact_mod_cast P.count_pos hn) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun b _ => P.rest_sum f ξ b Real.sqrt Real.sqrt_zero)
  rw [Finset.sum_add_distrib,P.blocks_sum,P.blocks_sum] at he
  rw [Finset.sum_add_distrib,← he]
  refine add_le_add le_rfl (h₄.trans_eq ?_)
  simp only [extra,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.mul_sum]

variable [IsProbabilityMeasure ν]

lemma distance_tail (hn : 0 < n) (hm : Measurable d)
    (hd : ∀ i : Fin n, ∀ u : ℝ, 1 ≤ u → ν {ξ | u < d (ξ,i)} ≤ ENNReal.ofReal (n/u))
    {u : ℝ} (hu : 1 ≤ u) :
    Factor.draw ν n {p | u < d p} ≤ ENNReal.ofReal (n/u) := by
  let _ := Factor.draw_probability ν hn
  rw [← ofReal_measureReal (μ := Factor.draw ν n) (s := {p | u < d p}),draw_hit hn hm]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  have hi (i : Fin n) : Measurable (fun ξ => d (ξ,i)) :=
    hm.comp (show Measurable fun ξ : Ξ => (ξ,i) from measurable_id.prodMk measurable_const)
  have he (i : Fin n) : (∫ ξ, hit u (d (ξ,i)) ∂ν) ≤ (n:ℝ)/u := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd i u hu)
    rw [ENNReal.toReal_ofReal (by have := zero_lt_one.trans_le hu; positivity),
      ← measureReal_def,← integral_indicator_one (measurableSet_lt measurable_const (hi i))] at hh
    simpa only [Set.indicator,mem_ofPred_eq,Pi.one_apply,hit] using hh
  rw [integral_finsetSum _ (f := fun i ξ => hit u (d (ξ,i))) (fun i _ => hit_integrable (hi i) _)]
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => he i)).trans_eq
    (by rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

private lemma extra_bound {n t : ℝ} (ht : 0 < t) (hn : t ≤ n) :
    √(2*√t)/2 + t/(2*√(2*√t)*n) * (2*√n) ≤ √(2*√t) := by
  have hp := ht.trans_le hn
  have he : t*√n ≤ √t*n := by
    have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
      (mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg n))
    rw [show t*√n = √t*√n*√t by rw [mul_right_comm,Real.mul_self_sqrt ht.le],
      show √t*n = √t*√n*√n by rw [mul_assoc,Real.mul_self_sqrt hp.le]]
    exact hu
  have hh : 0 < √(2*√t) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*√t)]
  linarith only [he]

lemma extra_mean (hn : 0 < n) (ht : 0 < t) (htn : t ≤ n) (hm : Measurable d)
    (hd : ∀ i : Fin n, ∀ u : ℝ, 1 ≤ u → ν {ξ | u < d (ξ,i)} ≤ ENNReal.ofReal (n/u)) :
    Integrable (fun p => extra n t (d p)) (Factor.draw ν n) ∧
      (∫ p, extra n t (d p) ∂Factor.draw ν n) ≤ √(2*√t) := by
  let _ := Factor.draw_probability ν hn
  obtain ⟨hi,he⟩ := sqrt_tail (ν := Factor.draw ν n) hm (K := n)
    (by exact_mod_cast hn) (fun _ hu => distance_tail hn hm hd hu)
  unfold extra
  refine ⟨(integrable_const _).add (hi.const_mul _),?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans
    (extra_bound (by exact_mod_cast ht) (by exact_mod_cast htn))

end Kpz.Profile.UniformColour.Certificate.Angular.Groups
