import Kpz.ThermalCurrent.VertexQuadraticRatio

/-!
# A matrix certificate for log concavity of dimensions
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped MatrixOrder ComplexOrder

namespace Kpz.ThermalCurrent.ShortRoot

variable {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    {A : Rep G α} {B : Rep G β} {C : Rep G γ}


namespace Transition

variable {ι : Type} [Fintype ι]
    (E : ι → Matrix β α ℂ) (F : ι → Matrix γ β ℂ)
    {q q' : ℝ}

omit [DecidableEq β] in
lemma gram_next (hf : ∑ a, F a * (F a)ᴴ = 1) :
    ∑ a, ∑ b, ((F a)ᴴ * F b)ᴴ * ((F a)ᴴ * F b) = ∑ b, (F b)ᴴ * F b := by
  simp only [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [Matrix.mul_assoc,← Matrix.mul_assoc (F _) (F _)ᴴ (F b)]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,hf,Matrix.one_mul]

lemma gram_prev (he : ∑ a, E a * (E a)ᴴ = 1)
    (he' : ∑ a, (E a)ᴴ * E a = (q:ℂ) • 1) :
    ∑ a, ∑ b, (E b * (E a)ᴴ)ᴴ * (E b * (E a)ᴴ) = (q:ℂ) • 1 := by
  simp only [conjTranspose_mul,conjTranspose_conjTranspose]
  have ht (a : ι) : ∑ b, E a * (E b)ᴴ * (E b * (E a)ᴴ) =
      (q:ℂ) • (E a * (E a)ᴴ) := by
    simp_rw [Matrix.mul_assoc,← Matrix.mul_assoc (E _)ᴴ (E _) (E a)ᴴ]
    rw [← Matrix.mul_sum,← Matrix.sum_mul,he',Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  simp_rw [ht]
  rw [← Finset.smul_sum,he]

omit [DecidableEq α] [DecidableEq γ] in
lemma gram_cross (he : ∑ a, E a * (E a)ᴴ = 1)
    (hc : ∀ a b, F a * E b = F b * E a) :
    ∑ a, ∑ b, ((F a)ᴴ * F b)ᴴ * (E b * (E a)ᴴ) = ∑ b, (F b)ᴴ * F b := by
  simp only [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have ht (a : ι) : (F b)ᴴ * F a * (E b * (E a)ᴴ) =
      ((F b)ᴴ * F b) * (E a * (E a)ᴴ) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (F a),hc]
    simp only [Matrix.mul_assoc]
  simp_rw [ht]
  rw [←Matrix.mul_sum,he,Matrix.mul_one]

/-- The ratio difference is a sum of squares of mixed commutators.
Only normalization and commutation of adjacent creation maps are used. -/
theorem gram_difference (he : ∑ a, E a * (E a)ᴴ = 1)
    (hf : ∑ a, F a * (F a)ᴴ = 1)
    (he' : ∑ a, (E a)ᴴ * E a = (q:ℂ) • 1)
    (hf' : ∑ a, (F a)ᴴ * F a = (q':ℂ) • 1)
    (hc : ∀ a b, F a * E b = F b * E a) :
    ∑ a, ∑ b, ((F a)ᴴ * F b - E b * (E a)ᴴ)ᴴ * ((F a)ᴴ * F b - E b * (E a)ᴴ) =
      ((q-q':ℝ):ℂ) • (1 : Matrix β β ℂ) := by
  have hx := gram_cross E F he hc
  have hh := congrArg Matrix.conjTranspose hx
  simp only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose] at hh
  have hh' : ∑ a, ∑ b, (E b * (E a)ᴴ)ᴴ * ((F a)ᴴ * F b) = ∑ b, (F b)ᴴ * F b := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using hh
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Finset.sum_sub_distrib]
  rw [gram_next F hf,hx,hh',gram_prev E he he',hf',Complex.ofReal_sub,sub_smul]
  abel

end Transition

end Kpz.ThermalCurrent.ShortRoot
