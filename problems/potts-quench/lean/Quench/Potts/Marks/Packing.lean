module

public import Quench.Potts.Marks.Moment

/-!
# Uniform limits on moving finite sets

A spectral window can be empty or change in dimension along a
sequence of finite systems. Pulling back the filter to pairs of an
index and a point in its window lets us use ordinary limit theorems
without choosing a representative.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Filter Topology

variable {ι : Type*} {X : ι → Type*} {l : Filter ι}
  {s : ∀ i, Finset (X i)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Fibres (s : ∀ i, Finset (X i)) := Σ i, {x // x ∈ s i}

def fibres (l : Filter ι) (s : ∀ i, Finset (X i)) : Filter (Fibres s) :=
  comap Sigma.fst l

theorem fibres_fst (l : Filter ι) (s : ∀ i, Finset (X i)) :
    Tendsto Sigma.fst (fibres l s) l := tendsto_comap

theorem fibres_eventually {P : ∀ i, X i → Prop}
    (h : ∀ᶠ a in fibres l s, P a.1 a.2.val) :
    ∀ᶠ i in l, ∀ x ∈ s i, P i x := by
  filter_upwards [eventually_comap.mp h] with i hi
  exact fun x hx => hi ⟨i,x,hx⟩ rfl

theorem fibres_limit (w : ∀ i, X i → ℝ) (f : ∀ i, X i → E) {A : ℝ} {b : E}
    (hw : ∀ᶠ i in l, ∀ x ∈ s i, 0 ≤ w i x)
    (hA : Tendsto (fun i => ∑ x ∈ s i, w i x) l (𝓝 A))
    (hb : Tendsto (fun a : Fibres s => f a.1 a.2.val) (fibres l s) (𝓝 b)) :
    Tendsto (fun i => ∑ x ∈ s i, w i x • f i x) l (𝓝 (A • b)) := by
  suffices hz : Tendsto (fun i => ∑ x ∈ s i, w i x • (f i x - b)) l (𝓝 0) by
    simpa only [smul_sub,sum_sub_distrib,← Finset.sum_smul,sub_add_cancel,zero_add]
      using hz.add (hA.smul (tendsto_const_nhds (x := b)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < |A|+1 := by positivity
  have h₁ := fibres_eventually (P := fun i x => dist (f i x) b < ε / (|A|+1))
    (Metric.tendsto_nhds.mp hb _ (div_pos hε hp))
  have h₂ := hA.eventually (gt_mem_nhds
    (show A < |A|+1 by linarith [le_abs_self A]))
  filter_upwards [h₁,h₂,hw] with i hi hi' h
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_)
    (show (∑ x ∈ s i, w i x) * (ε / (|A|+1)) < ε from ?_)
  · rw [Finset.sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h x hx),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hi x hx).le (h x hx)
  rw [← mul_div_assoc,div_lt_iff₀ hp,mul_comm]
  exact mul_lt_mul_of_pos_left hi' hε

end Quench.Potts
