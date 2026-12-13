import Kpz.Profile.ScatterGaugeCovariant

/-!
# Differentiating a whole observation slice

Subtracting the average suffix makes the coefficient of each spin
in a commutator bounded by one. A derivative of the spin length
produces another word of the same degree. We estimate that term as
a remainder and keep only the insertion at the next step.
-/

noncomputable section
open Finset Function

namespace Kpz.Profile.Gauge

variable {α ι E : Type} [NormedRing E] [NormedAlgebra ℝ E]
  [DecidableEq α] [Fintype α]

def drift (W : Words α ι E E) (b : ι → ℝ) : Words α ι E E :=
  fun f => (∑ i, b (f i)) • W f

omit [DecidableEq α] in
lemma drift_bound {W : Words α ι E E} {b : ι → ℝ} {A B : ℝ}
    (ha : ∀ i, |b i| ≤ A) (_hB : 0 ≤ B) (hW : ∀ f, ‖W f‖ ≤ B)
    (f : α → ι) : ‖drift W b f‖ ≤ (Fintype.card α*A)*B := by
  rw [drift,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul ?_ (hW _) (norm_nonneg _) ?_
  · apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_card_nsmul univ (fun i => |b (f i)|) A (fun i _ => ha _)
  · exact le_trans (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
      (by simpa using sum_le_card_nsmul univ (fun i => |b (f i)|) A (fun i _ => ha _)))

variable [Fintype ι]

def interaction (c : ι → ι → ℝ) (x : ι → E) (i : ι) :=
  ∑ j, c i j • turn (x i) (x j)

lemma interaction_deriv (W : Words α ι E E) (c : ι → ι → ℝ) (x : ι → E) :
    ∑ f, (W f).linearDeriv (x ∘ f) (interaction c x ∘ f) =
      expansion (raised W c) x := by
  let T (p : ι × (α → ι)) := ∑ i,
    c (p.2 i) p.1 • W p.2 (update (x ∘ p.2) i (turn (x (p.2 i)) (x p.1)))
  have he : expansion (raised W c) x = ∑ p, T p := by
    unfold expansion
    rw [←(Equiv.piOptionEquivProd (β := fun _ : Option α => ι)).sum_comp T]
    apply sum_congr rfl
    intro f _
    rw [raised,sum_apply]
    rfl
  rw [he,Fintype.sum_prod_type_right]
  refine sum_congr rfl (fun f _ => ?_)
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  simp only [comp_apply,interaction]
  simp only [T]
  rw [sum_comm (f := fun j i => c (f i) j • W f
    (update (x ∘ f) i (turn (x (f i)) (x j))))]
  refine sum_congr rfl (fun i _ => ?_)
  let L := (W f).toContinuousLinearMap (x ∘ f) i
  change L (∑ j, c (f i) j • turn (x (f i)) (x j)) = ∑ j, c (f i) j • L (turn (x (f i)) (x j))
  simp only [map_sum,map_smul]

def velocity (R : ℝ) (c : ι → ι → ℝ) (b : ι → ℝ) (M : E) (x : ι → E) (i : ι) :=
  turn (x i) M + b i • x i + R • interaction c x i

theorem expansion_deriv {W : Words α ι E E} (h : ∀ f, Covariant (W f))
    {R s : ℝ} {c : ι → ι → ℝ} {b : ι → ℝ} {M : E} {X : ℝ → ι → E}
    (hd : ∀ i, HasDerivAt (fun t => X t i) (velocity R c b M (X s) i) s) :
    HasDerivAt (fun t => expansion W (X t))
      (turn (expansion W (X s)) M + expansion (drift W b) (X s) +
        R • expansion (raised W c) (X s)) s := by
  have he (f : α → ι) :
      (W f).linearDeriv (X s ∘ f) (velocity R c b M (X s) ∘ f) =
        turn (W f (X s ∘ f)) M + (drift W b f) (X s ∘ f) +
          R • (W f).linearDeriv (X s ∘ f) (interaction c (X s) ∘ f) := by
    rw [show velocity R c b M (X s) ∘ f =
      (fun i => turn ((X s ∘ f) i) M) + (fun i => b (f i) • (X s ∘ f) i) +
        R • (interaction c (X s) ∘ f) by rfl,map_add,map_add,map_smul,h f]
    congr 2
    simp only [ContinuousMultilinearMap.linearDeriv_apply,drift,sum_apply,smul_apply,
      ContinuousMultilinearMap.map_update_smul,update_eq_self,Finset.sum_smul]
  have hv (f : α → ι) (_ : f ∈ univ) := ((W f).hasFDerivAt (X s ∘ f)).comp_hasDerivAt s
    (show HasDerivAt (fun t => X t ∘ f) (velocity R c b M (X s) ∘ f) s from
      hasDerivAt_pi.mpr fun i => hd (f i))
  have hh := HasDerivAt.fun_sum hv
  simp_rw [he,sum_add_distrib,← Finset.smul_sum,interaction_deriv] at hh
  have ht : turn (expansion W (X s)) M = ∑ f, turn (W f (X s ∘ f)) M := by
    simp only [turn,expansion,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    rfl
  rw [ht]
  exact hh

end Kpz.Profile.Gauge
