import Kpz.ThermalCorrected.ListWeight

/-!
# Resolvent of a signed renewal law

The transfer through one connected component may have either sign.
Grouping by the number of components gives the geometric resolvent,
and summing absolute values controls its first moment. No analytic
continuation in the wave number is needed in this argument.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

variable {f : I → ℂ} {z : ℂ} {l : I → ℕ}

lemma norm_weight (f : I → ℂ) (w : List I) :
    ‖weight f w‖ = weight (fun i => ‖f i‖) w := by
  induction w with
  | nil => simp [weight]
  | cons i w ih => simp only [weight,List.map_cons,List.prod_cons,norm_mul] at *;rw [ih]

lemma fixed_sum (hf : HasSum f z) (n : ℕ) :
    HasSum (fun u : Fin n → I => weight f (List.ofFn u)) (z^n) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (n+1) => I)).hasSum_iff.mp
    refine (hf.mul ih (hf.summable.norm.mul_norm ih.summable.norm).of_norm).congr_fun ?_
    intro v
    simp [Function.comp_def,Fin.consEquiv_apply,weight]

lemma absolute_series (hs : HasSum (fun i => ‖f i‖) ρ) (hρ : ρ < 1) :
    HasSum (fun w => ‖weight f w‖) (1-ρ)⁻¹ :=
  (list_mass (fun i => norm_nonneg (f i)) hs hρ).congr_fun (norm_weight f)

lemma first_moment (hs : HasSum (fun i => ‖f i‖) ρ) (hρ : ρ < 1)
    (hl : HasSum (fun i => ‖f i‖ * (l i:ℝ)) σ) :
    HasSum (fun w => ‖weight f w‖ * (duration l w:ℝ)) (σ/(1-ρ)^2) :=
  (list_moment (fun i => norm_nonneg (f i)) hs hl hρ).congr_fun
    (fun w => by rw [norm_weight])

theorem resolvent (hf : HasSum f z) (hs : HasSum (fun i => ‖f i‖) ρ) (hρ : ρ < 1) :
    HasSum (weight f) (1-z)⁻¹ := by
  have hz : ‖z‖ < 1 := by
    rw [← hf.tsum_eq]
    exact (norm_tsum_le_tsum_norm hs.summable).trans_lt (hs.tsum_eq.trans_lt hρ)
  let e := (List.equivSigmaTuple (α:=I)).symm
  have ha : Summable (weight f ∘ e) :=
    e.summable_iff.mpr (absolute_series hs hρ).summable.of_norm
  have he : HasSum (fun n => z^n) (∑' i, (weight f ∘ e) i) := ha.hasSum.sigma (fixed_sum hf)
  exact e.hasSum_iff.mp (ha.hasSum_iff.mpr (he.unique (hasSum_geometric_of_norm_lt_one hz)))

end Kpz.ThermalTransport.FiniteRow.Renewal

