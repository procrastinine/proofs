import Kpz.ThermalRegister.CutSeparated
import Kpz.ThermalRegister.CutVariation

/-!
# Clustering after tracing out both registers

Cutting off each relative exponential at its own boundary produces
two patches. They act on different registers, so one can trace out
each register before applying the ordinary physical clustering bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

lemma norm_eB2_eq (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (Y : Joint γ d n) : ‖eB2 α Y‖ = ‖Y‖ := by
  let f : Joint γ d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
    { eB2 α with map_star' := fun M => eB2_conjTranspose M }
  refine NonUnitalStarAlgHom.norm_map f ?_ Y
  obtain ⟨a⟩ := ‹Nonempty α›
  intro M N h
  ext ⟨u,i⟩ ⟨v,j⟩
  change eB2 α M = eB2 α N at h
  simpa only [eB2_apply,ite_true,mul_one] using
    congrFun (congrFun h ((a,u),i)) ((a,v),j)

lemma norm_eA2_eq (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (X : Joint α d n) : ‖eA2 γ X‖ = ‖X‖ := by
  let f : Joint α d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
    { eA2 γ with map_star' := fun M => eA2_conjTranspose M }
  refine NonUnitalStarAlgHom.norm_map f ?_ X
  obtain ⟨a⟩ := ‹Nonempty γ›
  intro M N h
  ext ⟨u,i⟩ ⟨v,j⟩
  change eA2 γ M = eA2 γ N at h
  simpa only [eA2_apply,ite_true,mul_one] using
    congrFun (congrFun h ((u,a),i)) ((v,a),j)

variable [NeZero d] [Nonempty α] [Nonempty γ]
    {r t : ℕ} {b : Bool} {η : Bond d} {β B D : ℝ}
    {X : Joint α d (edges n+1)} {Y A : Joint γ d (edges n+1)}

lemma Perturbation.short {i : Fin (n+1)} {Z : Joint α d (n+1)}
    (hz : Perturbation i Z B) (η : Bond d) (β : ℝ) (t : ℕ) :
    ‖ratio η i 0 Z (-β) t‖ ≤ 2 * price η (-β) B :=
  ratio_norm η i 0 Z (-β) (zero_onSite _) hz.site hz.nonneg
    (norm_zero.trans_le hz.nonneg) hz.bound t

theorem cross_decay (L : Buffer (correctionBound η (β/2)))
    (hx : Perturbation (endSite b (edges n)) X B)
    (hy : Perturbation (endSite (!b) (edges n)) Y D)
    (ha : Separated b n r A) (ht : 3*t + r + 1 ≤ n) :
    let F := free η (α × γ) (edges n)
    let C := ratio η (endSite b (edges n)) 0 (eA2 γ X) (-β) t
    let E := ratio η (endSite (!b) (edges n)) 0 (eB2 α Y) (-β) t
    ‖connected F β C (eB2 α A * Eᴴ)‖ ≤
      (L.coeff * (2*price η (-β) B) * (2*price η (-β) D) * L.q⁻¹^t) * ‖eB2 α A‖ := by
  dsimp only
  rw [ratio_first,ratio_second,← eB2_conjTranspose,← map_mul,free_cross,norm_eB2_eq]
  let W := ratio η (endSite b (edges n)) 0 X (-β) t
  let U := ratio η (endSite (!b) (edges n)) 0 Y (-β) t
  have he : ‖ptrA W‖ ≤ 2*price η (-β) B := (norm_ptrA _).trans (hx.short η β t)
  have hf : ‖ptrA (A * Uᴴ)‖ ≤ ‖A‖ * (2*price η (-β) D) := by
    refine (norm_ptrA _).trans ((norm_mul_le _ _).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_left (hy.short η β t) (norm_nonneg _)
  have hh := (ha.patch (η := η) (β := -β) hy.site ht).distant L
    (W := ptrA W) (fun _ hj => ratio_away η _ (zero_onSite _) hx.site hj) ht
  have hq := L.qpos
  have hl := L.coeff_pos
  have hp := price_pos η (-β) B
  have hu := price_pos η (-β) D
  refine hh.trans ?_
  calc
    _ ≤ L.coeff * (2 * price η (-β) B) * (‖A‖ * (2 * price η (-β) D)) * L.q⁻¹ ^ t := by
      gcongr
    _ = _ := by ring

end Auxiliary
end Kpz.ThermalTransport
