import Kpz.Fluctuation.BlockGain

/-!
# Transporting a prediction to a larger register

A trace-preserving inclusion of matrix algebras leaves the prediction
unchanged. In particular a prediction based on physical sites alone
can be evaluated without the auxiliary spin.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

variable {β : Type} [Fintype β] [DecidableEq β] {ε : ℝ}
  (f : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ)

include hf in
omit [Nonempty α] [NeZero d] in
lemma predict_placed (F : Colours α d) (he : 0 < ε) (t : ℝ) (i j : Fin d) :
    predict (placed f F) ε t i j = Cut.extend (Fin d) f (predict F ε t i j) := by
  have h (a : Fin d × Fin d) : observed (placed f F) a = f (observed F a) := rfl
  have hw : Estimate.weight (Estimate.pair (observed (placed f F)) (observed (placed f F))) ε =
      f (Estimate.weight (Estimate.pair (observed F) (observed F)) ε) := by
    apply Matrix.inv_eq_left_inv
    have hr := congrArg f (Estimate.left (Estimate.pair_pos (observed F)) he)
    rw [map_mul,map_one] at hr
    simpa only [Estimate.regular,map_add,map_smul,map_one,Estimate.pair,map_sum,map_mul,h,hf]
      using hr
  apply ext_ent
  intro k l
  change ent _ k l = f (ent (predict F ε t i j) k l)
  rw [predict_entry,predict_entry,Estimate.model,hw,h,h,hf,Estimate.model,
    map_smul,map_mul,map_mul]

omit [Nonempty α] [NeZero d] in
lemma residual_extend (Y : Pair α d) :
    residual (Cut.extend (Fin d) f Y) = Cut.extend (Fin d) f (residual Y) := by
  rw [residual,residual,trace_extend,map_sub,Cut.extend_auxHom]

include hf in
omit [Nonempty α] [NeZero d] in
lemma increment_placed (F : Colours α d) (he : 0 < ε) (t : ℝ) (i j : Fin d) :
    increment (predict (placed f F) ε t) i j =
      Cut.extend (Fin d) f (increment (predict F ε t) i j) := by
  rw [increment,increment,predict_placed f hf _ he,← residual_extend,map_sub,
    Cut.extend_siteHom]

lemma means_past (G : Gate α d) (k : ℕ) :
    means (past G k) = means G := by
  funext i j
  exact ntr_embedding (sweepHom G k).toLinearMap (map_one (sweepHom G k)) (map_mul (sweepHom G k)) (entries G i j)

end Kpz.Fluctuation
