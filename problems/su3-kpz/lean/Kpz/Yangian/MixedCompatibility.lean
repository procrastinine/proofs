import Kpz.Yangian.MixedRTT
import Kpz.Yangian.MixedSeparation

/-!
# Compatibility of the two variations

In a product of two rows at increasing separation, the physical
interchange tends to the identity. Taking the limit of the exact
variation of the exchange relation leaves a commutator identity for
every pair of matrix entries.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Filter Topology
open scoped Matrix.Norms.Operator

lemma entry_compatibility (X Y D E : PairM α γ)
    (h : emb12 D * emb13 Y + emb12 X * emb13 E =
      emb13 E * emb12 X + emb13 Y * emb12 D) (i j k l : γ) :
    adM (entry i j D) (entry k l Y) = adM (entry k l E) (entry i j X) := by
  have he := congrArg (entry (i,k) (j,l)) h
  rw [map_add,map_add,entry_1213,entry_1213,entry_1312,entry_1312] at he
  rw [ad_apply,ad_apply]
  linear_combination (norm := abel) he

lemma tendsto_12 {X : ℕ → PairM α γ} {A : PairM α γ} (h : Tendsto X atTop (𝓝 A)) :
    Tendsto (fun n => emb12 (κ':=γ) (X n)) atTop (𝓝 (emb12 A)) :=
  ((emb12Hom α γ γ).toLinearMap.continuous_of_finiteDimensional.tendsto A).comp h

lemma tendsto_13 {X : ℕ → PairM α γ} {A : PairM α γ} (h : Tendsto X atTop (𝓝 A)) :
    Tendsto (fun n => emb13 (κ:=γ) (X n)) atTop (𝓝 (emb13 A)) :=
  ((emb13Hom α γ γ).toLinearMap.continuous_of_finiteDimensional.tendsto A).comp h

lemma tendsto_23 {R : ℕ → PairM γ γ} (h : Tendsto R atTop (𝓝 1)) :
    Tendsto (fun n => emb23 (ι:=α) (R n)) atTop (𝓝 1) := by
  have he : Tendsto (fun n => emb23 (ι:=α) (R n)) atTop (𝓝 (emb23 1)) :=
    ((emb23Hom α γ γ).toLinearMap.continuous_of_finiteDimensional.tendsto 1).comp h
  rwa [emb23_one] at he

theorem RTT.limit {X Y X' Y' D E : ℕ → PairM α γ} {R : ℕ → PairM γ γ}
    {A B C F : PairM α γ} (M : ℕ → Mat α)
    (hx : ∀ n, RTT (X n) (Y n) (R n)) (hy : ∀ n, RTT (X' n) (Y' n) (R n))
    (hd : ∀ n, D n = auxHom α γ (M n) * X n - X' n * auxHom α γ (M n))
    (he : ∀ n, E n = auxHom α γ (M n) * Y n - Y' n * auxHom α γ (M n))
    (ha : Tendsto X atTop (𝓝 A)) (hb : Tendsto Y atTop (𝓝 B))
    (ha' : Tendsto X' atTop (𝓝 A)) (hb' : Tendsto Y' atTop (𝓝 B))
    (hc : Tendsto D atTop (𝓝 C)) (hf : Tendsto E atTop (𝓝 F))
    (hr : Tendsto R atTop (𝓝 1)) (i j k l : γ) :
    adM (entry i j C) (entry k l B) = adM (entry k l F) (entry i j A) := by
  have hr' := tendsto_23 (α:=α) hr
  have lhs := (((tendsto_12 hc).mul (tendsto_13 hb)).add
    ((tendsto_12 ha').mul (tendsto_13 hf))).mul hr'
  have rhs := hr'.mul (((tendsto_13 hf).mul (tendsto_12 ha)).add
    ((tendsto_13 hb').mul (tendsto_12 hc)))
  have heq := tendsto_nhds_unique (lhs.congr' (.of_forall fun n =>
    (hx n).variation (hy n) (M n) (hd n) (he n))) rhs
  rw [mul_one,one_mul] at heq
  exact entry_compatibility A B C F heq i j k l

end Kpz.Yangian.Mixed
