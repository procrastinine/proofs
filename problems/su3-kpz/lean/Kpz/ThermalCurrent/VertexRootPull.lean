import Kpz.ThermalCurrent.VertexRootDual
import Kpz.ThermalCurrent.VertexRootIntertwiner

/-!
# Pulling invariant subspaces back to register matrices

Vectorization realizes conjugation as the joint action on a
representation and its dual. Invariant subspaces of the matrix
algebra are therefore the column spaces of invariant right ideals
on the pair, preserving irreducibility.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

open Kpz.ThermalRegister

variable {Q M : PairM α α} {φ : Module.End ℂ (Mat α)}

lemma pull_eq (φ : Module.End ℂ (Mat α)) : pull (asPair φ) = φ := by
  refine LinearMap.ext fun X => flatten_injective ?_
  rw [flatten_pull,asPair_apply]

lemma asPair_pull (Q : PairM α α) : asPair (pull Q) = Q := by
  exact flatten_ext fun X => by rw [asPair_apply,flatten_pull]

lemma pull_zero : pull (0 : PairM α α) = 0 := by
  refine LinearMap.ext fun X => flatten_injective ?_
  rw [flatten_pull,zero_mulVec,LinearMap.zero_apply,map_zero]

lemma pull_mul (Q M : PairM α α) : pull (Q*M) = pull Q ∘ₗ pull M := by
  refine LinearMap.ext fun X => flatten_injective ?_
  rw [LinearMap.comp_apply,flatten_pull,flatten_pull,flatten_pull,mulVec_mulVec]

lemma pull_self (hh : Qᴴ = Q) (X Y : Mat α) :
    trace ((pull Q X)ᴴ * Y) = trace (Xᴴ * pull Q Y) := by
  change pairing (pull Q X) Y = pairing X (pull Q Y)
  rw [← flatten_pairing,← flatten_pairing,flatten_pull,flatten_pull,star_mulVec,hh,
    dotProduct_mulVec]

lemma pull_comm (b : Fin N) (hc : Commute Q (siteL B b + siteR (contra B) b)) :
    pull Q ∘ₗ adM (B.T b) = adM (B.T b) ∘ₗ pull Q := by
  refine LinearMap.ext fun X => flatten_injective ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,flatten_pull,← flatten_spin,← flatten_spin,
    flatten_pull,mulVec_mulVec,hc.eq,mulVec_mulVec]

lemma push_comm (b : Fin N) (hc : φ ∘ₗ adM (B.T b) = adM (B.T b) ∘ₗ φ) :
    Commute (asPair φ) (siteL B b + siteR (contra B) b) := by
  show _ * _ = _ * _
  apply flatten_ext
  intro X
  rw [← mulVec_mulVec,← mulVec_mulVec,flatten_spin,asPair_apply,asPair_apply,flatten_spin,
    ← LinearMap.comp_apply φ,hc,LinearMap.comp_apply]

lemma pull_ad (B : Rep G α) (b : Fin N) :
    pull (siteL B b + siteR (contra B) b) = adM (B.T b) := by
  refine LinearMap.ext fun X => flatten_injective ?_
  rw [flatten_pull,flatten_spin]

omit [DecidableEq α] in
private def columns (S : Submodule ℂ (Mat α)) : Submodule ℂ (PairM α α) where
  carrier := {Y | ∀ X, pull Y X ∈ S}
  zero_mem' := fun X => by rw [pull_zero,LinearMap.zero_apply]; exact S.zero_mem
  add_mem' := by
    intro Y Z hy hz X
    have he : pull (Y+Z) X = pull Y X + pull Z X := by
      apply flatten_injective
      rw [flatten_pull,add_mulVec,map_add,flatten_pull,flatten_pull]
    rw [he]
    exact S.add_mem (hy X) (hz X)
  smul_mem' := by
    intro z Y hy X
    have he : pull (z • Y) X = z • pull Y X := by
      apply flatten_injective
      rw [flatten_pull,smul_mulVec,map_smul,flatten_pull]
    rw [he]
    exact S.smul_mem z (hy X)

private lemma columns_stable {S : Submodule ℂ (Mat α)}
    (h : ∀ b, ∀ X ∈ S, adM (B.T b) X ∈ S) :
    Stable (fun b => siteL B b + siteR (contra B) b) (columns S) := by
  constructor
  · intro b Y hy X
    rw [pull_mul,pull_ad,LinearMap.comp_apply]
    exact h b _ (hy X)
  intro Z Y hy X
  rw [pull_mul,LinearMap.comp_apply]
  exact hy _

private lemma columns_nonzero [Nonempty α] {S : Submodule ℂ (Mat α)} (hn : S ≠ ⊥) :
    ∃ X ∈ columns S, X ≠ 0 := by
  obtain ⟨X,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨a⟩ := ‹Nonempty α›
  let Y : Module.End ℂ (Mat α) :=
    { toFun Z := Z a a • X
      map_add' := fun U W => by rw [Matrix.add_apply,add_smul]
      map_smul' := fun c U => by rw [Matrix.smul_apply,smul_eq_mul,smul_smul,RingHom.id_apply] }
  refine ⟨asPair Y,fun Z => ?_,?_⟩
  · rw [pull_eq]
    exact S.smul_mem (Z a a) hx
  intro h
  have he := congrArg pull h
  rw [pull_eq,pull_zero] at he
  have hv := LinearMap.congr_fun he (Matrix.of fun _ _ => 1)
  change (1:ℂ) • X = 0 at hv
  rw [one_smul] at hv
  exact hx' hv

theorem pull_irred [Nonempty α]
    (b : Block (fun i => siteL B i + siteR (contra B) i) Q)
    (S : Submodule ℂ (Mat α)) (hs : S ≤ LinearMap.range (pull Q))
    (hi : ∀ i, ∀ X ∈ S, adM (B.T i) X ∈ S) :
    S = ⊥ ∨ S = LinearMap.range (pull Q) := by
  by_cases hn : S = ⊥
  · exact Or.inl hn
  right
  have ht (i : Fin N) : (siteL B i + siteR (contra B) i)ᴴ =
      siteL B i + siteR (contra B) i := by
    simp only [siteL,siteR,conjTranspose_add,conjTranspose_kronecker,conjTranspose_one,Rep.herm]
  have hm (Y : PairM α α) (hy : Y ∈ columns S) : Q * Y = Y := by
    apply flatten_ext
    intro X
    obtain ⟨Z,hz⟩ := hs (hy X)
    rw [← mulVec_mulVec,← flatten_pull,← hz,flatten_pull,mulVec_mulVec,b.idem]
  obtain ⟨Y,hy,hy'⟩ := columns_nonzero hn
  have hq := b.range (columns_stable hi) ht hm hy hy'
  refine le_antisymm hs ?_
  rintro _ ⟨X,rfl⟩
  exact hq X

end Reduction
end Kpz.ThermalCurrent
