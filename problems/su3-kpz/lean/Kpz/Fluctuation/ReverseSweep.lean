import Kpz.Fluctuation.BoxAction
import Kpz.Profile.WaveRapidity

/-!
# Reversing a row sweep

Reflection reverses the order of the sites. When the new gate is
minus the adjoint of the original gate, the two minus signs at each
site cancel in the conjugation of an observable.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

def reverseRegister (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) :
    Mat (α × Cfg d n) ≃ₐ[ℂ] Mat (α × Cfg d n) :=
  Matrix.reindexAlgEquiv ℂ ℂ ((Equiv.refl α).prodCongr (revC n)).symm

omit [Nonempty α] [NeZero d] in
lemma reverse_site (X : ChainOp d n) :
    reverseRegister α d n (siteHom α _ X) = siteHom α _ (rv X) := rfl

omit [Nonempty α] [NeZero d] in
lemma reverse_aux (X : Mat α) :
    reverseRegister α d n (auxHom α _ X) = auxHom α _ X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  change auxHom α _ X (i,revC n x) (j,revC n y) = _
  simp only [auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

omit [Nonempty α] [NeZero d] in
lemma reverse_partial (X : Mat (α × Cfg d n)) :
    rv (ptrA X) = ptrA (reverseRegister α d n X) := rfl

omit [Nonempty α] in
lemma reverse_place (i : Fin n) (X : Pair α d) :
    reverseRegister α d n (thA i X) = thA i.rev X := by
  exact Finite.algHom_ext_kron ((reverseRegister α d n).toAlgHom.comp (thA i))
    (thA i.rev) (fun M => by rw [AlgHom.comp_apply,thA_aux,thA_aux,
      AlgEquiv.coe_toAlgHom,reverse_aux]) (fun M => by rw [AlgHom.comp_apply,
        thA_site,thA_site,AlgEquiv.coe_toAlgHom,reverse_site,rv_loc]) X

lemma order_reverse (n : ℕ) : (lI n).reverse.map Fin.rev = lI n := by
  rw [lI,List.reverse_reverse]
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_map,List.getElem_reverse,List.getElem_finRange,List.getElem_finRange]
  apply Fin.ext
  simp [Fin.val_rev]
  omega

variable {G H : Gate α d}

omit [Nonempty α] in
lemma reverse_walk (hg : G.Rᴴ = -H.R) (X : Mat (α × Cfg d n)) (l : List (Fin n)) :
    reverseRegister α d n (G.Ul l * X * (G.Ul l)ᴴ) =
      (H.Ul (l.reverse.map Fin.rev))ᴴ * reverseRegister α d n X *
        H.Ul (l.reverse.map Fin.rev) := by
  induction l with
  | nil => simp [Gate.Ul_nil]
  | cons i l ih =>
    have he : reverseRegister α d n (G.Rg i)ᴴ = -H.Rg i.rev := by
      rw [Gate.Rg,← thA_conjTranspose,hg,map_neg,map_neg,reverse_place]; rfl
    have he' : reverseRegister α d n (G.Rg i) = -(H.Rg i.rev)ᴴ := by
      have h₁ := congrArg Matrix.conjTranspose he
      rw [conjTranspose_neg] at h₁
      change reverseRegister α d n ((G.Rg i)ᴴ)ᴴ = _ at h₁
      rwa [conjTranspose_conjTranspose] at h₁
    rw [Gate.Ul_cons,conjTranspose_mul,show G.Rg i * G.Ul l * X * ((G.Ul l)ᴴ * (G.Rg i)ᴴ) =
        G.Rg i * (G.Ul l * X * (G.Ul l)ᴴ) * (G.Rg i)ᴴ by simp only [Matrix.mul_assoc],
      map_mul,map_mul,he,he',ih,List.reverse_cons,List.map_append,
      Gate.Ul_append,List.map_singleton,Gate.Ul_cons,Gate.Ul_nil,mul_one,conjTranspose_mul]
    simp only [Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul,neg_neg]

omit [Nonempty α] in
theorem reverse_channel (hg : G.Rᴴ = -H.R) (X : ChainOp d n) :
    rv (G.TcA X) = H.TcU (rv X) := by
  rw [Gate.TcA,reverse_partial]
  have he := reverse_walk hg (siteHom α _ X) (lI n)
  rw [order_reverse,reverse_site] at he
  exact congrArg ptrA he

lemma reverse_local (hg : G.Rᴴ = -H.R) (n : ℕ) (X Y : ChainOp d (2*n+1)) :
    ⟪emb (-(n:ℤ)) _ Y,Rf (G.TrowA (emb (-(n:ℤ)) _ X))⟫_ℂ =
      ⟪emb (-(n:ℤ)) _ Y,H.Trow (Rf (emb (-(n:ℤ)) _ X))⟫_ℂ := by
  rw [inner_emb_left,toMat_Rf,G.toMat_TrowA (emb_mem_Ici _ _ _),toMat_emb,
    reverse_channel hg,Rf_emb,H.inner_Trow_emb,inner_emb]

theorem reverse_row (hg : G.Rᴴ = -H.R) (x : Hs d) :
    Rf (G.TrowA x) = H.Trow (Rf x) := by
  apply ext_inner_left ℂ
  intro y
  have hx := tendsto_EL_box x
  have h₁ : Tendsto _ atTop (𝓝 ⟪y,Rf (G.TrowA x)⟫_ℂ) := (tendsto_EL_box y).inner
    ((Rf.continuous.tendsto _).comp ((G.TrowA.continuous.tendsto _).comp hx))
  have h₂ : Tendsto _ atTop (𝓝 ⟪y,H.Trow (Rf x)⟫_ℂ) := (tendsto_EL_box y).inner
    ((H.Trow.continuous.tendsto _).comp ((Rf.continuous.tendsto _).comp hx))
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,← emb_toMat]
  exact reverse_local hg n _ _

lemma Scaling.negative {s : ℕ → ℕ} {u : ℕ → ℝ} {r v : ℝ} (h : Scaling s u r v) :
    Scaling s (fun N => -u N) r (-v) :=
  ⟨h.width,h.rapidity.neg.congr fun _ => (neg_div _ _).symm,h.positive⟩


end Kpz.Fluctuation
