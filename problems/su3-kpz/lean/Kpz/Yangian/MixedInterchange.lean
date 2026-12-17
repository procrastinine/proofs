import Kpz.Yangian.MixedUnitary
import Kpz.Profile.ScatterInvariant

/-!
# Interchanging two quadratic rows at arbitrary real rapidities

A common physical exchange tending to the identity, scalar row
commutants and local infinitesimal rigidity suffice. Compactness of
the unitary group includes coincident parameters. The same matrix
works for all simultaneous spectral shifts.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

namespace Row

variable (A : Row V α) (B : Row V β)

open Filter Topology
open scoped Matrix.Norms.Operator

lemma continuous : Continuous A.L := by
  rw [show A.L = (fun x : ℝ => A.L 0 + (x:ℂ) • A.lin + (x:ℂ)^2 • 1)
    from funext A.expansion]
  fun_prop

lemma closed_interchange :
    IsClosed {p : ℝ × unitaryGroup (α × β) ℂ | A.Interchange B p.1 p.2.val} := by
  have hu : Continuous (fun p : ℝ × unitaryGroup (α × β) ℂ => p.2.val) :=
    continuous_snd.subtype_val
  simp only [Interchange,Commute,SemiconjBy,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter fun a => isClosed_eq (hu.mul continuous_const)
    (continuous_const.mul hu)).inter (isClosed_iInter fun x => ?_)
  have hv := (firstTwo α β γ).toLinearMap.continuous_of_finiteDimensional.comp hu
  have hb : Continuous fun p : ℝ × unitaryGroup (α × β) ℂ => B.second (α:=α) (x+p.1) :=
    (right α β γ).toLinearMap.continuous_of_finiteDimensional.comp
      (B.continuous.comp (continuous_const.add continuous_fst))
  exact isClosed_eq (hv.mul (continuous_const.mul hb)) ((hb.mul continuous_const).mul hv)

variable [Nonempty α] [Nonempty β] [Nonempty γ] {A B} {R : ℝ → PairM γ γ}

theorem CommonExchange.all (h : A.CommonExchange B R) (ha : A.Rigid) (hb : B.Rigid) (u : ℝ) :
    A.Admits B u := by
  let : CompactSpace (unitaryGroup (α × β) ℂ) := Kpz.Profile.Scatter.compact_unitary
  let E := {p : ℝ × unitaryGroup (α × β) ℂ | A.Interchange B p.1 p.2.val}
  have hc : IsClosed (Prod.fst '' E) :=
    isClosedMap_fst_of_compactSpace _ (A.closed_interchange B)
  have hf : {v | A.Admits B v}ᶜ.Finite := mem_cofinite.mp (h.generic ha hb)
  have hd : Dense {v | A.Admits B v} := by
    simpa only [compl_compl] using hf.countable.dense_compl ℝ
  have hi : {v | A.Admits B v} ⊆ Prod.fst '' E := by
    rintro v ⟨M,hM⟩
    exact ⟨(v,M),hM,rfl⟩
  obtain ⟨⟨w,M⟩,hM,hw⟩ := closure_minimal hi hc (hd u)
  change w = u at hw
  subst w
  exact ⟨M,hM⟩

theorem CommonExchange.braid (h : A.CommonExchange B R) (ha : A.Rigid) (hb : B.Rigid)
    (u v : ℝ) :
    ∃ M : PairM α β, Mᴴ * M = 1 ∧ M * Mᴴ = 1 ∧
      (∀ a, Commute M (pair (A.T a) (B.T a))) ∧
      ∀ z : ℝ, emb12 M * emb13 (A.L (u+z)) * emb23 (B.L (v+z)) =
        emb23 (B.L (v+z)) * emb13 (A.L (u+z)) * emb12 M := by
  obtain ⟨M,hc,he⟩ := h.all ha hb (v-u)
  refine ⟨M.val,M.property.1,M.property.2,hc,fun z => ?_⟩
  have e := congrArg (reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β γ)) (he (u+z))
  rw [show u+z+(v-u) = v+z by ring] at e
  simp only [first,second,map_mul,as_first,as_left,as_right] at e
  rw [mul_assoc]
  exact e

end Row
end Kpz.Yangian.Mixed
