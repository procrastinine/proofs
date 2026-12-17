import Kpz.ThermalCurrent.VertexShiftPacket
import Kpz.ThermalRegister.CutBoxPad

/-!
# The two-site input at a moving cut
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


open Laurent Kpz.Profile

def cutPairMap (n : ℕ) : Joint α d 2 →⋆ₐ[ℂ] Joint α d (edges n+1) where
  toFun := pad (edges n+1) (n+1)
  map_zero' := map_zero _
  map_one' := pad_one
  map_add' := map_add _
  map_mul' X Y := pad_mul _ _ (by unfold edges; omega)
  map_star' X := pad_star X
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,Algebra.algebraMap_eq_smul_one]
    exact congrArg (z • ·) pad_one

lemma extend_first (X : Joint α d n) :
    extendStar _ (auxStar α γ) X = eA2 γ X := by
  refine algHom_ext_kron (extendStar _ (auxStar α γ)).toAlgHom (eA2 γ) ?_ ?_ X
  · intro A
    exact (extendStar_aux _ _ A).trans (eA2_aux A).symm
  exact fun Y => (extendStar_site _ Y).trans (eA2_site Y).symm

lemma extend_second (X : Joint γ d n) :
    extendStar _ (siteStar α γ) X = eB2 α X := by
  refine algHom_ext_kron (extendStar _ (siteStar α γ)).toAlgHom (eB2 α) ?_ ?_ X
  · intro A
    exact (extendStar_aux _ _ A).trans (eB2_aux A).symm
  exact fun Y => (extendStar_site _ Y).trans (eB2_site Y).symm

lemma cutPairMap_lift (f : Emb α γ) (n : ℕ) (X : Joint α d 2) :
    extendStar _ f (cutPairMap n X) = cutPairMap n (extendStar _ f X) := by
  refine algHom_ext_kron ((extendStar _ f).toAlgHom.comp (cutPairMap n).toAlgHom)
    ((cutPairMap n).toAlgHom.comp (extendStar _ f).toAlgHom) ?_ ?_ X
  · intro Y
    change extendStar _ f (pad _ _ _) = pad (edges n+1) (n+1) (extendStar _ f _)
    rw [pad_aux,extendStar_aux,extendStar_aux,pad_aux]
  intro Y
  change extendStar _ f (pad _ _ _) = pad (edges n+1) (n+1) (extendStar _ f _)
  rw [pad_site,extendStar_site,extendStar_site,pad_site]

lemma cutPairMap_first (n : ℕ) (X : Joint α d 2) :
    eA2 γ (cutPairMap n X) = cutPairMap n (eA2 γ X) := by
  rw [←extend_first,cutPairMap_lift,extend_first]

lemma cutPairMap_second (n : ℕ) (X : Joint γ d 2) :
    eB2 α (cutPairMap n X) = cutPairMap n (eB2 α X) := by
  rw [←extend_second,cutPairMap_lift,extend_second]

def cutPair (R : Gate α d) (X : Joint α d 2) : CutSeries α d :=
  fun n => cutPairMap n (turnBy (R.Rg 0) X)

lemma cutPair_middle (R : Gate α d) (X : Joint α d 2) (n : ℕ) :
    Middle n 1 (cutPair R X n) := by
  intro b i hi
  apply pad_site_away (o:=n+1) (m:=2)
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hi <;> omega

lemma cutPair_local (R : Gate α d) (X : Joint α d 2) :
    LocalCut (cutPair R X) :=
  ⟨⟨1,Eventually.of_forall (cutPair_middle R X)⟩,
    ⟨‖turnBy (R.Rg 0) X‖,Eventually.of_forall fun n =>
      NonUnitalStarAlgHom.norm_apply_le (cutPairMap n) _⟩⟩

lemma cutPair_hs [Nonempty α] (R : Gate α d) (X : Joint α d 2) (n : ℕ) :
    normalizedHS (cutPair R X n) = normalizedHS X :=
  (normalizedHS_hom (cutPairMap n) _).trans
    (normalizedHS_hom (turnHom (R.Rg 0) (R.Rg_unitary _).1) X)

lemma cutPair_lift (f : Emb α γ) (R : Gate α d) (X : Joint α d 2) (n : ℕ) :
    extendStar _ f (cutPair R X n) = cutPair (liftGate f R) (extendStar _ f X) n := by
  rw [cutPair,cutPairMap_lift,lift_turn,cutPair,lift_vertex]

end Auxiliary
end Kpz.ThermalTransport
