import Kpz.Inputs.SymPowerAction
import Kpz.Inputs.SymPowerDimension
import Kpz.Inputs.EndSymHighest
import Kpz.Lax.Model
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The compressed occupation generators realize the named one-row irreducible. -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti Kpz.Lax Matrix Module

namespace Kpz.Inputs

/-- Coordinates in the orthonormal basis used by the KPZ Lax operator. -/
def SymCarrier (d t : ℕ) := SymIdx d t → ℂ
instance (d t : ℕ) : AddCommGroup (SymCarrier d t) :=
  inferInstanceAs (AddCommGroup (SymIdx d t → ℂ))
instance (d t : ℕ) : Module ℂ (SymCarrier d t) :=
  inferInstanceAs (Module ℂ (SymIdx d t → ℂ))
instance (d t : ℕ) : FiniteDimensional ℂ (SymCarrier d t) :=
  inferInstanceAs (FiniteDimensional ℂ (SymIdx d t → ℂ))

def symLieHom (d t : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SymCarrier d t) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.toLieHom).comp
    (glAction (symRep d t).g (fun a b c e => (symRep d t).comm a b c e))

instance (d t : ℕ) : LieRingModule (Matrix (Fin d) (Fin d) ℂ) (SymCarrier d t) :=
  LieRingModule.compLieHom _ (symLieHom d t)
instance (d t : ℕ) : LieModule ℂ (Matrix (Fin d) (Fin d) ℂ) (SymCarrier d t) :=
  LieModule.compLieHom _ (symLieHom d t)

theorem lie_single_symCarrier {d t : ℕ} (a b : Fin d) (v : SymCarrier d t) :
    ⁅Matrix.single a b (1:ℂ), v⁆ = (symG (s := t) a b).mulVec v := by
  change Matrix.toLinAlgEquiv' (glAction _ _ (Matrix.single a b 1)) v = _
  rw [glAction_single]
  rfl

private def highestWord (d t : ℕ) [NeZero d] : Cfg d t → ℂ :=
  fun w => if w = fun _ => 0 then 1 else 0

private theorem highestWord_mem (d t : ℕ) [NeZero d] :
    WithLp.toLp 2 (highestWord d t) ∈ symSub d t := by
  intro σ w
  change highestWord d t (w ∘ σ) = highestWord d t w
  have h : (w ∘ σ = fun _ => 0) ↔ w = fun _ => 0 := by
    constructor
    · intro he
      funext i
      simpa using congrFun he (σ.symm i)
    · rintro rfl
      rfl
  simp only [highestWord, h]

private theorem highestWord_upper {d t : ℕ} [NeZero d] (a b : Fin d) (hab : a < b) :
    (Gfull d t a b).mulVec (highestWord d t) = 0 := by
  funext w
  simp only [Gfull, sum_mulVec', Finset.sum_apply, eu_loc_mulVec, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h : Function.update w i b ≠ fun _ => 0 := by
    intro he
    have hb : b = 0 := by simpa using congrFun he i
    exact (not_lt_of_ge (Fin.zero_le _)) (hb ▸ hab)
  simp [highestWord, h]

private theorem highestWord_diag {d t : ℕ} [NeZero d] (a : Fin d) :
    (Gfull d t a a).mulVec (highestWord d t) =
      ((rowShape t).rowLen a : ℂ) • highestWord d t := by
  funext w
  simp only [Gfull, sum_mulVec', Finset.sum_apply, eu_loc_mulVec, Pi.smul_apply]
  have hu (i : Fin t) (h : w i = a) : Function.update w i a = w := h ▸ Function.update_eq_self i w
  simp_rw [ite_congr rfl (fun h => congrArg (highestWord d t) (hu _ h)) (fun _ => rfl)]
  by_cases hw : w = fun _ => 0
  · subst w
    by_cases ha : a = 0
    · subst a
      simp [highestWord, rowShape]
    · have haz : ¬(a : ℕ) < 1 := by
        intro h
        exact ha (Fin.ext (by change (a:ℕ) = 0; omega))
      simp [highestWord, rowShape, Ne.symm ha, haz]
  · simp [highestWord, hw]

private theorem coordinate_generator {d t : ℕ} {v : EuclideanSpace ℂ (Cfg d t)}
    (hv : v ∈ symSub d t) (a b : Fin d) :
    (symG (s := t) a b).mulVec ((symJ d t)ᴴ.mulVec v) =
      (symJ d t)ᴴ.mulVec ((Gfull d t a b).mulVec v) := by
  simp only [symG, ← Matrix.mulVec_mulVec, symJ_mulVec_conj hv]

/-- The concrete symmetric-power action is isomorphic to the one-row highest-weight module. -/
def symIrrepEquiv {d t : ℕ} (hd : 1 ≤ d) :
    SymCarrier d t ≃ₗ⁅ℂ, Matrix (Fin d) (Fin d) ℂ⁆
      glIrreducible d (fun i => ((rowShape t).rowLen i : ℂ)) := by
  letI : NeZero d := ⟨by omega⟩
  let v : SymCarrier d t := (symJ d t)ᴴ.mulVec (highestWord d t)
  have hc (a b : Fin d) := coordinate_generator (highestWord_mem d t) a b
  have hv : IsGlHighestWeightVector (fun i : Fin d => ((rowShape t).rowLen i : ℂ)) v := by
    apply isGlHighestWeightVector_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      have he := symJ_mulVec_conj (highestWord_mem d t)
      change (symJ d t).mulVec v = highestWord d t at he
      change (symJ d t)ᴴ.mulVec (highestWord d t) = (0 : SymIdx d t → ℂ) at hz
      simp [v, hz] at he
      have hh := congrFun he (fun _ => 0)
      simp [highestWord] at hh
    · intro a
      rw [lie_single_symCarrier]
      change _ = _ • ((symJ d t)ᴴ.mulVec (highestWord d t))
      rw [hc, highestWord_diag, Matrix.mulVec_smul]
      rfl
    · intro a b hab
      rw [lie_single_symCarrier]
      change _ = (0 : SymIdx d t → ℂ)
      rw [hc, highestWord_upper a b hab, Matrix.mulVec_zero]
  have hdim : finrank ℂ (SymCarrier d t) =
      finrank ℂ (glIrreducible d fun i => ((rowShape t).rowLen i : ℂ)) := by
    change finrank ℂ (Fin _ → ℂ) = _
    rw [Module.finrank_fin_fun, finrank_glIrreducible_row hd]
    exact (symOrbitEquiv (symSub d t) (fun _ => Iff.rfl)).finrank_eq.trans
      (Module.finrank_fintype_fun_eq_card ℂ)
  letI : Nontrivial (SymCarrier d t) := ⟨⟨v, 0, hv.ne_zero⟩⟩
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin d) (Fin d) ℂ) (SymCarrier d t) :=
    LieModule.IsIrreducible.mk (fun P hP => (eq_bot_or_top_of_highestWeight_finrank hv hdim P).resolve_left hP)
  exact (nonempty_lieModuleEquiv_glIrreducible (isGlDominantIntegral_rowLen (rowShape t)) hv).some

theorem symIrrepEquiv_generator {d t : ℕ} (hd : 1 ≤ d) (a b : Fin d) (v : SymCarrier d t) :
    symIrrepEquiv hd ((symG (s := t) a b).mulVec v) =
      ⁅Matrix.single a b (1:ℂ), symIrrepEquiv hd v⁆ := by
  rw [← lie_single_symCarrier]
  exact (symIrrepEquiv hd : _ ≃ₗ⁅ℂ,_⁆ _).map_lie'

end Kpz.Inputs
