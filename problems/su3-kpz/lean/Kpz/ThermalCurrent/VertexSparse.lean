import Kpz.ThermalCurrent.VertexStack

/-!
# Transfer channels supported on selected sites

Replacing some scattering gates by identities gives a channel on the
same interval. Finite differences of these channels allow the number
of sites through which repeated scattering spreads to be controlled.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

/-- A physical operator has no dependence on the sites outside E. -/
def OnSites (E : Finset (Fin n)) (X : Obs d n) := ∀ i ∉ E, (siteMU i).Comm X

/-- The spin direction transforms by the adjoint action. -/
def Adjoint (V : Rep G (Fin d)) (X : Fin N → Obs d n) :=
  ∀ a b, adM (Block.sumSpin (V.T a) n) (X b) = Complex.I • ∑ c, (G.f a b c : ℂ) • X c

/-- Conjugation by the gates at E, with the register left open. -/
def pass (R : Gate α d) (E : Finset (Fin n)) : Module.End ℂ (Joint α d n) where
  toFun X := Turn.path R.Rg E (Real.pi/2) X
  map_add' := by intro X Y; simp only [Turn.path,Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro c X; simp only [Turn.path,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem pass_apply (R : Gate α d) (E : Finset (Fin n)) (Y : Joint α d n) :
    pass R E Y = Turn.path R.Rg E (Real.pi/2) Y := rfl

theorem pass_next (R : Gate α d) (hi : ∀ j ∈ E, i < j) (Y : Joint α d n) :
    pass R (insert i E) Y = (R.Rg i)ᴴ * pass R E Y * R.Rg i := by
  rw [pass_apply,Turn.path_next _ hi,Turn.at_half,pass_apply]

theorem pass_empty (R : Gate α d) (Y : Joint α d n) :
    pass R ∅ Y = Y := Turn.path_empty ..

/-- A fresh trace register for the selected sites. -/
def sweep (R : Gate α d) (E : Finset (Fin n)) : Module.End ℂ (Obs d n) :=
  ptrAL ∘ₗ pass R E ∘ₗ (siteHom α _).toLinearMap

theorem sweep_apply (R : Gate α d) (E : Finset (Fin n)) (X : Obs d n) :
    sweep R E X = ptrA (Turn.path (R.Rg (r:=n)) E (Real.pi/2) (siteHom α _ X)) := rfl

theorem sweep_pass (R : Gate α d) (E : Finset (Fin n)) (X : Obs d n) :
    sweep R E X = ptrA (pass R E (siteHom α _ X)) := rfl

theorem sweep_full (R : Gate α d) (X : Obs d n) : sweep R univ X = R.TcU X := by
  rw [sweep_apply,Turn.path,Turn.product,Fin.sort_univ]
  simp only [Turn.at_half]
  rfl

/-- A uniform contraction on adjoint observables in at most m sites. -/
def Gap (R : Gate α d) (V : Rep G (Fin d)) (m : ℕ) (θ : ℝ) :=
  ∀ {n : ℕ} (E : Finset (Fin n)), E.card ≤ m → ∀ X : Fin N → Obs d n,
    Adjoint V X → (∀ a, OnSites E (X a)) → ∀ M : ℝ, 0 ≤ M → (∀ a, ‖X a‖ ≤ M) →
      ∀ a, ‖sweep R E (X a)‖ ≤ θ * M

theorem tracePairwise (S : Finset (Fin n)) :
    (S : Set (Fin n)).Pairwise (Function.onFun Commute fun i => (siteMU (d:=d) i).ptrL) :=
  fun _ _ _ _ hij => LinearMap.ext (MU.ptr_comm_ptr _ _ (siteMU_commutes hij))

/-- Average the specified sites against normalized trace. -/
def traceSites (S : Finset (Fin n)) : Module.End ℂ (Obs d n) :=
  S.noncommProd (fun i => (siteMU (d:=d) i).ptrL) (tracePairwise S)

theorem traceSites_empty (X : Obs d n) : traceSites ∅ X = X := by
  rw [traceSites,noncommProd_empty]; rfl

theorem traceSites_insert (hi : i ∉ S) (X : Obs d n) :
    traceSites (insert i S) X = (siteMU i).ptr (traceSites S X) := by
  rw [traceSites,noncommProd_insert_of_notMem _ _ _ _ hi]; rfl

theorem traceSites_insert' (hi : i ∉ S) (X : Obs d n) :
    traceSites (insert i S) X = traceSites S ((siteMU i).ptr X) := by
  rw [traceSites,noncommProd_insert_of_notMem' _ _ _ _ hi]; rfl

end Sparse
end Kpz.ThermalCurrent
