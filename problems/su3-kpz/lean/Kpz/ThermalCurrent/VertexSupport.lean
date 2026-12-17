import Kpz.ThermalCurrent.VertexControl
import Kpz.ThermalCurrent.VertexCurrentSpan

/-!
# Support of projected differences

Only the initial support and the sites selected for a sweep can
contribute to its output. Tracing a site then removes it from
the support, even before any norm estimate is used.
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

open Kpz.Rows.Finite

theorem OnSites.trace (hx : OnSites E X) (U : Finset (Fin n)) :
    OnSites (E \ U) (traceSites U X) := by
  induction U using Finset.induction_on with
  | empty => rwa [sdiff_empty,traceSites_empty]
  | @insert i U hi ih =>
    rw [traceSites_insert hi]
    intro j hj
    by_cases hji : j = i
    · subst j; exact MU.comm_ptr _ _
    refine MU.comm_ptr_of_comm _ _ (siteMU_commutes hji) (ih j ?_)
    simp only [mem_sdiff,mem_insert] at hj ⊢
    grind

variable [NeZero d]

theorem commute_pass (R : Gate α d) (hi : i ∉ E)
    (hy : (SU α i).Comm Y) : (SU α i).Comm (pass R E Y) := by
  induction E using Finset.induction_on_min with
  | empty => rwa [pass_empty]
  | insert j E hj ih =>
    simp only [mem_insert,not_or] at hi
    obtain ⟨h₁,h₂⟩ := R.SU_comm_Rg hi.1
    rw [pass_next R hj]
    exact MU.comm_mul _ (MU.comm_mul _ h₂ (ih hi.2)) h₁

theorem OnSites.sweep (hx : OnSites E X) (R : Gate α d) :
    OnSites E (Sparse.sweep R E X) := by
  intro i hi a b
  have h := commute_pass R hi (Gate.SU_comm_siteHom (α:=α) (hx i hi)) a b
  rw [SU_E] at h
  rw [sweep_pass,siteMU_E,← ptrA_mul_siteHom,← ptrA_siteHom_mul,h]

theorem OnSites.power (hx : OnSites E X) (R : Gate α d) (k : ℕ) :
    OnSites E (Sparse.power R X k E) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [power_next]; exact ih.sweep R

theorem projected_support {B : Finset (Fin n)} (hx : OnSites B X)
    (R : Gate α d) (S U : Finset (Fin n)) (k : ℕ) :
    OnSites (B ∪ (S \ U)) (traceSites U (mixed B S (power R X k))) := by
  have ht := OnSites.mixed (F:=power R X k)
    (fun D (hd : B ⊆ D) => (hx.mono hd).power R k) (subset_refl B) S
  refine (ht.trace U).mono ?_
  intro i hi
  simp only [mem_union,mem_sdiff] at *
  grind

theorem current_support (η : Bond d) (V : Rep G (Fin d)) {x : ℕ} (hx : x+2 ≤ n) (a : Fin N) :
    OnSites (bondSites hx) (Turn.currents η V n x a) := by
  intro i hi
  have h₁ : i.val ≠ x := fun e => hi (mem_insert.mpr (Or.inl (Fin.ext e)))
  have h₂ : i.val ≠ x+1 := fun e =>
    hi (mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext e))))
  have hb : (siteMU i).Comm (padL d 0 n x 2 η.h) := by
    have h := η.comm_bondF 0 (x:ℤ) i (by omega) (by omega)
    rw [Bond.bondF,dite_eq_left (by omega),sub_zero,Int.toNat_natCast] at h
    exact h
  have hs : (siteMU i).Comm (Turn.spins V (⟨x+1,hx⟩ : Fin n) a) := fun u v =>
    loc_comm (show (⟨x+1,hx⟩ : Fin n) ≠ i from fun e => h₂ (congrArg Fin.val e.symm)) _ _
  rw [Turn.currents_eq hx,ad_apply]
  exact MU.comm_smul _ _ (MU.comm_sub _ (MU.comm_mul _ hb hs) (MU.comm_mul _ hs hb))

end Sparse
end Kpz.ThermalCurrent
