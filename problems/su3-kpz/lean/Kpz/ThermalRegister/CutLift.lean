import Kpz.ThermalRegister.CutHamiltonian
import Kpz.ThermalRegister.CutTrace
import Kpz.ThermalCurrent.VertexLaurentSlots

/-!
# Including a register into a larger matrix algebra

A common register space can contain many separate finite trains. A
unital star homomorphism on their register matrices transports a train
and preserves its Gibbs state exactly, even with unused factors.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

open Laurent

namespace Auxiliary

variable (f : Emb α γ)

def liftGate (f : Emb α γ) (R : Gate α d) : Gate γ d where
  R := extendStar (Fin d) f R.R
  unit_left := by rw [← star_adj,← map_mul,R.unit_left,map_one]
  unit_right := by rw [← star_adj,← map_mul,R.unit_right,map_one]

lemma lift_vertex (R : Gate α d) (i : Fin n) :
    (liftGate f R).Rg i = extendStar _ f (R.Rg i) :=
  (Profile.Cut.extend_thA f.toAlgHom i R.R).symm

lemma lift_row (R : Gate α d) (J : List (Fin n)) :
    (liftGate f R).Ul J = extendStar _ f (R.Ul J) := by
  rw [Gate.Ul,Gate.Ul,map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => lift_vertex f R i)

lemma lift_full (R : Gate α d) :
    (liftGate f R).Ug (r:=n) = extendStar _ f R.Ug := lift_row f R (lI n)

lemma lift_head [NeZero d] [Nonempty α] [Nonempty γ] (R : Gate α d) (k : ℕ) :
    (liftGate f R).Uk (r:=n) k = extendStar _ f (R.Uk k) := by
  rw [Gate.Uk_eq_Ul,Gate.Uk_eq_Ul,lift_row]

lemma lift_tail (R : Gate α d) (k : ℕ) :
    (tailRow (liftGate f R) k : Joint γ d n) = extendStar _ f (tailRow R k) := by
  rw [tailRow,tailRow,pk_list,pk_list,lift_row]

lemma lift_turn (U X : Joint α d n) :
    extendStar _ f (turnBy U X) = turnBy (extendStar _ f U) (extendStar _ f X) := by
  rw [turnBy,turnBy,map_mul,map_mul,star_adj]

lemma lift_perturbation [NeZero d] {i : Fin (n+1)} {X : Joint α d (n+1)} {B : ℝ}
    (h : Perturbation i X B) : Perturbation i (extendStar _ f X) B := by
  refine ⟨?_,by rw [← star_adj,h.herm],(NonUnitalStarAlgHom.norm_apply_le _ X).trans h.bound⟩
  intro A hA
  rw [← extendStar_site f A]
  exact (h.site _ hA).map _

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (f : Emb α γ)

def lift (T : Train η R) (f : Emb α γ) : Train η (liftGate f R) where
  C n b := extendStar _ f (T.C n b)
  B := T.B
  local_term n b := lift_perturbation f (T.local_term n b)
  slide n := by
    have h := (T.slide n).map (extendStar _ f)
    rw [free,map_add,map_add,extendStar_site] at h
    rw [lift_full]
    exact h

lemma lift_cut [Nonempty α] [Nonempty γ] (n k : ℕ) :
    (T.lift f).cut n k = extendStar _ f (T.cut n k) := by
  rw [cut,cut,lift_head,lift_turn,free,map_add,free,extendStar_site]
  rfl

lemma lift_expect [Nonempty α] [Nonempty γ] (k : ℕ) (β : ℝ) (A : Joint α d (n+1)) :
    gibbs ((T.lift f).cut n k) β (extendStar _ f A) = gibbs (T.cut n k) β A := by
  rw [lift_cut]
  exact gibbs_hom (extendStar _ f).toAlgHom _ _ _

end Train
end Kpz.ThermalTransport
