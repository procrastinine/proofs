import Kpz.ThermalDefect.CutEmbedding
import Kpz.Yangian.MixedLegs

/-!
# A charge on the first register visited by the sweep

The other register cancels exactly in the finite observable.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty γ] {R : Gate α d} {S : Gate γ d}

open Laurent
open Kpz.Yangian.Mixed Kpz.Profile.Cut

namespace Auxiliary

variable {n : ℕ}

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma spectator_left (X : Joint α d n) (Q : Matrix γ γ ℂ) :
    Commute (eA2 γ X) (auxHom _ _ (siteHom α γ Q)) := by
  rw [eA2_left]
  simpa only [Mixed.pair,map_zero,zero_add,add_zero] using
    (left_commutes (D:=X) (T:=0) (S:=0) Q (by simp [Mixed.pair]))

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma spectator_right (X : Joint γ d n) (Q : Matrix α α ℂ) :
    Commute (eB2 α X) (auxHom _ _ (auxHom α γ Q)) := by
  rw [eB2_right]
  simpa only [Mixed.pair,map_zero,zero_add,add_zero] using
    (right_commutes (D:=X) (U:=0) (S:=0) Q (by simp [Mixed.pair]))

lemma join_head (R : Gate α d) (S : Gate γ d) (k : ℕ) :
    (joinGate R S).Uk (r:=n) k = eA2 γ (R.Uk k) * eB2 α (S.Uk k) := by
  rw [joinGate,relabel_head,head_stack,map_mul,swap_right,swap_left]

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma peel {U : Joint α d n} (hu : Uᴴ * U = 1)
    {X : Joint α d n} (hc : Commute U X) (V : Joint α d n) :
    (U * V)ᴴ * X * (U * V) = Vᴴ * X * V := by
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc X,← hc.eq,Matrix.mul_assoc U,
    ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,Matrix.mul_assoc]

lemma stack_spin (R : Gate α d) (S : Gate γ d) (Q : Matrix α α ℂ) (n : ℕ) :
    fullRegister (R.stack S) (auxHom α γ Q) n = eA2 γ (fullRegister R Q n) := by
  rw [fullRegister,head_stack,peel (right_unit (S.Uk_unitary _).1)
    (spectator_right _ _),fullRegister,map_mul,map_mul,eA2_conjTranspose,eA2_aux]

lemma join_spin (R : Gate α d) (S : Gate γ d) (Q : Matrix γ γ ℂ) (n : ℕ) :
    fullRegister (joinGate R S) (siteHom α γ Q) n = eB2 α (fullRegister S Q n) := by
  rw [fullRegister,join_head,peel (left_unit (R.Uk_unitary _).1)
    (spectator_left _ _),fullRegister,map_mul,map_mul,eB2_conjTranspose,eB2_aux]

end Auxiliary
end Kpz.ThermalTransport
