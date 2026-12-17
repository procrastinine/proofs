import Kpz.ThermalRegister.CutLabels
import Kpz.ThermalCurrent.VertexLaurentFuse

/-!
# Tensor order for lists in a common cut

The first tensor factor can be the leftmost matrix factor of a row.
This convention agrees with the ordered products for the erasure
estimate. It differs from the stacking convention by a relabelling
of the two auxiliary spins.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Kpz.Profile.Cut

open Laurent (eA2_left eB2_right)

lemma swap_left (X : Joint α d n) :
    relabel (Equiv.prodComm α γ) (eA2 γ X) = eB2 γ X := by
  ext ⟨⟨b,a⟩,x⟩ ⟨⟨b',a'⟩,y⟩
  rw [relabel_apply,eB2_apply]
  exact eA2_apply _ _ _ _ _ _ _

lemma swap_right (X : Joint γ d n) :
    relabel (Equiv.prodComm α γ) (eB2 α X) = eA2 α X := by
  ext ⟨⟨b,a⟩,x⟩ ⟨⟨b',a'⟩,y⟩
  rw [relabel_apply,eA2_apply]
  exact eB2_apply _ _ _ _ _ _ _

lemma swap_gate_left (X : PairM α (Fin d)) :
    relabel (Equiv.prodComm α γ) (gA γ X) = Mixed.right γ α _ X := by
  ext ⟨⟨b,a⟩,x⟩ ⟨⟨b',a'⟩,y⟩
  rw [relabel_apply,Mixed.right,extend_entry,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]
  exact gA_apply X a a' b b' x y

lemma swap_gate_right (X : PairM γ (Fin d)) :
    relabel (Equiv.prodComm α γ) (gB α X) = Mixed.left γ α _ X := by
  ext ⟨⟨b,a⟩,x⟩ ⟨⟨b',a'⟩,y⟩
  rw [relabel_apply,Mixed.left,extend_entry,auxHom_apply,kronecker_apply,Matrix.one_apply]
  exact gB_apply X a a' b b' x y

def joinGate (R : Gate α d) (S : Gate γ d) : Gate (α × γ) d :=
  changeGate (Equiv.prodComm γ α) (S.stack R)

lemma joinGate_R (R : Gate α d) (S : Gate γ d) :
    (joinGate R S).R = Laurent.join R.R S.R := by
  change relabel _ (S.stack R).R = _
  rw [Gate.stack_R,map_mul,swap_gate_right,swap_gate_left]
  rfl

lemma joinGate_Ug (R : Gate α d) (S : Gate γ d) :
    (joinGate R S).Ug (r:=n) = Laurent.join R.Ug S.Ug := by
  rw [joinGate,relabel_full,Gate.stack_Ug,map_mul,swap_right,swap_left,eA2_left,eB2_right]
  rfl

lemma swap_includeRight (S : Gate γ d) (k : ℕ) (A : Joint α d n) :
    relabel (Equiv.prodComm γ α) (includeRight S k A) =
      turnBy (Mixed.right α γ _ (tailRow S k))ᴴ (Mixed.left α γ _ A) := by
  rw [includeRight_apply,relabel_turn,relabel_star,swap_left,swap_right,eB2_right,eA2_left]

lemma includeLeft_mixed (S : Gate γ d) (k : ℕ) (A : Joint α d n) :
    includeLeft S k A = turnBy (Mixed.right α γ _ (S.Uk k)) (Mixed.left α γ _ A) := by
  rw [includeLeft_apply,eB2_right,eA2_left]

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} [Nonempty α] [Nonempty γ] (T : Train η R) (W : Train η S)

def append : Train η (joinGate R S) := (W.combine T).change (Equiv.prodComm _ _)

lemma append_cut (n k : ℕ) :
    (T.append W).cut n k = relabel (Equiv.prodComm γ α) ((W.combine T).cut n k) :=
  change_cut _ _ _ _

lemma append_gibbs (hk : k ≤ n+1) (β : ℝ) (X : Joint α d (n+1)) :
    gibbs ((T.append W).cut n k) β
        (turnBy (Mixed.right α γ _ (tailRow S k))ᴴ (Mixed.left α γ _ X)) =
      gibbs (W.opposite T n) β (eB2 γ (turnBy (R.Uk k)ᴴ X)) := by
  rw [append_cut,← swap_includeRight,relabel_gibbs,gibbs_right W T hk]

end Train
end Kpz.ThermalTransport
