import Kpz.ThermalCurrent.VertexShiftWave

/-!
# Translation of the two sweep embeddings before returning the cut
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


variable [Nonempty α] [Nonempty γ]

lemma advance_star (X : Joint α d (n+1)) :
    advanceJoint α d n Xᴴ = (advanceJoint α d n X)ᴴ := map_star _ _

lemma advance_turn (U X : Joint α d (n+1)) :
    advanceJoint α d n (turnBy U X) =
      turnBy (advanceJoint α d n U) (advanceJoint α d n X) := by
  rw [turnBy,map_mul,map_mul,advance_star]
  rfl

lemma advance_first (X : Joint α d (n+1)) :
    advanceJoint (α × γ) d n (eA2 γ X) = eA2 γ (advanceJoint α d n X) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
  rw [eA2_apply]
  exact eA2_apply X a a' b b' _ _

lemma advance_second (X : Joint γ d (n+1)) :
    advanceJoint (α × γ) d n (eB2 α X) = eB2 α (advanceJoint γ d n X) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
  rw [eB2_apply]
  exact eB2_apply X a a' b b' _ _

lemma advance_partial (R : Gate α d) (hk : k+l ≤ n) :
    advanceJoint α d n (R.Pk k l) = R.Pk (k+1) l := by
  induction l with
  | zero => rw [Gate.Pk,Gate.Pk,map_one]
  | succ l ih =>
    have h₁ : k+l < n+1 := by omega
    have h₂ : k+1+l < n+1 := by omega
    have he : (⟨k+l,h₁⟩:Fin (n+1))+1 = ⟨k+1+l,h₂⟩ := advance_at (by simp;omega)
    rw [Gate.Pk,Gate.Pk,dite_eq_left h₁,dite_eq_left h₂,map_mul,ih (by omega),
      Gate.Rg,Gate.Rg,advance_thA,he]

lemma advance_head (R : Gate α d) (hk : k ≤ n) :
    advanceJoint α d n (R.Uk k) = R.Pk 1 k := by
  have he := R.Uk_add (r:=n+1) 0 k
  rw [zero_add,Gate.Uk,Matrix.mul_one] at he
  rw [he,advance_partial R (by omega)]

lemma advance_right (R : Gate α d) (hk : k ≤ edges n)
    {X : Joint γ d (edges n+1)} (ha : Middle n r X) (hr : r ≤ n) :
    advanceJoint (α × γ) d _ (includeRight R k X) =
      includeRight R (k+1) (advanceJoint γ d _ X) := by
  have hx : ∀ i : Fin (edges n+1), edges n ≤ i.val → (SU γ i).Comm X :=
    fun i hi => ha true i (show n+1+r+1 ≤ i.val by unfold edges at hi; omega)
  rw [truncate_right R hk (Nat.le_succ _) hx,advance_turn,advance_star,advance_first,
    advance_second,advance_partial R (by omega),includeRight_apply,tailRow,
    show edges n+1-(k+1)=edges n-k by omega]

lemma advance_left (S : Gate γ d) (hk : k ≤ edges n)
    {X : Joint α d (edges n+1)} (ha : Middle n r X) (hr : r ≤ n) :
    advanceJoint (α × γ) d _ (includeLeft S k X) =
      includeLeft S (k+1) (advanceJoint α d _ X) := by
  have hx : ∀ i : Fin (edges n+1), i.val < 1 → (SU α i).Comm (advanceJoint α d _ X) := by
    intro i hi
    have he := advance_away (ha true (Fin.last (edges n))
      (show n+1+r+1 ≤ edges n from by unfold edges; omega))
    rw [advance_last,show (0:Fin (edges n+1)) = i from Fin.ext (by simp;omega)] at he
    exact he
  rw [includeLeft_apply,advance_turn,advance_first,advance_second,advance_head S hk,
    truncate_left S (l:=1) (by omega) (by omega) hx,Nat.add_sub_cancel]

end Auxiliary
end Kpz.ThermalTransport
