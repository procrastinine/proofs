import Kpz.ThermalRegister.CutSplit

/-!
# The reference energy as a sum of endpoint balls

The half of a box adjacent to its outermost site is precisely the ball
used to estimate relative exponentials from the endpoint.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d]

lemma halfBonds (η : Bond d) (b : Bool) (n : ℕ) :
    padL d 0 (edges n+1) (halfStart b n) (halfEdges b n+1) (η.HZ 0 (halfEdges b n+1)) =
      nearH η (endSite b (edges n)) (halfEdges b n) := by
  rw [HZ_bonds,map_sum,nearH,bondEnergy]
  have hf := halfFits b n
  let f (i : Fin (halfEdges b n)) : Fin (edges n) := ⟨halfStart b n + i.val,by omega⟩
  refine sum_bij (fun i _ => f i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_ballBonds]
    have h := i.isLt
    change _ ≤ halfStart b n + i.val + _ ∧ halfStart b n + i.val + 1 ≤ _
    cases b <;> simp [halfStart,halfEdges,endSite,edges] at h ⊢ <;> omega
  · intro i _ j _ h
    have he : halfStart b n + i.val = halfStart b n + j.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel he)
  · intro j hj
    rw [mem_ballBonds] at hj
    have h : halfStart b n ≤ j.val ∧ j.val - halfStart b n < halfEdges b n := by
      have h := j.isLt
      cases b <;> simp [halfStart,halfEdges,endSite,edges] at hj h ⊢ <;> omega
    exact ⟨⟨_,h.2⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le h.1)⟩
  · intro i _
    have he {m : ℕ} (j : Fin m) :
        η.bondF 0 (m+1) j.val = padL d 0 (m+1) j.val 2 η.h := by
      simpa only [zero_add] using Gate.bondF_eq_padL η 0 (L:=m+1) (o:=j.val) (by omega)
    rw [he,he,pad_nested hf (by omega)]

lemma padHalf_patch (η : Bond d) (b : Bool) (n : ℕ) :
    padHalf b n (free η α _) =
      siteHom α _ (nearH η (endSite b (edges n)) (halfEdges b n)) := by
  rw [padHalf_free,halfBonds]

lemma splitFree_eq (η : Bond d) (b : Bool) (n : ℕ) :
    splitFree η α n = padHalf b n (free η α _) + padHalf (!b) n (free η α _) := by
  cases b
  · rfl
  · exact add_comm _ _

omit [NeZero d] in
lemma weight_joint_split {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hc : Commute X Y) (t : ℝ) :
    weight (X+Y) t = weight X t * weight Y t := by
  rw [weight,weight,weight,neg_add,smul_add]
  exact Matrix.exp_add_of_commute _ _ ((hc.neg_left.neg_right.smul_left t).smul_right t)

omit [NeZero d] in
lemma relative_joint_split {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (hx : Commute X Z) (hy : Commute Y Z) (t : ℝ) :
    relative (X+Z) (X+Z+Y) t = relative X (X+Y) t := by
  rw [relative,relative,weight_joint_split hx,add_right_comm X Z Y,add_comm (X+Y) Z,
    weight_joint_split (hx.add_left hy).symm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (weight Z _),weight_neg_mul,Matrix.one_mul]

lemma relative_half (η : Bond d) (b : Bool) (n : ℕ) (Y : Joint α d (halfEdges b n+1))
    (β : ℝ) :
    relative (splitFree η α n) (splitFree η α n + padHalf b n Y) β =
      ratio η (endSite b (edges n)) 0 (padHalf b n Y) (-β) (halfEdges b n) := by
  rw [splitFree_eq η b,relative_joint_split (padHalf_other _ _ _ _) (padHalf_other _ _ _ _),
    padHalf_patch,relative,ratio,patch,patch,add_zero,neg_neg]

lemma Half.half_patch (b : Bool) (n : ℕ) {Y : Joint α d (edges n+1)}
    (h : OnSite (endSite b (edges n)) Y) (η : Bond d) (β : ℝ) :
    Half b (n+2) (ratio η (endSite b (edges n)) 0 Y (-β) (halfEdges b n)) := by
  intro j hj u v
  have he : halfEdges b n < (offset (endSite b (edges n)) j).natAbs := by
    cases b <;> simp [halfEdges,offset,endSite,edges] at hj ⊢ <;> omega
  exact ((commute_weight _ (-β) (patch_away η (zero_onSite _) he u v)).mul_left
    (commute_weight _ (- -β) (patch_away η h he u v))).eq

end Auxiliary
end Kpz.ThermalTransport
