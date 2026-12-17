import Kpz.ThermalRegister.CutPhysical

/-!
# Removing a single register while retaining all spectators

Regrouping the register factors allows an ordinary partial trace over
the first one. The partial trace preserves the support of a test on
either half of the physical chain.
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

def regroup : Joint (α × γ) d n ≃ₐ[ℂ] Matrix (α × (γ × Cfg d n)) (α × (γ × Cfg d n)) ℂ :=
  reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α γ (Cfg d n))

lemma regroup_second (A : Joint γ d n) :
    regroup (eB2 α A) = siteHom α _ A := by
  ext ⟨a,b,x⟩ ⟨u,v,y⟩
  change eB2 α A ((a,b),x) ((u,v),y) = _
  rw [eB2_apply,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]

def dropFirst (X : Joint (α × γ) d n) : Joint γ d n := ptrA (regroup X)

lemma dropFirst_norm [Nonempty α] [Nonempty γ] [NeZero d] (X : Joint (α × γ) d n) :
    ‖dropFirst X‖ ≤ ‖X‖ := (norm_ptrA _).trans_eq (Cells.reindex_norm _ _)

lemma dropFirst_right (X : Joint (α × γ) d n) (A : Joint γ d n) :
    dropFirst (X * eB2 α A) = dropFirst X * A := by
  rw [dropFirst,map_mul,regroup_second,ptrA_mul_siteHom,dropFirst]

lemma dropFirst_left (X : Joint (α × γ) d n) (A : Joint γ d n) :
    dropFirst (eB2 α A * X) = A * dropFirst X := by
  rw [dropFirst,map_mul,regroup_second,ptrA_siteHom_mul,dropFirst]

lemma dropFirst_gibbs [NeZero d] [Nonempty α] [Nonempty γ]
    (H : Joint γ d n) (β : ℝ) (X : Joint (α × γ) d n) :
    gibbs (eB2 α H) β X = gibbs H β (dropFirst X) := by
  have he := gibbs_hom regroup.toAlgHom (eB2 α H) X β
  change gibbs (regroup (eB2 α H)) β (regroup X) = _ at he
  rw [regroup_second,gibbs_joint] at he
  exact he.symm

def Half (b : Bool) (k : ℕ) (X : Joint α d n) : Prop :=
  ∀ j, (if b then j.val < k else k ≤ j.val) → (SU α j).Comm X

variable {b : Bool} {X Y : Joint α d (n+1)}

lemma Half.star (h : Half b k X) : Half b k Xᴴ :=
  fun j hj => adjoint_site (h j hj)

lemma Half.mul (hx : Half b k X) (hy : Half b k Y) : Half b k (X*Y) :=
  fun j hj => (SU α j).comm_mul (hx j hj) (hy j hj)

lemma Half.smul (h : Half b k X) (c : ℂ) : Half b k (c • X) :=
  fun j hj => (SU α j).comm_smul c (h j hj)

lemma Half.turn (h : Half b k X) (hu : Half b k Y) : Half b k (turnBy Y X) :=
  fun j hj => site_turn (h j hj) (hu j hj)

lemma Half.first (h : Half b k X) (γ : Type) [Fintype γ] [DecidableEq γ] :
    Half b k (eA2 γ X) := fun j hj => site_first (h j hj)

lemma Half.second (h : Half b k X) (γ : Type) [Fintype γ] [DecidableEq γ] :
    Half b k (eB2 γ X) := fun j hj => site_second (h j hj)

lemma Half.drop {D : Joint (α × γ) d (n+1)} (h : Half b k D) :
    Half b k (dropFirst D) := by
  intro j hj u v
  have he := congrArg dropFirst (h j hj u v)
  rw [SU_E,← eB2_site (α:=α) (β:=γ),dropFirst_left,dropFirst_right] at he
  exact he

variable [NeZero d]

lemma Half.patch {Y : Joint α d (edges n+1)} (h : OnSite (endSite b (edges n)) Y)
    (η : Bond d) (β : ℝ) :
    Half b (n+2) (ratio η (endSite b (edges n)) 0 Y (-β) n) := by
  intro j hj u v
  have he : n < (offset (endSite b (edges n)) j).natAbs := by
    cases b <;> simp [offset,endSite,edges] at hj ⊢ <;> omega
  exact ((commute_weight _ (-β) (patch_away η (zero_onSite _) he u v)).mul_left
    (commute_weight _ (- -β) (patch_away η h he u v))).eq

def outward (R : Gate α d) (b : Bool) (k : ℕ) : Joint α d n :=
  if b then tailRow R k else (R.Uk k)ᴴ

omit [NeZero d] in
lemma outward_unit (R : Gate α d) (b : Bool) (k : ℕ) :
    (outward R b k : Joint α d n)ᴴ * outward R b k = 1 := by
  cases b
  · exact head_unit R k
  · exact (tail_unit R k).1

lemma outward_half (R : Gate α d) (b : Bool) (k : ℕ) :
    Half b k (outward R b k : Joint α d (n+1)) := by
  intro j hj
  cases b
  · exact (R.comm_Uk_right k hj).2
  · exact (R.comm_Pk k hj _).1

omit [NeZero d] in
lemma outward_other (S : Gate γ d) (hk : k ≤ n+1) (h : Half b k X) :
    Commute (eB2 α (outward S (!b) k)) (eA2 γ X) := by
  cases b
  · change Commute (eB2 α (tailRow S k)) _
    unfold tailRow
    generalize n + 1 - k = l
    induction l with
    | zero => rw [Gate.Pk,map_one]; exact Commute.one_left _
    | succ l ih =>
      rw [Gate.Pk,map_mul]
      refine Commute.mul_left ?_ ih
      split
      · exact disjoint_second (h _ (Nat.le_add_right _ _)) (gate_onSite S _)
      · rw [map_one]; exact Commute.one_left _
  · have hc : Commute (eB2 α (S.Uk k)) (eA2 γ X) := gates_second S k hk
      (fun j hj => h j hj)
    change Commute (eB2 α (S.Uk k)ᴴ) _
    rw [eB2_conjTranspose]
    exact unitary_commute (right_unit (S.Uk_unitary k).1)
      (mul_eq_one_comm.mp (right_unit (S.Uk_unitary k).1)) hc

end Auxiliary
end Kpz.ThermalTransport
