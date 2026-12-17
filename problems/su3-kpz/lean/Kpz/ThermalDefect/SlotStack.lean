import Kpz.ThermalDefect.SlotTrace

/-!
# Restriction of a product of two rows

The factors can be grouped by their register or by their site. Only
factors which use disjoint physical and auxiliary spaces have to be
commuted. The restriction need be invariant on one side only.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}



open Kpz.Profile Kpz.Profile.Scatter
variable {ν σ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  {a s b m : ℕ}

open Kpz.ThermalState.Fusion

namespace Slots


omit [NeZero d] in
lemma two_rows (X : Fin n → Term ι d) (Y : Fin n → Term κ d) :
    orderedSlots (fun p => gA κ (X p) * gB ι (Y p)) =
      eA2 κ (orderedSlots X) * eB2 ι (orderedSlots Y) := by
  have hn := List.nodup_finRange n
  unfold orderedSlots
  generalize List.finRange n = l at hn ⊢
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.nodup_cons.mp hn
    have h : Commute (eB2 ι (thA p (Y p)))
        (eA2 κ ((l.map fun q => thA q (X q)).prod)) := by
      rw [map_list_prod]
      apply Commute.list_prod_right
      intro W hw
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact (comm_eA2_eB2 (show j ≠ p by rintro rfl; contradiction) _ _).symm
    rw [List.map_cons,List.prod_cons,ih hl]
    simp only [List.map_cons,List.prod_cons,map_mul,thA_gA,thA_gB]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (eB2 ι (thA p (Y p))),h.eq]
    simp only [Matrix.mul_assoc]

def Restricts (J : Matrix (Cfg d n) (Fin m) ℂ) (U : PairM ι (Cfg d n)) (X : Term ι m) : Prop :=
  U * ((1:Mat ι) ⊗ₖ J) = ((1:Mat ι) ⊗ₖ J) * X

variable {J : Matrix (Cfg d n) (Fin m) ℂ}
  {U : PairM ι (Cfg d n)} {W : PairM κ (Cfg d n)} {L M : Term ι m} {S : Term κ m}

omit [NeZero d] in
lemma Restricts.entry :
    Restricts J U L ↔ ∀ a b x y,
      ∑ p, U (a,x) (b,p) * J p y = ∑ q, J x q * L (a,q) (b,y) := by
  unfold Restricts
  constructor
  · intro he a b x y
    have h := congrFun (congrFun he (a,x)) (b,y)
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
      ite_mul,mul_ite] using h
  intro he
  ext ⟨a,x⟩ ⟨b,y⟩
  simpa [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    ite_mul,mul_ite] using he a b x y

omit [NeZero d] in
lemma Restricts.first (h : Restricts J U L) (κ : Type) [Fintype κ] [DecidableEq κ] :
    Restricts J (eA2 κ U) (gA κ L) := by
  rw [Restricts.entry]
  rintro ⟨a,b⟩ ⟨c,f⟩ x y
  by_cases hb : b = f
  · simpa [eA2_apply,gA_apply,hb] using Restricts.entry.mp h a c x y
  simp [eA2_apply,gA_apply,hb]

omit [NeZero d] in
lemma Restricts.second (h : Restricts J W S) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Restricts J (eB2 ι W) (gB ι S) := by
  rw [Restricts.entry]
  rintro ⟨a,b⟩ ⟨c,f⟩ x y
  by_cases ha : a = c
  · simpa [eB2_apply,gB_apply,ha] using Restricts.entry.mp h b f x y
  simp [eB2_apply,gB_apply,ha]

omit [NeZero d] in
lemma Restricts.pair (h : Restricts J U L) (g : Restricts J W S) :
    Restricts J (eA2 κ U * eB2 ι W) (gA κ L * gB ι S) := by
  have hf := h.first κ
  have hg := g.second ι
  unfold Restricts at hf hg ⊢
  rw [Matrix.mul_assoc,hg,← Matrix.mul_assoc,hf,Matrix.mul_assoc]

omit [NeZero d] in
lemma Restricts.physical {P : Matrix (Fin m) (Cfg d n) ℂ} (h : Restricts J U L) (hp : P*J=1) :
    physicalBlock P J U = L := by
  unfold Restricts at h
  rw [physicalBlock,Matrix.mul_assoc,h,← Matrix.mul_assoc,← mul_kronecker_mul,
    Matrix.one_mul,hp,one_kronecker_one,Matrix.one_mul]

end Slots
end Kpz.ThermalDefect
