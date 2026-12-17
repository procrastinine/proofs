import Kpz.ThermalCurrent.VertexLaurentTrain
import Kpz.ThermalCurrent.VertexLaurentCascade

/-!
# Sliding a crossing through independent earlier labels

There are two uses of the phase braid. One compares adjoining
registers at opposite ends. The other propagates a trial crossing with
a larger level through all the earlier registers.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


def Slot.Away (i : Slot T α) (A : List (Slot T α)) := ∀ j ∈ A, i.Apart j

def Independent (A B : List (Slot T α)) := ∀ i ∈ A, i.Away B

def Lower (A : List (Slot T α)) (t : ℕ) := ∀ i ∈ A, i.level < t

def Higher (A : List (Slot T α)) (s : ℕ) := ∀ i ∈ A, s < i.level

def AtLevel (A : List (Slot T α)) (s : ℕ) := ∀ i ∈ A, i.level = s

def Slot.Idle (i : Slot T α) (X : PairM α γ) :=
  ∀ Y, Commute (auxHom α γ (i.put Y)) X

lemma separated_iff : Separated (A ++ B) ↔ Separated A ∧ Separated B ∧ Independent A B :=
  List.pairwise_append

lemma Independent.symm (h : Independent A B) : Independent B A :=
  fun i hi j hj => (h j hj i hi).symm

lemma Slot.Away.append (ha : i.Away A) (hb : i.Away B) : i.Away (A++B) :=
  fun k hk => (List.mem_append.mp hk).elim (ha k) (hb k)

lemma Slot.Away.subset (ha : i.Away A) (h : B ⊆ A) : i.Away B :=
  fun k hk => ha k (h hk)

lemma Slot.Idle.site (i : Slot T α) (X : Mat γ) : i.Idle (siteHom α γ X) :=
  fun Y => Mixed.comm_pair (i.put Y) X

lemma Slot.Idle.mul {X Y : PairM α γ} (hx : i.Idle X) (hy : i.Idle Y) :
    i.Idle (X*Y) := fun z => (hx z).mul_right (hy z)

lemma Slot.Idle.aux {X : Mat α} (hx : i.Orthogonal X) :
    i.Idle (auxHom α γ X) := fun z => (hx z).map _

lemma Slot.Idle.adj {X : PairM α γ} (hx : i.Idle X) : i.Idle Xᴴ := by
  intro Y
  have he := congrArg Matrix.conjTranspose (hx Yᴴ).symm.eq
  rwa [conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,← star_adj,
    conjTranspose_conjTranspose] at he

lemma Slot.Idle.turn {X Y : PairM α γ} (hx : i.Idle X) (hy : i.Idle Y) :
    i.Idle (turnBy X Y) := (hx.mul hy).mul hx.adj

namespace Network

variable (W : Network T)

lemma incoming_commute (hi : i.Away A) (hij : i.Apart j) :
    i.Orthogonal (W.incoming A j) := by
  intro X
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact W.link_comm (hi a ha) hij X

lemma outgoing_commute (hi : i.Away A) (hij : i.Apart j) :
    i.Orthogonal (W.outgoing j A) := by
  intro X
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact W.link_comm hij (hi a (List.mem_reverse.mp ha)) X

lemma rows_idle (m : ℕ) (hi : i.Away A) : i.Idle (W.rows m A) := by
  intro X
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (W.sweep_commute m (i:=a) (X:=i.put X) (fun Y => (hi a ha X Y).symm)).symm

lemma future_idle (t : ℕ) (hi : i.Away A) : i.Idle (W.future t A) := by
  intro X
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (W.wire_commute t (i:=a) (X:=i.put X) (fun Y => (hi a ha X Y).symm)).symm

lemma between (hA : Separated A) (hi : i.Away A) (hj : j.Away A) (hij : i.Apart j)
    (hl : Higher A i.level) (hu : Lower A j.level) :
    Phase (W.outgoing i A * W.link i j * W.incoming A j)
      (W.incoming A j * W.link i j * W.outgoing i A) := by
  apply Phase.corner (fun a => W.link i a) (fun a => W.link a j) (W.link i j) hA
  · intro a ha
    exact W.braid (hi a ha) hij (hj a ha).symm (hl a ha) (hu a ha)
  intro a ha b hb hab
  exact ⟨W.links_commute (hi a ha) hij hab.symm (hj b hb).symm,
    W.links_commute (hi b hb) hij hab (hj a ha).symm⟩

lemma through (hA : Separated A) (hi : i.Away A) (hl : Lower A i.level)
    (ht : i.level < t) :
    Phase (auxHom α _ (W.incoming A i) * W.future t A * W.wire t i)
      (W.wire t i * W.future t A * auxHom α _ (W.incoming A i)) := by
  rw [incoming,map_list_prod,List.map_map]
  apply Phase.parallel (fun a => auxHom α _ (W.link a i)) (W.wire t) (W.wire t i) hA
  · intro a ha
    exact W.wire_braid t (hi a ha).symm (hl a ha) ht
  intro a ha b hb hab
  exact ⟨(W.wire_commute t (W.link_comm hab (hi a ha).symm)).symm,
    (W.wire_commute t (W.link_comm hab.symm (hi b hb).symm)).symm⟩

end Network
end Laurent
end Kpz.ThermalCurrent
