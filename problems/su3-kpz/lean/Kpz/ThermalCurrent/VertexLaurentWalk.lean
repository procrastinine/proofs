import Kpz.ThermalCurrent.VertexLaurentPartial

/-!
# A trial crossing against a list of earlier registers

For a sweep on the physical sites the extra register is a spectator
until the crossing. A disjoint earlier slot can be moved across that
crossing intact.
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

namespace Network

variable (W : Network T)


def row (m t : ℕ) := ((T.register t).gate (W.u*t)).Ug (r:=m)

def shift (m t : ℕ) (α : Type) [Fintype α] [DecidableEq α] :=
  (Mixed.right α (T.Carrier t) (Cfg d m) (W.row m t))ᴴ

def touch (m t : ℕ) (i : Slot T α) :=
  auxHom (α × T.Carrier t) (Cfg d m) (W.wire t i)

def contacts (m t : ℕ) (A : List (Slot T α)) :=
  auxHom (α × T.Carrier t) (Cfg d m) (W.future t A)

def walk (m t : ℕ) (A : List (Slot T α)) :=
  W.contacts m t A * W.shift m t α

abbrev raise (T : Ladder V h) (t : ℕ) (X : PairM α γ) :=
  Mixed.left α (T.Carrier t) γ X

lemma contacts_prod : W.contacts m t A = (A.map (W.touch m t)).prod := by
  rw [contacts,future,map_list_prod,List.map_map]
  rfl

lemma contacts_append : W.contacts m t (A++B) = W.contacts m t A * W.contacts m t B := by
  rw [contacts,future_append,map_mul]
  rfl

lemma contacts_cons : W.contacts m t (i::A) = W.touch m t i * W.contacts m t A := by
  rw [contacts_prod,contacts_prod,List.map_cons,List.prod_cons]

lemma contacts_single : W.contacts m t [i] = W.touch m t i := by
  rw [contacts_prod,List.map_singleton,List.prod_singleton]

lemma contacts_unit (m t : ℕ) (A : List (Slot T α)) : IsUnitary (W.contacts m t A) :=
  (W.future_unit t A).map (auxStar _ _)

lemma shift_unit (m t : ℕ) : IsUnitary (W.shift m t α) := by
  have hu : IsUnitary (W.row m t) := Gate.Ug_unitary _ |>.1
  exact (hu.map (extendStar _ (siteStar _ _))).adj

lemma touch_idle (t : ℕ) {X : PairM α (Cfg d m)} (hi : i.Idle X) :
    Commute (W.touch m t i) (raise T t X) := by
  apply Mixed.ext_entry
  intro a b
  rw [touch,entry_aux_mul,entry_mul_aux,raise,Mixed.left,entry_extend]
  apply W.wire_commute
  intro Z
  have he := congrArg (Mixed.entry a b) (hi Z).eq
  rw [entry_aux_mul,entry_mul_aux] at he
  exact he

lemma contacts_idle (t : ℕ) {X : PairM α (Cfg d m)} (hi : ∀ i ∈ A, i.Idle X) :
    Commute (W.contacts m t A) (raise T t X) := by
  rw [contacts_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact W.touch_idle _ (hi j hj)

lemma touch_sweep (t : ℕ) (m : ℕ) (hi : i.Apart j) :
    Commute (W.touch m t i) (raise T t (W.sweep m j)) := by
  apply W.touch_idle
  intro Y
  exact (W.sweep_commute m (i:=j) (X:=i.put Y) (fun Z => (hi Y Z).symm)).symm

lemma touch_disjoint (t : ℕ) (m : ℕ) (hi : i.Away A) :
    Commute (W.contacts m t A) (raise T t (W.sweep m i)) := by
  rw [contacts_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact W.touch_sweep t m (hi j hj).symm

lemma shift_aux (m t : ℕ) (Z : Mat α) :
    Commute (W.shift m t α) (raise T t (auxHom α _ Z)) := by
  rw [raise,Mixed.left,extend_auxHom]
  rw [shift,right_adj]
  exact extendStar_commutes (siteStar α (T.Carrier t)) (W.row m t)ᴴ (auxHom _ _ Z)
    (fun Y => (Mixed.comm_pair Z Y).symm)

lemma touch_pass (m t : ℕ) (i : Slot T α) :
    raise T t (W.sweep m i) * W.touch m t i * W.shift m t α =
      W.shift m t α * W.touch m t i * raise T t (W.sweep m i) := by
  let U := Mixed.right α (T.Carrier t) (Cfg d m) (W.row m t)
  let F := raise T t (W.sweep m i)
  let M := W.touch m t i
  have he : M * (F * U) = U * F * M := by
    have hs := W.pass m (last_apart i t)
    rw [W.link_last] at hs
    exact hs
  have hu : Uᴴ * U = 1 := by
    have hv := (W.shift_unit (α:=α) m t).right
    change Uᴴ * (Uᴴ)ᴴ = 1 at hv
    rwa [conjTranspose_conjTranspose] at hv
  have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  change F * M * Uᴴ = Uᴴ * M * F
  calc
    _ = Uᴴ * (U * F * M) * Uᴴ := by simp only [← mul_assoc,hu,one_mul]
    _ = Uᴴ * (M * (F * U)) * Uᴴ := by rw [he]
    _ = _ := by simp only [mul_assoc,hv,mul_one]

end Network
end Laurent
end Kpz.ThermalCurrent
