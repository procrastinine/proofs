import Kpz.ThermalCorrected.ClosedEdge
import Kpz.ThermalCorrected.CellExpansion
import Kpz.ThermalCorrected.ConnectedScalar
import Kpz.ThermalCorrected.IntervalTail

/-!
# A sweep through one finite chain

These are the properties of a sweep used in its expansion over cells. Its
steps have bounded memory. A row over an interval acts only there and on the
register, and it preserves their common spin. An edge between two
sufficiently long intervals is close to the identity.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e s : ℕ} [NeZero d] {ε : ℝ}

/-- The total spin of the sites from l up to k. -/
def spinOn (S : Cartesian (One d)) (n l k : ℕ) : Cartesian (Obs d n) :=
  fun i => ∑ x ∈ Finset.Ico l k, if h : x < n then loc ⟨x,h⟩ (S i) else 0

variable {S : Cartesian (One d)}

omit [NeZero d] in
lemma spinOn_avoid (l k : ℕ) (i : Fin 3) :
    Avoid (fun x : Fin n => x.val < l ∨ k ≤ x.val) (spinOn S n l k i) := by
  refine Avoid.sum _ _ fun y hy => ?_
  have h := Finset.mem_Ico.mp hy
  split
  · intro x hx p q
    rw [siteMU_E]
    refine loc_comm ?_ _ _
    intro he
    have : y = x.val := congrArg Fin.val he
    omega
  · exact Avoid.zero

omit [NeZero d] in
lemma spinOn_split (h : l ≤ k) (h' : k ≤ a) (i : Fin 3) :
    spinOn S n l a i = spinOn S n l k i + spinOn S n k a i :=
  (Finset.sum_Ico_consecutive _ h h').symm

/-- The common spin of the register and the sites from l up to k. -/
abbrev totalSpin (S : Cartesian (One d)) (n s l k : ℕ) :
    Cartesian (Joint (SymIdx 2 s) d n) :=
  jointAux (Cfg d n) s + jointQ s (spinOn S n l k)

structure Strip (W : Steps (Joint (SymIdx 2 s) d n)) (S : Cartesian (One d))
    (e : ℕ) (ε : ℝ) : Prop where
  memory : Window.Local W e
  support : ∀ l k, l ≤ k → Misses (fun x => x.val < l ∨ k ≤ x.val)
    (row W l k : Joint (SymIdx 2 s) d n)
  total : ∀ l k, l ≤ k → k ≤ n → ∀ i,
    Commute (row W l k : Joint (SymIdx 2 s) d n) (totalSpin S n s l k i)
  near : ∀ k, e ≤ k → k+e ≤ n →
    ‖(edge W e k : Joint (SymIdx 2 s) d n) - 1‖ ≤ ε

abbrev turn (V : unitary (Joint (SymIdx 2 s) d n)) :=
  rotate (Joint (SymIdx 2 s) d n) V

section Support
variable {P Q : Fin n → Prop} {V : unitary (Joint (SymIdx 2 s) d n)}
  {Z : Joint (SymIdx 2 s) d n}
omit [NeZero d]

lemma Misses.inverse (h : Misses P (V : Joint (SymIdx 2 s) d n)) :
    Misses P ((V⁻¹ : unitary _) : Joint (SymIdx 2 s) d n) := h.adjoint

lemma Misses.comp {U : unitary (Joint (SymIdx 2 s) d n)}
    (h : Misses P (V : Joint (SymIdx 2 s) d n)) (h' : Misses P (U : Joint (SymIdx 2 s) d n)) :
    Misses P ((V*U : unitary _) : Joint (SymIdx 2 s) d n) := h.mul h'

lemma Misses.turn (h : Misses P (V : Joint (SymIdx 2 s) d n)) (hz : Misses P Z) :
    Misses P (turn V Z) := (h.mul hz).mul h.inverse

lemma turn_norm (V : unitary (Joint (SymIdx 2 s) d n)) (Z : Joint (SymIdx 2 s) d n) :
    ‖turn V Z‖ = ‖Z‖ := norm_conjugate V Z

end Support

namespace Strip

variable {W : Steps (Joint (SymIdx 2 s) d n)} (H : Strip W S e ε)
include H

lemma edge_support (he : e ≤ k) :
    Misses (fun x => x.val < k-e ∨ k+e ≤ x.val)
      (edge W e k : Joint (SymIdx 2 s) d n) := by
  have h₁ := (H.support k (k+e) (by omega)).mono (Q:=fun x => x.val < k-e ∨ k+e ≤ x.val)
    (by omega)
  have h₂ := H.support (k-e) (k+e) (by omega)
  have h₃ := (H.support (k-e) k (by omega)).mono (Q:=fun x => x.val < k-e ∨ k+e ≤ x.val)
    (by omega)
  exact ((h₁.inverse.comp h₂).comp h₃.inverse).inverse

lemma row_passes (hl : l ≤ k) (ha : k ≤ a) : Passes a (turn (row W l k)⁻¹) :=
  Passes.rotate (((H.support l k hl).mono fun _ h => .inr (ha.trans h)).inverse)

lemma edge_passes (he : e ≤ k) (ha : k+e ≤ a) : Passes a (turn (edge W e k)) :=
  Passes.rotate ((H.edge_support he).mono fun _ h => .inr (ha.trans h))

lemma linked_passes (he : e ≤ k) {t : List ℕ} (ht : ∀ i ∈ t, e ≤ i) (ha : k+t.sum ≤ a) :
    Passes a (linked (rotate _) (cells W e k t)) := by
  induction t generalizing k with
  | nil => exact Passes.one
  | cons i t ih =>
    have hi := ht i (by simp)
    rw [List.sum_cons] at ha
    have h₁ : Passes a (turn (edge W e k)) := H.edge_passes he (by omega)
    have h₂ : Passes a (turn (row W k (k+i))⁻¹) := H.row_passes (by omega) (by omega)
    exact ((h₁.sub Passes.one).mul h₂).mul
      (ih (by omega) (fun i hi => ht i (by simp [hi])) (by omega))

lemma linked_norm (hε : 0 ≤ ε) (he : e ≤ k) {t : List ℕ} (ht : ∀ i ∈ t, e ≤ i)
    (ha : k+t.sum ≤ n) (Z : Joint (SymIdx 2 s) d n) :
    ‖linked (rotate _) (cells W e k t) Z‖ ≤
      (2*ε)^t.length * ‖Z‖ :=
  real_bound hε t (fun i hi hi' => H.near i (he.trans hi) (hi'.trans ha)) ht Z

lemma edge_norm (hk : e ≤ k) (hk' : k+e ≤ n) (Z : Joint (SymIdx 2 s) d n) :
    ‖(turn (edge W e k) - 1) Z‖ ≤ 2*ε*‖Z‖ := by
  have h := difference_bound (unitary (Joint (SymIdx 2 s) d n)).subtype (edge W e k) Z
  simp only [Submonoid.subtype_apply,CStarRing.norm_coe_unitary,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H.near k hk hk') (by norm_num)) (norm_nonneg _))

/-- A longer row preserves the common spin of every larger interval. -/
lemma extended (hl : a ≤ l) (hk : l ≤ k) (hb : k ≤ b) (hn : k ≤ n) (i : Fin 3) :
    Commute (row W l k : Joint (SymIdx 2 s) d n) (totalSpin S n s a b i) := by
  have he : totalSpin S n s a b i = totalSpin S n s l k i +
      siteHom _ _ (spinOn S n a l i) + siteHom _ _ (spinOn S n k b i) := by
    simp only [totalSpin,Pi.add_apply,jointQ,Function.comp_apply]
    rw [spinOn_split (hl.trans hk) hb,spinOn_split hl hk,map_add,map_add]
    abel
  rw [he]
  have hs := H.support l k hk
  refine ((H.total l k hk hn i).add_right ?_).add_right ?_
  · exact commute_later (a:=l) (hs.mono fun _ h => .inl h)
      ((spinOn_avoid a l i).mono fun _ h => .inr h)
  · exact commute_past (a:=k) (hs.mono fun _ h => .inr h)
      ((spinOn_avoid k b i).mono fun _ h => .inl h)

lemma edge_total (ha : a+e ≤ k) (hb : k+e ≤ b) (hn : k+e ≤ n) (i : Fin 3) :
    Commute (edge W e k : Joint (SymIdx 2 s) d n) (totalSpin S n s a b i) := by
  have h₁ := H.extended (a:=a) (l:=k) (k:=k+e) (b:=b) (by omega) (by omega) hb hn i
  have h₂ := H.extended (a:=a) (l:=k-e) (k:=k+e) (b:=b) (by omega) (by omega) hb hn i
  have h₃ := H.extended (a:=a) (l:=k-e) (k:=k) (b:=b) (by omega) (by omega) (by omega)
    (by omega) i
  exact inverse_commute (((inverse_commute h₁).mul_left h₂).mul_left (inverse_commute h₃))

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
