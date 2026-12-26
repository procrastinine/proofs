import Kpz.ThermalCorrected.StripExcess
import Kpz.ThermalCorrected.StripResponse
import Kpz.ThermalCorrected.CoreBounds

/-!
# Expansion of a pair around the cells of the current

We fix the four cells around a current and expand the sweep on both sides
of them. The right expansion ends at the free response of the measured
operator, and the left expansion ends at the weight of a selected cut.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b i j k l e o s m y z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Z η β)} {P J : Obs d n} {G : Joint (SymIdx 2 s) d n}
  {Φ Ψ : AddMonoid.End (Joint (SymIdx 2 s) d n)} {Z : Joint (SymIdx 2 s) d n}

lemma cell_widths (hm : e ≤ m+1) (l : List (Cell m)) : ∀ i ∈ l.map Cell.size, e ≤ i := by
  intro i hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact hm.trans (Cell.lower x)

/-- A string of connected cells behind a row from y to z. -/
def tailOp (W : Steps (Joint (SymIdx 2 s) d n)) (e y z : ℕ) (l : List (Cell m)) :
    Joint (SymIdx 2 s) d n :=
  CellWord.component W e y z (l.map Cell.size) (axis (spin s) _)

lemma tailOp_eq (y z : ℕ) (l : List (Cell m)) :
    tailOp W e y z l = turn (row W y z)⁻¹
      (linked (rotate _) (cells W e z (l.map Cell.size)) (axis (spin s) _)) := by
  rw [tailOp,CellWord.component,after_apply]

lemma axis_misses (Q : Fin n → Prop) : Misses Q (axis (spin s) (Cfg d n)) := by
  rw [axis_eq]
  exact Misses.aux _

/-- A map followed by multiplication with a fixed matrix. -/
def after (G : Joint (SymIdx 2 s) d n) (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) :
    AddMonoid.End (Joint (SymIdx 2 s) d n) :=
  let L : AddMonoid.End (Joint (SymIdx 2 s) d n) := AddMonoidHom.mulLeft G
  L * Φ

omit [NeZero d] in
lemma after_mul (G : Joint (SymIdx 2 s) d n) (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n))
    (Z : Joint (SymIdx 2 s) d n) : after G Φ Z = G * Φ Z := rfl

omit [NeZero d] in
lemma after_norm {v : ℝ} (hΦ : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖) (Z : Joint (SymIdx 2 s) d n) :
    ‖after G Φ Z‖ ≤ ‖G‖*v*‖Z‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hΦ Z) (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm)

namespace Strip
variable (H : Strip W S e ε)
include H

lemma linked_later {t : List ℕ} (ht : ∀ i ∈ t, e ≤ i) (hk : a+e ≤ k) (hz : Later a Z) :
    Later a (linked (rotate _) (cells W e k t) Z) := by
  induction t generalizing k with
  | nil => exact hz
  | cons i t ih =>
    have hr : Later a (linked (rotate _) (cells W e (k+i) t) Z) :=
      ih (fun i hi => ht i (by simp [hi])) (by omega)
    have h₁ : Later a (turn (row W k (k+i))⁻¹
        (linked (rotate _) (cells W e (k+i) t) Z)) :=
      Misses.turn ((H.support k (k+i) (by omega)).mono (by omega)).inverse hr
    have h₂ := Misses.turn ((H.edge_support (k:=k) (by omega)).mono
      (Q:=fun x => x.val < a) (by omega)) h₁
    rw [cells,linked_step]
    exact h₂.sub h₁

lemma tail_later (hm : e ≤ m+1) (l : List (Cell m)) (hz : y+e ≤ z) :
    Later y (tailOp W e y z l) := by
  rw [tailOp_eq]
  exact Misses.turn ((H.support y z (by omega)).mono (by omega)).inverse
    (H.linked_later (cell_widths hm l) hz (axis_misses _))

lemma tail_norm (hε : 0 ≤ ε) (hm : e ≤ m+1) {l : List (Cell m)} (hz : e ≤ z)
    (hn : z+Cell.total l ≤ n) :
    ‖tailOp W e y z l‖ ≤ (2*ε)^l.length*‖axis (spin s) (Cfg d n)‖ := by
  rw [tailOp_eq,turn_norm]
  have h := H.linked_norm hε hz (cell_widths hm l) (show z+(l.map Cell.size).sum ≤ n from hn)
    (axis (spin s) _)
  rwa [List.length_map] at h

/-- The map that the right expansion applies after crossing the first cells. -/
def _root_.Kpz.ThermalTransport.FiniteRow.SpinMoment.through
    (W : Steps (Joint (SymIdx 2 s) d n)) (e y z : ℕ)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : AddMonoid.End (Joint (SymIdx 2 s) d n) :=
  Φ * (turn (row W 0 y)⁻¹ * (turn (edge W e y) * turn (row W y z)⁻¹))

lemma through_passes (hy : e ≤ y) (hz : y+e ≤ z) (hΦ : ∀ a, z ≤ a → Passes a Φ) :
    ∀ a, z ≤ a → Passes a (through W e y z Φ) := fun a ha =>
  (hΦ a ha).mul ((H.row_passes (Nat.zero_le _) (by omega)).mul
    ((H.edge_passes hy (by omega)).mul (H.row_passes (by omega) ha)))

omit [NeZero d] H in
lemma through_norm {v : ℝ} (hΦ : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖) (Z : Joint (SymIdx 2 s) d n) :
    ‖through W e y z Φ Z‖ ≤ v*‖Z‖ := by
  rw [through,after_apply,after_apply,after_apply]
  refine (hΦ _).trans_eq ?_
  rw [turn_norm,turn_norm,turn_norm]

lemma seen_through (hy : e ≤ y) (hz : y+e ≤ z) (hj : z+e ≤ j) :
    Φ (seen W j F 0 2) = through W e y z Φ (turn (edge W e z) (seen W j F z 2)) := by
  rw [H.seen_step (F:=F) (j:=j) (a:=0) (b:=y) (by omega) (by omega) 2,
    H.seen_step (F:=F) (j:=j) (a:=y) (b:=z) hz hj 2,through,after_apply,after_apply,after_apply]

theorem core_term (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
    (hm : e ≤ m+1) (he : e ≤ o) (ho : 0 < o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hy : o ≤ y) {t : List (Cell m)} (hz : z = y+Cell.total t) (hyz : y+e ≤ z)
    (hj : z+e ≤ j) (hn : j ≤ n)
    (hΦ : ∀ y' ≤ y, Follows y' Φ) (hΦ' : ∀ a, z ≤ a → Passes a Φ) :
    ntr (siteHom _ _ (selected η β Θ m n 0 y *
        (stringAt η β n y t * free η β Θ n z (n-z))) * (G * Φ (seen W j F 0 2))) =
      ∑ r ∈ Cell.strings m (j-e-z), Renewal.weight (Cell.prob (law η β Θ)) r •
        (answer η β Θ W j F (z+Cell.total r) *
          (closedLeft Θ W e o m G (stringAt η β n y (t++r)) Φ y (tailOp W e y z r) +
            openLeft Θ W e o m G (stringAt η β n y (t++r)) Φ y (tailOp W e y z r))) +
      openRight Θ W j e m F (selected η β Θ m n 0 y * stringAt η β n y t)
        (through W e y z (after G Φ)) z := by
  have hw := string_weighted (η:=η) (β:=β) (n:=n) (a:=y) (l:=t) (by omega)
  have hE : Before y (selected η β Θ m n 0 y) := by
    have h := (selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)).right
    rwa [Nat.zero_add] at h
  have hP : Before z (selected η β Θ m n 0 y * stringAt η β n y t) := by
    rw [← hz] at hw
    exact (hE.weaken (by omega)).mul hw.right
  have hΨ (a : ℕ) (ha : z ≤ a) : Passes a (after G Φ) :=
    (Passes.left (hG.mono fun _ h => by omega)).mul (hΦ' a ha)
  rw [← after_mul,← Matrix.mul_assoc (selected _ _ _ _ _ _ _),
    H.seen_through (Φ:=after G Φ) (y:=y) (z:=z) (by omega) hyz hj,
    H.expand_right Θ hc hs hF hm (by omega) hj hn hP (H.through_passes (by omega) hyz hΨ),
    closedRight]
  refine congrArg (· + _) (Finset.sum_congr rfl fun r hr => ?_)
  have hr' := Cell.mem_strings.mp hr
  have ht := string_weighted (η:=η) (β:=β) (n:=n) (a:=y) (l:=t++r) (by
    rw [Cell.total_append]; omega)
  have hx := H.expand_left Θ (P:=stringAt η β n y (t++r)) (Z:=tailOp W e y z r) hc hm he ho
    hG hGS hy (by omega) ht.left (H.tail_later hm r hyz) hΦ
  rw [← hx,through,after_apply,after_apply,after_apply,← tailOp_eq,after_mul]
  have hs' : selected η β Θ m n 0 y * stringAt η β n y t * stringAt η β n z r =
      selected η β Θ m n 0 y * stringAt η β n y (t++r) := by
    rw [stringAt,stringAt,stringAt,along_append,hz,Matrix.mul_assoc _ (along _ _ t)]
  rw [hs']

omit H in
lemma answer_bound (hs : 0 < s) (ha : a ≤ n) :
    ‖answer η β Θ W j F a‖ ≤ ((law η β Θ).c+(law η β Θ).K)*(6/s*‖F 2‖) := by
  have h := free_weighted (n:=n) (a:=a) (k:=n-a) η β Θ (by omega)
  rw [show a+(n-a) = n by omega] at h
  have hb := h.joint (auxHom _ _ (reading s) * seen W j F a 2)
  rw [answer,scalar_reading]
  refine hb.trans (mul_le_mul ((law η β Θ).upper _) ?_ (norm_nonneg _)
    (add_nonneg (law η β Θ).cpos.le (law η β Θ).bound))
  refine (norm_mul_le _ _).trans ?_
  rw [seen_norm]
  exact mul_le_mul_of_nonneg_right ((Pair.norm_aux _).trans (reading_norm hs)) (norm_nonneg _)

/-- The closed terms in the expansion around fixed cells. -/
def _root_.Kpz.ThermalTransport.FiniteRow.SpinMoment.coreMain (Θ : Scale (Block.Z η β))
    (W : Steps (Joint (SymIdx 2 s) d n)) (j e o m : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (G : Joint (SymIdx 2 s) d n)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) (y : ℕ) (t : List (Cell m)) : ℂ :=
  ∑ r ∈ Cell.strings m (j-e-(y+Cell.total t)), Renewal.weight (Cell.prob (law η β Θ)) r •
    (answer η β Θ W j F (y+Cell.total t+Cell.total r) *
      closedLeft Θ W e o m G (stringAt η β n y (t++r)) Φ y (tailOp W e y (y+Cell.total t) r))

theorem core_error (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
    (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q)
    (hm : e ≤ m+1) (he : e ≤ o) (ho : 0 < o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hy : o ≤ y) {t : List (Cell m)} (hyz : e ≤ Cell.total t)
    (hj : y+Cell.total t+e ≤ j) (hn : j ≤ n)
    (hΦ : ∀ y' ≤ y, Follows y' Φ) (hΦ' : ∀ a, y+Cell.total t ≤ a → Passes a Φ)
    {v A f : ℝ} (hv : 0 ≤ v) (hΦn : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖)
    (hA : ∀ a ≤ n, ‖answer η β Θ W j F a‖ ≤ A)
    (hT : 2*ε*‖axis (spin s) (Cfg d n)‖ ≤ f) (hf : 2*ε*‖F 2‖ ≤ f) :
    ‖ntr (siteHom _ _ (selected η β Θ m n 0 y *
        (stringAt η β n y t * free η β Θ n (y+Cell.total t) (n-(y+Cell.total t)))) *
          (G * Φ (seen W j F 0 2))) - coreMain Θ W j e o m F G Φ y t‖ ≤
      ‖G‖*v*f*R.excess*R.stringMass*(A*R.stringMass*Real.exp (-(R.c*(y-o:ℕ))) +
        ((law η β Θ).c+(law η β Θ).K)*Real.exp (-(R.c*(j-e-(y+Cell.total t):ℕ)))) := by
  obtain ⟨z,hz⟩ : ∃ z, z = y+Cell.total t := ⟨_,rfl⟩
  have hE := R.excess_nonneg
  have hM := R.stringMass_nonneg
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hA₀ := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hf₀ : 0 ≤ f := le_trans (by positivity) hf
  have h := H.core_term (Θ:=Θ) hc hs hF hm he ho hG hGS hy hz (by omega) (by omega) hn hΦ
    (by rwa [hz])
  rw [coreMain,← hz,h]
  simp only [mul_add,smul_add,Finset.sum_add_distrib]
  rw [add_assoc,add_sub_cancel_left]
  have hw := string_weighted (η:=η) (β:=β) (n:=n) (a:=y) (l:=t) (by omega)
  have hE' : Weighted 0 y (Cell.cutMass (law η β Θ) m y) (selected η β Θ m n 0 y) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
    rwa [Nat.zero_add] at h
  have h₁ : ‖∑ r ∈ Cell.strings m (j-e-z), Renewal.weight (Cell.prob (law η β Θ)) r •
      (answer η β Θ W j F (z+Cell.total r) *
        openLeft Θ W e o m G (stringAt η β n y (t++r)) Φ y (tailOp W e y z r))‖ ≤
      ‖G‖*v*f*R.excess*R.stringMass*(A*R.stringMass*Real.exp (-(R.c*(y-o:ℕ)))) := by
    have hr : ∀ r ∈ Cell.strings m (j-e-z), ‖Renewal.weight (Cell.prob (law η β Θ)) r •
        (answer η β Θ W j F (z+Cell.total r) *
          openLeft Θ W e o m G (stringAt η β n y (t++r)) Φ y (tailOp W e y z r))‖ ≤
        A*(‖G‖*v*f*R.excess*R.stringMass*Real.exp (-(R.c*(y-o:ℕ)))) *
          (Renewal.weight (Cell.prob (law η β Θ)) r * R.q^r.length *
            Real.exp (R.c*Cell.total r)) := by
      intro r hr
      have hr' := Cell.mem_strings.mp hr
      have hp : 0 ≤ Renewal.weight (Cell.prob (law η β Θ)) r :=
        weight_nonneg (fun i => (Cell.positive _ i).le) r
      have hx : (1:ℝ) ≤ Real.exp (R.c*Cell.total r) :=
        Real.one_le_exp (mul_nonneg R.tilt.le (Nat.cast_nonneg _))
      have ht := string_weighted (η:=η) (β:=β) (n:=n) (a:=y) (l:=t++r) (by
        rw [Cell.total_append]; omega)
      have ho := H.open_left (Θ:=Θ) (G:=G) (Φ:=Φ) (Z:=tailOp W e y z r) R hε hq hm he hy
        (by omega) (ht.widen le_rfl (by rw [Cell.total_append]; omega)) hv hΦn
      have hn' := H.tail_norm (y:=y) (z:=z) (l:=r) hε hm (by omega) (by omega)
      have hz' : 2*ε*‖tailOp W e y z r‖ ≤ f*R.q^r.length := by
        calc
          _ ≤ 2*ε*((2*ε)^r.length*‖axis (spin s) (Cfg d n)‖) := by gcongr
          _ = (2*ε*‖axis (spin s) (Cfg d n)‖)*(2*ε)^r.length := by ring
          _ ≤ _ := by gcongr
      rw [norm_smul,Real.norm_of_nonneg hp,norm_mul]
      calc
        _ ≤ Renewal.weight (Cell.prob (law η β Θ)) r * (A*(1*‖G‖*v*(f*R.q^r.length)*
            R.excess*R.stringMass*Real.exp (-(R.c*(y-o:ℕ))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hA _ (by omega)) (ho.trans ?_)
            (norm_nonneg _) hA₀) hp
          gcongr
        _ = A*(‖G‖*v*f*R.excess*R.stringMass*Real.exp (-(R.c*(y-o:ℕ)))) *
          (Renewal.weight (Cell.prob (law η β Θ)) r * R.q^r.length) := by ring
        _ ≤ _ := by
          rw [← mul_assoc _ _ (Real.exp (R.c*Cell.total r))]
          have hq := R.pos
          exact le_mul_of_one_le_right (by positivity) hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hr).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (R.string_sum _) (by positivity)).trans_eq (by ring)
  have hB := hE'.mul hw (Nat.zero_le _) (Nat.le_add_right _ _)
  rw [← hz] at hB
  have h₂ := H.open_right (F:=F) R hε hq hm (z:=z) (by omega) (by omega) hn hB
    (mul_nonneg (norm_nonneg G) hv) (through_norm (W:=W) (e:=e) (y:=y) (z:=z) (after_norm hΦn))
  refine (norm_add_le _ _).trans ((add_le_add h₁ (h₂.trans (?_ : _ ≤
    ‖G‖*v*f*R.excess*R.stringMass*(((law η β Θ).c+(law η β Θ).K)*
      Real.exp (-(R.c*(j-e-z:ℕ))))))).trans_eq (by ring))
  have hu := (Cell.cutMass_le (law η β Θ) m y).trans ((law η β Θ).upper y)
  have hu₀ := hE'.nonneg_mass
  calc
    _ ≤ (((law η β Θ).c+(law η β Θ).K)*1)*(‖G‖*v)*f*R.excess*R.stringMass*
        Real.exp (-(R.c*(j-e-z:ℕ))) := by gcongr
    _ = _ := by ring

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
