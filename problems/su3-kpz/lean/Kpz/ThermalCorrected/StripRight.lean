import Kpz.ThermalCorrected.StripProbe

/-!
# Expansion to the right of a cut

We expose the cells between a cut and the measured operator. Each string
of connected cells ends at a closed edge, behind which only the free
response of the measured operator remains. The configurations that reach
the measured operator are exponentially rare in its distance from the cut,
and each of them contains one small difference at an edge.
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

variable {d n a b j k l e s m z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}

lemma _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Weighted.joint {P : Obs d n} {w : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (h : Weighted a n w P) (Z : Joint α d n) :
    ‖ntr (siteHom _ _ P * Z)‖ ≤ w*‖Z‖ := by
  rw [site_average]
  exact (h.estimate _).trans (mul_le_mul_of_nonneg_left (norm_ptrA Z) h.nonneg_mass)

/-- The states of the cells of a string beginning at a. -/
def stringAt (η : Bond d) (β : ℝ) (n a : ℕ) (l : List (Cell m)) : Obs d n :=
  along (cellAt η β n) a l

variable {η : Bond d} {β : ℝ} (Θ : Scale (Z η β))

lemma string_weighted {l : List (Cell m)} (h : a + Cell.total l ≤ n) :
    Weighted a (a+Cell.total l) 1 (stringAt η β n a l) := by
  induction l generalizing a with
  | nil => exact Weighted.one
  | cons x l ih =>
    rw [Cell.total_cons,← Nat.add_assoc] at h ⊢
    have h₂ := (cellAt_weighted η β (x:=x) (by omega)).mul (ih h) (by omega) (by omega)
    rwa [one_mul] at h₂

lemma string_site (a : ℕ) (l : List (Cell m)) :
    along (fun a x => siteHom (SymIdx 2 s) _ (cellAt η β n a x)) a l =
      siteHom _ _ (stringAt η β n a l) := by
  induction l generalizing a with
  | nil => exact (map_one _).symm
  | cons x l ih =>
    rw [along,ih]
    exact (map_mul (siteHom (SymIdx 2 s) (Cfg d n)) _ _).symm

/-- The normalized trace as a real linear functional. -/
def realTrace (α : Type) [Fintype α] [DecidableEq α] : Matrix α α ℂ →ₗ[ℝ] ℂ := (ntrL α).restrictScalars ℝ

lemma realTrace_apply {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) : realTrace α X = ntr X := rfl

/-- The strings of cells that end at a closed edge. -/
def closedRight (W : Steps (Joint (SymIdx 2 s) d n)) (j e m : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (P : Obs d n)
    (Λ : AddMonoid.End (Joint (SymIdx 2 s) d n)) (z : ℕ) : ℂ :=
  ∑ l ∈ Cell.strings m (j-e-z), weight (Cell.prob (law η β Θ)) l •
    (answer η β Θ W j F (z+Cell.total l) *
      ntr (siteHom _ _ (P * stringAt η β n z l) *
        Λ (linked (rotate _) (cells W e z (l.map Cell.size)) (axis (spin s) _))))

/-- The configurations that reach the measured operator. -/
def openRight (W : Steps (Joint (SymIdx 2 s) d n)) (j e m : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (P : Obs d n)
    (Λ : AddMonoid.End (Joint (SymIdx 2 s) d n)) (z : ℕ) : ℂ :=
  ∑ l ∈ Cell.strings m (j-e-z), weight (Cell.prob (law η β Θ)) l •
    ntr (siteHom _ _ (P * stringAt η β n z l * beyond η β Θ m n (z+Cell.total l)
        (n-(z+Cell.total l)) (j-e-(z+Cell.total l))) *
      Λ (linked (rotate _) (cells W e z (l.map Cell.size))
        ((turn (edge W e (z+Cell.total l)) - 1) (seen W j F (z+Cell.total l) 2))))

namespace Strip
variable (H : Strip W S e ε)
include H

theorem expand_right (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
    (hm : e ≤ m+1) (hz : e ≤ z) (hzj : z+e ≤ j) (hj : j ≤ n) {P : Obs d n}
    {Λ : AddMonoid.End (Joint (SymIdx 2 s) d n)}
    (hP : Before z P) (hΛ : ∀ a, z ≤ a → Passes a Λ) :
    ntr (siteHom _ _ (P * free η β Θ n z (n-z)) * Λ (turn (edge W e z) (seen W j F z 2))) =
      closedRight Θ W j e m F P Λ z + openRight Θ W j e m F P Λ z := by
  have h := right_expansion (W:=W) (d:=e) (m:=m) (p:=Cell.prob (law η β Θ))
    (D:=fun a x => siteHom (SymIdx 2 s) _ (cellAt η β n a x)) (e:=j-e) (a:=z)
    (realTrace _) (R:=fun a => siteHom _ _ (free η β Θ n a (n-a)))
    (B:=fun a => siteHom _ _ (beyond η β Θ m n a (n-a) (j-e-a)))
    (X:=fun a => seen W j F a 2) (fun a ha => by
      rw [free_expose (e:=j-e-a) η β Θ m (by omega) (by omega),map_add,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Cell.mem_upTo.mp hx
      rw [show n-a-Cell.size x = n-(a+Cell.size x) by omega,← Complex.coe_smul,map_smul,map_mul,
        Complex.coe_smul])
    (fun a b hab hb => H.seen_step hab (by omega) 2) hm (by omega) (siteHom _ _ P) Λ
  simp only [realTrace_apply,string_site,← map_mul] at h
  rw [h,closedRight,openRight]
  refine congrArg₂ (· + ·) ?_ rfl
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Cell.mem_strings.mp hl
  have hn : z+Cell.total l ≤ n := by omega
  have hw : ∀ i ∈ l.map Cell.size, e ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact hm.trans (Cell.lower x)
  have hq := (hΛ (z+Cell.total l) (by omega)).mul
    (H.linked_passes hz hw (a:=z+Cell.total l) le_rfl)
  have hb : Before (z+Cell.total l) (P * stringAt η β n z l) :=
    (hP.weaken (by omega)).mul (string_weighted hn).right
  have hr : After (z+Cell.total l)
      (free η β Θ n (z+Cell.total l) (n-(z+Cell.total l))) :=
    (free_weighted η β Θ (by omega)).left
  have hf := closed_right hq hb hr (H.seen_later hF (a:=z+Cell.total l) (by omega) 2)
  rw [H.answer_eq hc β Θ hs hF (by omega) hj,map_smul,hq.linear,Matrix.mul_smul,ntr_smul,
    ← map_mul] at hf
  exact congrArg _ hf

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
