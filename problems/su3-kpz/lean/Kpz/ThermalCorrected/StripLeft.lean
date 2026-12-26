import Kpz.ThermalCorrected.StripTail

/-!
# Expansion to the left of a cut

A row that starts at the left end of the chain crosses the cells before a
given cut. We expose these cells from right to left. A string of connected
cells ends at a closed edge, before which only the weight of a selected cut
remains. The interaction at the left end of the chain changes this weight,
and it is not touched by the expansion itself.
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

variable {d n a b j k l e o s m y : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} (Θ : Scale (Z η β)) {P J : Obs d n} {G : Joint (SymIdx 2 s) d n}
  {Φ Ψ : AddMonoid.End (Joint (SymIdx 2 s) d n)} {Z : Joint (SymIdx 2 s) d n}

/-- A map that acts only on sites from y onwards and not on the register. -/
structure Follows (y : ℕ) (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : Prop where
  move : ∀ V : unitary (Joint (SymIdx 2 s) d n), Past y (V : Joint (SymIdx 2 s) d n) →
    ∀ Z, Φ (turn V Z) = turn V (Φ Z)
  keep : ∀ Z, Later y Z → Later y (Φ Z)

omit [NeZero d] in
lemma turn_eq (V : unitary (Joint (SymIdx 2 s) d n)) (Z : Joint (SymIdx 2 s) d n) :
    turn V Z = (V : Joint (SymIdx 2 s) d n) * Z * (V⁻¹ : unitary _) := rfl

lemma turn_left {V : unitary (Joint (SymIdx 2 s) d n)}
    (hv : Past y (V : Joint (SymIdx 2 s) d n)) (hj : After y J)
    (Z : Joint (SymIdx 2 s) d n) :
    siteHom _ _ J * turn V Z = turn V (siteHom _ _ J * Z) := by
  rw [turn_eq,turn_eq]
  simp only [← Matrix.mul_assoc]
  rw [(commute_past hv hj).eq]

lemma turn_right {V : unitary (Joint (SymIdx 2 s) d n)}
    (hv : Past y (V : Joint (SymIdx 2 s) d n)) (hj : After y J)
    (Z : Joint (SymIdx 2 s) d n) :
    turn V Z * siteHom _ _ J = turn V (Z * siteHom _ _ J) := by
  rw [turn_eq,turn_eq,Matrix.mul_assoc _ _ (siteHom _ _ J),
    (commute_past hv.inverse hj).eq]
  simp only [Matrix.mul_assoc]

lemma Follows.left (hj : After y J) :
    Follows y (AddMonoidHom.mulLeft (siteHom (SymIdx 2 s) _ J)) where
  move _ hv Z := turn_left hv hj Z
  keep _ hz := (Misses.site hj).mul hz

lemma Follows.right (hj : After y J) :
    Follows y (AddMonoidHom.mulRight (siteHom (SymIdx 2 s) _ J)) where
  move _ hv Z := turn_right hv hj Z
  keep _ hz := hz.mul (Misses.site hj)

lemma back_norm (hε : 0 ≤ ε) (H : Strip W S e ε) (hm : e ≤ m+1) {l : List (Cell m)}
    (ha : a + Cell.total l + e ≤ n) (Z : Joint (SymIdx 2 s) d n) :
    ‖back W e a l Z‖ ≤ (2*ε)^l.length*‖Z‖ := by
  induction l generalizing a with
  | nil => rw [List.length_nil,pow_zero,one_mul]; exact le_rfl
  | cons x l ih =>
    rw [Cell.total_cons,← Nat.add_assoc] at ha
    have h₂ := Cell.lower x
    have h₃ : ‖back W e a (x::l) Z‖ ≤ 2*ε*‖back W e (a+Cell.size x) l Z‖ := by
      rw [back_cons,turn_norm]
      exact H.edge_norm (by omega) (by omega) _
    refine h₃.trans ?_
    rw [List.length_cons,pow_succ',mul_assoc _ _ ‖Z‖]
    exact mul_le_mul_of_nonneg_left (ih ha) (mul_nonneg zero_le_two hε)

lemma back_later (H : Strip W S e ε) (hm : e ≤ m+1) {l : List (Cell m)}
    (hz : Later a Z) : Later a (back W e a l Z) := by
  suffices h : ∀ b, a ≤ b → Later a (back W e b l Z) from h a le_rfl
  induction l with
  | nil => exact fun _ _ => hz
  | cons x l ih =>
    intro b hb
    have h₂ := Cell.lower x
    have hr := ih (b+Cell.size x) (by omega)
    have he : Later a (turn (edge W e (b+Cell.size x)) (back W e (b+Cell.size x) l Z)) :=
      Misses.turn ((H.edge_support (by omega)).mono (by omega)) hr
    have hs : Later a ((turn (edge W e (b+Cell.size x)) - 1)
        (back W e (b+Cell.size x) l Z)) := he.sub hr
    rw [back_cons]
    exact Misses.turn ((H.support b (b+Cell.size x) (by omega)).mono (by omega)).inverse hs

lemma total_eq (l k : ℕ) (i : Fin 3) : totalSpin S n s l k i =
    auxHom (SymIdx 2 s) (Cfg d n) (spin s i) + siteHom _ _ (spinOn S n l k i) := by
  simp only [totalSpin,Pi.add_apply,jointAux,jointQ,Function.comp_apply]

/-- Weight of a selected cut, with the end interaction inserted. -/
def cutWeight (m : ℕ) (G : Joint (SymIdx 2 s) d n) (y : ℕ) : ℂ :=
  ntr (siteHom _ _ (selected η β Θ m n 0 y) * G)

lemma insert_left (hG : Past a G) (hP : After a P) (E : Obs d n)
    (Z : Joint (SymIdx 2 s) d n) :
    siteHom _ _ E * G * siteHom _ _ P * Z = siteHom _ _ (E*P) * (G*Z) := by
  rw [Matrix.mul_assoc _ G,Commute.eq (commute_past hG hP),map_mul]
  simp only [Matrix.mul_assoc]

def closedLeft (W : Steps (Joint (SymIdx 2 s) d n)) (e o m : ℕ)
    (G : Joint (SymIdx 2 s) d n) (P : Obs d n)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) (y : ℕ)
    (Z : Joint (SymIdx 2 s) d n) : ℂ :=
  ∑ l ∈ Cell.strings m (y-o), Renewal.weight (Cell.prob (law η β Θ)) l •
    (cutWeight Θ m G (y-Cell.total l) *
      ntr (siteHom _ _ (stringAt η β n (y-Cell.total l) l * P) *
        Φ (back W e (y-Cell.total l) l Z)))

def openLeft (W : Steps (Joint (SymIdx 2 s) d n)) (e o m : ℕ)
    (G : Joint (SymIdx 2 s) d n) (P : Obs d n)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) (y : ℕ)
    (Z : Joint (SymIdx 2 s) d n) : ℂ :=
  ∑ l ∈ Cell.strings m (y-o), Renewal.weight (Cell.prob (law η β Θ)) l •
    ntr (siteHom _ _ (earlier η β Θ m n 0 (y-Cell.total l) (y-Cell.total l-o) *
        (stringAt η β n (y-Cell.total l) l * P)) *
      (G * Φ (turn (row W 0 (y-Cell.total l))⁻¹
        ((turn (edge W e (y-Cell.total l)) - 1) (back W e (y-Cell.total l) l Z)))))

namespace Strip
variable (H : Strip W S e ε)
include H

theorem expand_left (hc : ∀ i, η.Conserves (S i)) (hm : e ≤ m+1) (he : e ≤ o) (ho : 0 < o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hy : o ≤ y) (hn : y ≤ n) (hP : After y P) (hz : Later y Z)
    (hΦ : ∀ y' ≤ y, Follows y' Φ) :
    ntr (siteHom _ _ (selected η β Θ m n 0 y * P) *
        (G * Φ (turn (row W 0 y)⁻¹ (turn (edge W e y) Z)))) =
      closedLeft Θ W e o m G P Φ y Z + openLeft Θ W e o m G P Φ y Z := by
  have h := left_expansion (W:=W) (d:=e) (m:=m) (p:=Cell.prob (law η β Θ))
    (D:=fun a x => siteHom (SymIdx 2 s) _ (cellAt η β n a x)) (e:=o) (a:=y) (b:=n)
    (realTrace _) (E:=fun y => siteHom _ _ (selected η β Θ m n 0 y))
    (H:=fun y => siteHom _ _ (earlier η β Θ m n 0 y (y-o))) (G:=G) H.memory
    (fun k hk hk' => by
      rw [selected_expose (e:=k-o) η β Θ (by omega) (by omega) (by omega),map_add,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.zero_add,← Complex.coe_smul,map_smul,map_mul,Complex.coe_smul])
    (fun k x hk hk' => (commute_past hG
      ((cellAt_weighted η β (by omega)).left.weaken hk)).symm)
    hm he hy hn (siteHom _ _ P) Z Φ
  simp only [realTrace_apply,string_site,← map_mul] at h
  rw [← insert_left (hG.mono fun _ h => hy.trans h) hP,h,closedLeft,openLeft]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl => congrArg _ ?_)
    (Finset.sum_congr rfl fun l hl => ?_)
  swap
  · have hl' := Cell.mem_strings.mp hl
    have hs := (string_weighted (η:=η) (β:=β) (n:=n) (a:=y-Cell.total l) (l:=l)
      (by omega)).left
    rw [insert_left (a:=y-Cell.total l) (hG.mono fun _ h => by omega)
      (hs.mul (hP.weaken (by omega)))]
  have hl' := Cell.mem_strings.mp hl
  obtain ⟨z,hz'⟩ : ∃ z, z = y-Cell.total l := ⟨_,rfl⟩
  have hzy : z+Cell.total l = y := by omega
  rw [← hz']
  have hs := string_weighted (η:=η) (β:=β) (n:=n) (a:=z) (l:=l) (by omega)
  have hD : After z (stringAt η β n z l * P) := hs.left.mul (hP.weaken (by omega))
  have hB : Later z (back W e z l Z) := back_later H hm (hz.mono (by omega))
  have hV := (H.support 0 z (Nat.zero_le _)).mono (Q:=fun x => z ≤ x.val) (fun _ h => .inr h)
  have hE : Weighted 0 z (Cell.cutMass (law η β Θ) m z) (selected η β Θ m n 0 z) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=z) η β Θ (by omega)
    rwa [Nat.zero_add] at h
  have hcG (i) : Commute (siteHom _ _ (selected η β Θ m n 0 z) * G)
      (totalSpin S n s 0 z i) := by
    refine Commute.mul_left ?_ ?_
    · have h := selected_spin (m:=m) (n:=n) (a:=0) (k:=z) hc β Θ (by omega) i
      rw [Nat.zero_add] at h
      rw [total_eq]
      exact Commute.add_right (aux_site_comm _ _).symm (h.map (siteHom (SymIdx 2 s) (Cfg d n)))
    · have h := hGS i
      rw [total_eq] at h
      rw [total_eq,spinOn_split (Nat.zero_le o) (by omega : o ≤ z),map_add,← add_assoc]
      exact h.add_right (commute_past hG ((spinOn_avoid o z i).mono fun _ h => .inl h))
  have hU : (row W 0 z : Joint (SymIdx 2 s) d n) * (row W 0 z : Joint (SymIdx 2 s) d n)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (row W 0 z).2
  have hf := closed_left (a:=z) hU (H.total 0 z (Nat.zero_le _) (by omega)) hcG hV
    ((Misses.site (hE.right)).mul (hG.mono fun _ h => by omega))
    ((Misses.site hD).mul ((hΦ z (by omega)).keep _ hB))
  rw [(hΦ z (by omega)).move _ hV.inverse,Matrix.mul_assoc _ (siteHom _ _ (_*P)),
    turn_left hV.inverse hD]
  refine Eq.trans (congrArg ntr (congrArg _ ?_)) hf
  rw [turn_eq,inv_inv]
  rfl

theorem open_left (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q)
    (hm : e ≤ m+1) (he : e ≤ o) (hy : o ≤ y) (hn : y+e ≤ n)
    {v w : ℝ} (hP : Weighted y n w P) (hv : 0 ≤ v) (hΦ : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖) :
    ‖openLeft Θ W e o m G P Φ y Z‖ ≤
      w*‖G‖*v*(2*ε*‖Z‖)*R.excess*R.stringMass*Real.exp (-(R.c*(y-o:ℕ))) := by
  have hE := R.excess_nonneg
  have hw := hP.nonneg_mass
  refine R.decay_sum (x:=2*ε) (by positivity) (by positivity) hq fun t ht => ?_
  have hn' := Cell.mem_strings.mp ht
  obtain ⟨z,hz⟩ : ∃ z, z = y-Cell.total t := ⟨_,rfl⟩
  have hzy : z+Cell.total t = y := by omega
  rw [← hz,show y-o-Cell.total t = z-o by omega]
  obtain ⟨u,hu,hB⟩ := earlier_weighted (n:=n) (a:=0) (k:=z) (e:=z-o) η β Θ R (by omega)
  rw [Nat.zero_add] at hB
  have hu₀ := hB.nonneg_mass
  have hs := string_weighted (η:=η) (β:=β) (n:=n) (a:=z) (l:=t) (by omega)
  rw [hzy] at hs
  have hD := hs.mul hP (by omega) (by omega)
  rw [one_mul] at hD
  have hb := (hB.mul hD (Nat.zero_le _) (by omega)).joint
    (G * Φ (turn (row W 0 z)⁻¹ ((turn (edge W e z) - 1) (back W e z t Z))))
  have h₁ : ‖Φ (turn (row W 0 z)⁻¹ ((turn (edge W e z) - 1) (back W e z t Z)))‖ ≤
      v*(2*ε*((2*ε)^t.length*‖Z‖)) := by
    refine (hΦ _).trans (mul_le_mul_of_nonneg_left ?_ hv)
    rw [turn_norm]
    exact (H.edge_norm (by omega) (by omega) _).trans
      (mul_le_mul_of_nonneg_left (back_norm hε H hm (by omega) Z) (by positivity))
  refine hb.trans ?_
  calc
    _ ≤ (R.excess*Real.exp (-(R.c*(z-o:ℕ))))*w*
        (‖G‖*(v*(2*ε*((2*ε)^t.length*‖Z‖)))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hu hw) ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
