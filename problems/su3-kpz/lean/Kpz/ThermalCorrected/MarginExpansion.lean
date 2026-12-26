import Kpz.ThermalCorrected.PairExpansion
import Kpz.ThermalCorrected.StripShift
import Kpz.ThermalCorrected.ResponseSeries
import Kpz.ThermalCorrected.MarkedShape
import Kpz.ThermalCorrected.PatternRows

/-!
# The closed terms of a pair as a sum over marked groups of cells

The expansions to the left and to the right of the four cells around a
current give one sum over marked groups. A group contributes the product
of its probability, the weight of the cut before it, a response that
depends only on the group, and the response behind it.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal.Margin

variable {m A B : ℕ}

/-- The marked groups with at most A sites before the marked site and at
most B sites from it on. -/
def fit (m A B : ℕ) : Finset (Margin m) :=
  (Core.fit m A B ×ˢ Cell.strings m A ×ˢ Cell.strings m B).filter fun x =>
    site x ≤ A ∧ size x ≤ site x + B

lemma mem_fit {x : Margin m} : x ∈ fit m A B ↔ site x ≤ A ∧ size x ≤ site x + B := by
  rw [fit,mem_filter,mem_product,mem_product,Core.mem_fit,Cell.mem_strings,Cell.mem_strings,
    and_iff_right_iff_imp]
  rintro ⟨h₁,h₂⟩
  rw [size_eq,site] at h₂
  rw [site] at h₁
  have := Core.right x.1
  change _ ∧ duration Cell.size x.2.1 ≤ A ∧ duration Cell.size x.2.2 ≤ B
  omega

/-- Arrange the marked groups by the four cells around the mark. -/
theorem sum_fit {E : Type*} [AddCommMonoid E] (f : Margin m → E) :
    ∑ x ∈ fit m A B, f x = ∑ k ∈ Core.fit m A B,
      ∑ r ∈ Cell.strings m (B+Core.site k-Core.size k),
        ∑ l ∈ Cell.strings m (A-Core.site k), f (k,l,r) := by
  simp only [sum_sigma']
  symm
  refine sum_bij (fun k _ => (k.1,k.2.2,k.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k,r,l⟩ h
    simp only [mem_sigma,Core.mem_fit,Cell.mem_strings] at h
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
    change duration Cell.size r ≤ _ at h₃
    change duration Cell.size l ≤ _ at h₄
    rw [mem_fit,size_eq,site]
    dsimp only
    omega
  · rintro ⟨k,r,l⟩ _ ⟨k',r',l'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  · rintro ⟨k,l,r⟩ h
    rw [mem_fit,size_eq,site] at h
    dsimp only at h
    have := Core.right k
    refine ⟨⟨k,r,l⟩,?_,rfl⟩
    simp only [mem_sigma,Core.mem_fit,Cell.mem_strings]
    change _ ∧ duration Cell.size r ≤ _ ∧ duration Cell.size l ≤ _
    omega

end Kpz.ThermalTransport.FiniteRow.Renewal.Margin

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j k e o s m y z δ : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}
  {G : Joint (SymIdx 2 s) d n} {M : Obs d 2} {b : Bool}

/-- Multiplication by a physical operator from one of the two sides. -/
def sided (s : ℕ) (J : Obs d n) (b : Bool) : AddMonoid.End (Joint (SymIdx 2 s) d n) :=
  if b then rightOf s J else leftOf s J

lemma sided_shift (h : i+k ≤ n) (J : Obs d k) (Z : Joint (SymIdx 2 s) d k) (b : Bool) :
    sided s (padL d 0 n i k J) b (pad n i Z) = pad n i (sided s J b Z) := by
  cases b
  · change siteHom _ _ (padL d 0 n i k J) * _ = pad n i (siteHom _ _ J * Z)
    rw [pad_mul _ _ h,pad_site]
  · change _ * siteHom _ _ (padL d 0 n i k J) = pad n i (Z * siteHom _ _ J)
    rw [pad_mul _ _ h,pad_site]

lemma ntr_average {α : Type} [Fintype α] [DecidableEq α] (Z : Joint α d n) :
    ntr Z = ntr (ptrA Z) := by
  have h := site_average (α:=α) (1 : Obs d n) Z
  rwa [map_one,Matrix.one_mul,Matrix.one_mul] at h

lemma ntr_shift {α : Type} [Fintype α] [DecidableEq α] (h : i+k ≤ n) (Z : Joint α d k) :
    ntr (pad n i Z) = ntr Z := by
  rw [ntr_average,ptrA_pad,ntr_pad h,← ntr_average]

section Rows
variable {V : Steps (Joint (SymIdx 2 s) d n)}

/-- A connected group of cells with the given lengths, beginning at y. -/
def group (V : Steps (Joint (SymIdx 2 s) d n)) (e y : ℕ) : List ℕ → Joint (SymIdx 2 s) d n
  | [] => axis (spin s) _
  | i::t => CellWord.component V e y (y+i) t (axis (spin s) _)

lemma group_cons (e y c i : ℕ) (t : List ℕ) :
    group V e y (c::i::t) = turn (row V y (y+c))⁻¹
      ((turn (edge V e (y+c)) - 1) (group V e (y+c) (i::t))) := by
  rw [group,group,CellWord.component,CellWord.component,after_apply,after_apply,cells,linked_step]

/-- Cells before a connected group extend the group. -/
theorem back_group (e y i : ℕ) (t : List ℕ) (l : List (Cell m)) :
    back V e y l (group V e (y+Cell.total l) (i::t)) = group V e y (l.map Cell.size ++ i::t) := by
  induction l generalizing y with
  | nil => rfl
  | cons c l ih =>
    have h := ih (y:=y+Cell.size c)
    rw [Nat.add_assoc,← Cell.total_cons] at h
    rw [back_cons,h,List.map_cons,List.cons_append]
    cases hl : l.map Cell.size ++ i::t with
    | nil => simp at hl
    | cons c' t' => exact (group_cons e y (Cell.size c) c' t').symm

end Rows

/-- The response of a marked group of cells, in a chain of its own length. -/
def marked (η : Bond d) (β : ℝ) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) (e : ℕ)
    (M : Obs d 2) (b : Bool) (x : Margin m) : ℂ :=
  ntr (siteHom _ _ (stringAt η β (Margin.size x) 0 (Margin.cells x)) *
    sided s (padL d 0 (Margin.size x) (Margin.site x) 2 M) b
      (group (W (Margin.size x)) e 0 (Margin.widths x)))

namespace Sweeps
variable (H : Sweeps W S e ε)
include H

lemma marked_shift (hm : e ≤ m+1) (x : Margin m) (hy : y+Margin.size x ≤ n) :
    ntr (siteHom _ _ (stringAt η β n y (Margin.cells x)) *
      sided s (padL d 0 n (y+Margin.site x) 2 M) b
        (back (W n) e y x.2.1 (tailOp (W n) e (y+Cell.total x.2.1)
          (y+Cell.total x.2.1+Core.size x.1) x.2.2))) = marked η β W e M b x := by
  have hs : Margin.size x = Cell.total x.2.1 + Core.size x.1 + Cell.total x.2.2 :=
    Margin.size_eq x
  have hc := Core.lower x.1
  have h₁ := H.tail_shift (o:=y) (n:=n) (k:=Margin.size x) (y:=Cell.total x.2.1)
    (z:=Cell.total x.2.1+Core.size x.1) (t:=x.2.2) hy hm (Nat.le_add_right ..) (by omega) (by omega)
  have h₂ := H.back_shift (o:=y) (n:=n) (k:=Margin.size x) (y:=0) (t:=x.2.1) hy hm (by omega)
    (tailOp (W (Margin.size x)) e (Cell.total x.2.1) (Cell.total x.2.1+Core.size x.1) x.2.2)
  have h₃ := back_group (V:=W (Margin.size x)) e 0 (Core.size x.1) (x.2.2.map Cell.size) x.2.1
  have h₄ := string_shift (η:=η) (β:=β) (n:=n) (o:=y) (a:=0) (t:=Margin.cells x) hy
    (by rw [Nat.zero_add]; exact le_rfl)
  have h₅ : padL d 0 n (y+Margin.site x) 2 M =
      padL d 0 n y (Margin.size x) (padL d 0 (Margin.size x) (Margin.site x) 2 M) :=
    (pad_nested hy (by have := Margin.right x; omega) M).symm
  rw [Nat.zero_add] at h₃
  rw [Nat.add_zero] at h₂ h₄
  rw [Nat.add_assoc,h₁,h₂,← h₄,h₅,sided_shift hy,← pad_site,← pad_mul _ _ hy]
  change ntr (pad n y (_ * sided s _ b (back _ e 0 x.2.1 (group _ e _ (Core.size x.1::_))))) = _
  rw [h₃]
  exact ntr_shift hy _

/-- The closed terms of the pair, arranged by marked groups. -/
theorem pairMain_eq (hm : e ≤ m+1) (he : e ≤ δ) (hij : i+e ≤ j)
    (hn : j+δ = n) (hoi : o ≤ i) :
    pairMain Θ (W n) i j e o m (measuredAt (W n) S j e) G (sided s (padL d 0 n i 2 M) b) =
      ∑ x ∈ Margin.fit m (i-o) (j-e-i), Margin.mass (law η β Θ) x •
        (cutWeight Θ m G (i-Margin.site x) * (marked η β W e M b x *
          reply Θ W S e δ (j-i+Margin.site x-Margin.size x))) := by
  rw [Margin.sum_fit,pairMain]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Core.mem_fit.mp hk
  have hr := Core.right k
  have ht : Cell.total (Core.cells k) = Core.size k := rfl
  rw [coreMain,Finset.smul_sum]
  refine sum_congr (by rw [ht]; congr 1; omega) fun r hr' => ?_
  rw [Cell.mem_strings] at hr'
  rw [closedLeft,Finset.mul_sum,Finset.smul_sum,Finset.smul_sum]
  refine sum_congr (by congr 1; omega) fun l hl => ?_
  have hl' := Cell.mem_strings.mp hl
  let x : Margin m := (k,l,r)
  have hx : Margin.site x = Cell.total l + Core.site k := rfl
  have hs : Margin.size x = Cell.total l + Core.size k + Cell.total r := Margin.size_eq x
  have h := H.marked_shift (η:=η) (β:=β) (M:=M) (b:=b) (n:=n) (y:=i-Margin.site x) hm x (by omega)
  have ha := H.answer_reply (Θ:=Θ) (η:=η) (β:=β) (n:=n) (j:=j) (δ:=δ)
    (a:=i-Core.site k+Core.size k+Cell.total r) hn (by omega) he
  have e₁ : i-Core.site k-Cell.total l = i-Margin.site x := by omega
  have e₂ : i-Margin.site x+Cell.total l = i-Core.site k := by omega
  have e₃ : i-Margin.site x+Margin.site x = i := by omega
  have e₄ : j-(i-Core.site k+Core.size k+Cell.total r) = j-i+Margin.site x-Margin.size x := by
    omega
  have hp : stringAt η β n (i-Margin.site x) l * stringAt η β n (i-Core.site k) (Core.cells k++r) =
      stringAt η β n (i-Margin.site x) (Margin.cells x) := by
    have e : Margin.cells x = l ++ (Core.cells k ++ r) := List.append_assoc ..
    rw [stringAt,stringAt,stringAt,e,along_append (i-Margin.site x) l,e₂]
  rw [e₃] at h
  change ntr (siteHom _ _ (stringAt η β n (i-Margin.site x) (Margin.cells x)) *
    sided s (padL d 0 n i 2 M) b (back (W n) e (i-Margin.site x) l (tailOp (W n) e
      (i-Margin.site x+Cell.total l) (i-Margin.site x+Cell.total l+Core.size k) r))) = _ at h
  rw [e₂] at h
  rw [ht,ha,e₁,e₄,hp,h,Margin.mass_eq]
  change _ = (Renewal.weight _ l * Core.mass _ k * Renewal.weight _ r) • _
  simp only [Complex.real_smul]
  push_cast
  ring

end Sweeps

end Kpz.ThermalTransport.FiniteRow.SpinMoment
