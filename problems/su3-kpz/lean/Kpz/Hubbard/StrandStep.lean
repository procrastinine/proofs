import Kpz.Hubbard.SiteTable

/-!
# Spin strands in one step of a Hubbard chain

A site with one electron carries a spin. In a hop between two neighbouring sites such spins move, appear or disappear in pairs, and the numbers of electrons decide which of them are joined.
For a set of spins that is closed under these joins, reversing the spins of the set maps an allowed step to an allowed step. Twice the sum of the spins of the set on the left of a spin plus this
spin is equal for two joined spins.
-/

namespace Kpz.Hubbard
open Finset

/-- Twice the spin of a site. -/
def twiceSpin : Fin 4 → ℤ := ![0,1,-1,0]
/-- The reversal of the spin of a site. -/
def turn : Fin 4 → Fin 4 := ![0,2,1,3]
/-- The presence of an up electron and of a down electron. -/
def hasUp : Fin 4 → Bool := ![false,true,false,true]
def hasDown : Fin 4 → Bool := ![false,false,true,true]

/-- A site with one electron. -/
def Single (p : Fin 4) : Prop := p = 1 ∨ p = 2

instance (p : Fin 4) : Decidable (Single p) := inferInstanceAs (Decidable (p = 1 ∨ p = 2))

/-- One electron moves between two sites. -/
def Hop (p q p' q' : Fin 4) : Prop :=
  (hasDown p = hasDown p' ∧ hasDown q = hasDown q' ∧ hasUp p ≠ hasUp p' ∧ hasUp q ≠ hasUp q' ∧ hasUp p ≠ hasUp q) ∨
  (hasUp p = hasUp p' ∧ hasUp q = hasUp q' ∧ hasDown p ≠ hasDown p' ∧ hasDown q ≠ hasDown q' ∧ hasDown p ≠ hasDown q)

instance (p q p' q' : Fin 4) : Decidable (Hop p q p' q') := inferInstanceAs (Decidable (_ ∨ _))

/-- The reversal of a spin if a condition is true. -/
def turnIf (f : Bool) (p : Fin 4) : Fin 4 := if f then turn p else p
/-- Twice the spin if a condition is true. -/
def part (f : Bool) (p : Fin 4) : ℤ := if f then twiceSpin p else 0

/-- The conditions on a set of spins on a bond before and after a step. -/
def BondClosed (p q p' q' : Fin 4) (f g f' g' : Bool) : Prop :=
  (Single p → Single p' → f = f') ∧ (Single q → Single q' → g = g') ∧ (Single p → Single q' → ¬Single q → ¬Single p' → f = g') ∧
  (Single q → Single p' → ¬Single p → ¬Single q' → g = f') ∧ (Single p → Single q → ¬Single p' → ¬Single q' → f = g) ∧ (¬Single p → ¬Single q → Single p' → Single q' → f' = g')

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (p q p' q' : Fin 4) (f g f' g' : Bool) : Decidable (BondClosed p q p' q' f g f' g') := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 100000 in
theorem hop_turn : ∀ p q p' q' : Fin 4, Hop p q p' q' → ∀ f g f' g' : Bool, BondClosed p q p' q' f g f' g' → Hop (turnIf f p) (turnIf g q) (turnIf f' p') (turnIf g' q') := by decide +kernel

set_option maxRecDepth 100000 in
theorem hop_part : ∀ p q p' q' : Fin 4, Hop p q p' q' → ∀ f g f' g' : Bool, BondClosed p q p' q' f g f' g' → part f p+part g q = part f' p'+part g' q' := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The values for two joined spins on a bond. -/
theorem hop_middle : ∀ p q p' q' : Fin 4, Hop p q p' q' → ∀ f g f' g' : Bool, BondClosed p q p' q' f g f' g' →
    (Single p → Single q' → ¬Single q → ¬Single p' → twiceSpin p = 2*part f' p'+twiceSpin q') ∧
    (Single q → Single p' → ¬Single p → ¬Single q' → 2*part f p+twiceSpin q = twiceSpin p') ∧
    (Single p → Single q → ¬Single p' → ¬Single q' → f = true → twiceSpin p = 2*part f p+twiceSpin q) ∧
    (¬Single p → ¬Single q → Single p' → Single q' → f' = true → twiceSpin p' = 2*part f' p'+twiceSpin q') := by decide +kernel

theorem hop_single : ∀ p q p' q' : Fin 4, Hop p q p' q' → (Single p ↔ ¬Single p') ∧ (Single q ↔ ¬Single q') := by decide +kernel

theorem turn_turn (f : Bool) (p : Fin 4) : turnIf f (turnIf f p) = p := by revert f p; decide
theorem turn_single (f : Bool) (p : Fin 4) : Single (turnIf f p) ↔ Single p := by revert f p; decide
theorem turn_pair {p : Fin 4} (h : ¬Single p) (f : Bool) : turnIf f p = p := by revert f p; decide
theorem part_pair {p : Fin 4} (h : ¬Single p) (f : Bool) : part f p = 0 := by revert f p; decide
theorem turn_spin (f : Bool) (p : Fin 4) : twiceSpin (turnIf f p) = twiceSpin p-2*part f p := by revert f p; decide

variable {k : ℕ}

/-- The states of a chain. -/
abbrev State (k : ℕ) := Fin (k+1) → Fin 4

/-- One electron moves across the bond `x`. -/
def HopAt (x : Fin k) (a b : State k) : Prop := (∀ z, z ≠ x.castSucc → z ≠ x.succ → a z = b z) ∧ Hop (a x.castSucc) (a x.succ) (b x.castSucc) (b x.succ)

instance (x : Fin k) (a b : State k) : Decidable (HopAt x a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Two spins before or after a step that are joined. The second component is true after the step. -/
inductive Joined (a b : State k) : Fin (k+1) × Bool → Fin (k+1) × Bool → Prop
  | stay (y) (h₁ : Single (a y)) (h₂ : Single (b y)) : Joined a b (y,false) (y,true)
  | right (x : Fin k) (h₁ : Single (a x.castSucc)) (h₂ : Single (b x.succ)) (h₃ : ¬Single (a x.succ)) (h₄ : ¬Single (b x.castSucc)) : Joined a b (x.castSucc,false) (x.succ,true)
  | left (x : Fin k) (h₁ : Single (a x.succ)) (h₂ : Single (b x.castSucc)) (h₃ : ¬Single (a x.castSucc)) (h₄ : ¬Single (b x.succ)) : Joined a b (x.succ,false) (x.castSucc,true)
  | join (x : Fin k) (h₁ : Single (a x.castSucc)) (h₂ : Single (a x.succ)) (h₃ : ¬Single (b x.castSucc)) (h₄ : ¬Single (b x.succ)) : Joined a b (x.castSucc,false) (x.succ,false)
  | split (x : Fin k) (h₁ : ¬Single (a x.castSucc)) (h₂ : ¬Single (a x.succ)) (h₃ : Single (b x.castSucc)) (h₄ : Single (b x.succ)) : Joined a b (x.castSucc,true) (x.succ,true)

/-- A set of spins before and after a step that contains with a spin all spins joined to it. -/
def Closed (a b : State k) (F : Fin (k+1) × Bool → Bool) : Prop := ∀ p q, Joined a b p q → F p = F q

theorem Closed.bond {a b : State k} {F : Fin (k+1) × Bool → Bool} (h : Closed a b F) (x : Fin k) :
    BondClosed (a x.castSucc) (a x.succ) (b x.castSucc) (b x.succ) (F (x.castSucc,false)) (F (x.succ,false)) (F (x.castSucc,true)) (F (x.succ,true)) :=
  ⟨fun h₁ h₂ => h _ _ (.stay _ h₁ h₂),fun h₁ h₂ => h _ _ (.stay _ h₁ h₂),fun h₁ h₂ h₃ h₄ => h _ _ (.right x h₁ h₂ h₃ h₄),fun h₁ h₂ h₃ h₄ => h _ _ (.left x h₁ h₂ h₃ h₄),
    fun h₁ h₂ h₃ h₄ => h _ _ (.join x h₁ h₂ h₃ h₄),fun h₁ h₂ h₃ h₄ => h _ _ (.split x h₁ h₂ h₃ h₄)⟩

/-- The state with the spins of a set reversed. -/
def reversed (F : Fin (k+1) → Bool) (a : State k) : State k := fun y => turnIf (F y) (a y)

/-- Reversing a closed set of spins maps a hop to a hop. -/
theorem HopAt.reversed {a b : State k} {x : Fin k} (h : HopAt x a b) {F : Fin (k+1) × Bool → Bool} (hF : Closed a b F) :
    HopAt x (reversed (fun y => F (y,false)) a) (reversed (fun y => F (y,true)) b) := by
  refine ⟨fun z h₁ h₂ => ?_,hop_turn _ _ _ _ h.2 _ _ _ _ (hF.bond x)⟩
  have hz := h.1 z h₁ h₂
  change turnIf (F (z,false)) (a z) = turnIf (F (z,true)) (b z)
  by_cases hs : Single (a z)
  · rw [hF _ _ (.stay z hs (hz ▸ hs)),hz]
  · rw [turn_pair hs,turn_pair (hz ▸ hs),hz]

theorem reversed_same {a : State k} {F : Fin (k+1) × Bool → Bool} (hF : Closed a a F) : reversed (fun y => F (y,false)) a = reversed (fun y => F (y,true)) a := by
  funext z
  change turnIf (F (z,false)) (a z) = turnIf (F (z,true)) (a z)
  by_cases hs : Single (a z)
  · rw [hF _ _ (.stay z hs hs)]
  · rw [turn_pair hs,turn_pair hs]

/-- The sum of a function on the sites to the left of a site. -/
def leftSum {M : Type*} [AddCommMonoid M] (t : Fin (k+1) → M) (y : Fin (k+1)) : M := ∑ z, if z < y then t z else 0

section Sums
variable {M : Type*} [AddCommMonoid M] {t t' : Fin (k+1) → M} {x : Fin k}

theorem leftSum_succ (t : Fin (k+1) → M) (x : Fin k) : leftSum t x.succ = leftSum t x.castSucc+t x.castSucc := by
  have h : ∀ z : Fin (k+1), (if z < x.succ then t z else 0) = (if z < x.castSucc then t z else 0)+if z = x.castSucc then t z else 0 := fun z => by
    by_cases h₁ : z < x.castSucc
    · rw [ite_eq_left h₁,ite_eq_left (h₁.trans (Fin.castSucc_lt_succ)),ite_eq_right h₁.ne,add_zero]
    · by_cases h₂ : z = x.castSucc
      · rw [ite_eq_right h₁,ite_eq_left h₂,zero_add,ite_eq_left (h₂ ▸ Fin.castSucc_lt_succ)]
      · rw [ite_eq_right h₁,ite_eq_right h₂,add_zero,ite_eq_right (fun h => h₂ (le_antisymm (Fin.le_castSucc_iff.mpr h) (not_lt.mp h₁)))]
  rw [leftSum,sum_congr rfl fun z _ => h z,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  rfl

/-- If two functions agree outside a bond and have the same sum on the bond, their sums on the left of a site agree unless the site is the second site of the bond. -/
theorem leftSum_bond (h : ∀ z, z ≠ x.castSucc → z ≠ x.succ → t z = t' z) (hs : t x.castSucc+t x.succ = t' x.castSucc+t' x.succ) {y : Fin (k+1)} (hy : y ≠ x.succ) :
    leftSum t y = leftSum t' y := by
  have hne : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
  have hd (t : Fin (k+1) → M) : leftSum t y = ∑ z ∈ (univ.erase x.castSucc).erase x.succ, (if z < y then t z else 0)+((if x.castSucc < y then t x.castSucc else 0)+if x.succ < y then t x.succ else 0) := by
    rw [leftSum,← sum_erase_add _ _ (mem_univ x.castSucc),← sum_erase_add (univ.erase x.castSucc) _ (mem_erase.mpr ⟨hne.symm,mem_univ x.succ⟩),add_assoc,add_comm (if x.succ < y then _ else _)]
  rw [hd t,hd t']
  congr 1
  · refine sum_congr rfl fun z hz => ?_
    rw [h z (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)]
  · by_cases h₁ : x.castSucc < y
    · have h₂ : x.succ < y := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp h₁) hy.symm
      rw [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left h₁,ite_eq_left h₂,hs]
    · have h₂ : ¬x.succ < y := fun h => h₁ (Fin.castSucc_lt_succ.trans h)
      rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₁,ite_eq_right h₂]

end Sums

/-- Twice the spin of a set on the left of a site, plus the spin of the site. -/
def middle (F : Fin (k+1) → Bool) (a : State k) (y : Fin (k+1)) : ℤ := 2*leftSum (fun z => part (F z) (a z)) y+twiceSpin (a y)

/-- The state before or after a step. -/
def beside (a b : State k) (s : Bool) : State k := if s then b else a

/-- The value of `middle` is equal for two joined spins of a closed set. -/
theorem middle_hop {a b : State k} {x : Fin k} (h : HopAt x a b) {F : Fin (k+1) × Bool → Bool} (hF : Closed a b F) {p q : Fin (k+1) × Bool} (hj : Joined a b p q) (hp : F p = true) :
    middle (fun y => F (y,p.2)) (beside a b p.2) p.1 = middle (fun y => F (y,q.2)) (beside a b q.2) q.1 := by
  have hb := hF.bond x
  have h₁ := hop_part _ _ _ _ h.2 _ _ _ _ hb
  obtain ⟨m₁,m₂,m₃,m₄⟩ := hop_middle _ _ _ _ h.2 _ _ _ _ hb
  have hs := hop_single _ _ _ _ h.2
  have h₂ : ∀ z, z ≠ x.castSucc → z ≠ x.succ → part (F (z,false)) (a z) = part (F (z,true)) (b z) := fun z h₃ h₄ => by
    have hz := h.1 z h₃ h₄
    by_cases hq : Single (a z)
    · rw [hF _ _ (.stay z hq (hz ▸ hq)),hz]
    · rw [part_pair hq,part_pair (hz ▸ hq)]
  have h₃ {y : Fin (k+1)} (hy : y ≠ x.succ) := leftSum_bond (t:=fun z => part (F (z,false)) (a z)) (t':=fun z => part (F (z,true)) (b z)) h₂ h₁ hy
  have moved {z : Fin k} (hz : ¬(Single (a z.castSucc) ↔ Single (b z.castSucc))) (hz' : ¬(Single (a z.succ) ↔ Single (b z.succ))) : z = x := by
    have k₁ : z.castSucc = x.castSucc ∨ z.castSucc = x.succ := by
      by_contra hh
      rw [not_or] at hh
      exact hz (by rw [h.1 _ hh.1 hh.2])
    have k₂ : z.succ = x.castSucc ∨ z.succ = x.succ := by
      by_contra hh
      rw [not_or] at hh
      exact hz' (by rw [h.1 _ hh.1 hh.2])
    rcases k₁ with k₁ | k₁
    · exact Fin.castSucc_injective _ k₁
    · rcases k₂ with k₂ | k₂
      · have e₁ := congrArg Fin.val k₁
        have e₂ := congrArg Fin.val k₂
        simp only [Fin.val_castSucc,Fin.val_succ] at e₁ e₂
        omega
      · exact Fin.succ_injective _ k₂
  cases hj with
  | stay y h₄ h₅ =>
    have hy₁ : y ≠ x.castSucc := fun hh => (hs.1.mp (hh ▸ h₄)) (hh ▸ h₅)
    have hy₂ : y ≠ x.succ := fun hh => (hs.2.mp (hh ▸ h₄)) (hh ▸ h₅)
    exact congrArg₂ (·+·) (congrArg (2*·) (h₃ hy₂)) (congrArg twiceSpin (h.1 y hy₁ hy₂))
  | right z h₄ h₅ h₆ h₇ =>
    obtain rfl := moved (by tauto) (by tauto)
    have e := h₃ (Fin.castSucc_lt_succ (i:=z)).ne
    change 2*leftSum (fun z => part (F (z,false)) (a z)) z.castSucc+twiceSpin (a z.castSucc) = 2*leftSum (fun z => part (F (z,true)) (b z)) z.succ+twiceSpin (b z.succ)
    rw [leftSum_succ,e,m₁ h₄ h₅ h₆ h₇]
    ring
  | left z h₄ h₅ h₆ h₇ =>
    obtain rfl := moved (by tauto) (by tauto)
    have e := h₃ (Fin.castSucc_lt_succ (i:=z)).ne
    change 2*leftSum (fun z => part (F (z,false)) (a z)) z.succ+twiceSpin (a z.succ) = 2*leftSum (fun z => part (F (z,true)) (b z)) z.castSucc+twiceSpin (b z.castSucc)
    rw [leftSum_succ,e,← m₂ h₄ h₅ h₆ h₇]
    ring
  | join z h₄ h₅ h₆ h₇ =>
    obtain rfl := moved (by tauto) (by tauto)
    change 2*leftSum (fun z => part (F (z,false)) (a z)) z.castSucc+twiceSpin (a z.castSucc) = 2*leftSum (fun z => part (F (z,false)) (a z)) z.succ+twiceSpin (a z.succ)
    rw [leftSum_succ,m₃ h₄ h₅ h₆ h₇ hp]
    ring
  | split z h₄ h₅ h₆ h₇ =>
    obtain rfl := moved (by tauto) (by tauto)
    change 2*leftSum (fun z => part (F (z,true)) (b z)) z.castSucc+twiceSpin (b z.castSucc) = 2*leftSum (fun z => part (F (z,true)) (b z)) z.succ+twiceSpin (b z.succ)
    rw [leftSum_succ,m₄ h₄ h₅ h₆ h₇ hp]
    ring

theorem middle_same {a : State k} {F : Fin (k+1) × Bool → Bool} (hF : Closed a a F) {p q : Fin (k+1) × Bool} (hj : Joined a a p q) :
    middle (fun y => F (y,p.2)) (beside a a p.2) p.1 = middle (fun y => F (y,q.2)) (beside a a q.2) q.1 := by
  have h₂ : (fun z => part (F (z,false)) (a z)) = fun z => part (F (z,true)) (a z) := funext fun z => by
    by_cases hq : Single (a z)
    · rw [hF _ _ (.stay z hq hq)]
    · rw [part_pair hq,part_pair hq]
  cases hj with
  | stay y h₄ h₅ =>
    change 2*leftSum (fun z => part (F (z,false)) (a z)) y+_ = 2*leftSum (fun z => part (F (z,true)) (a z)) y+_
    rw [h₂]
    rfl
  | right z h₄ h₅ h₆ h₇ => exact (h₇ h₄).elim
  | left z h₄ h₅ h₆ h₇ => exact (h₇ h₄).elim
  | join z h₄ h₅ h₆ h₇ => exact (h₆ h₄).elim
  | split z h₄ h₅ h₆ h₇ => exact (h₄ h₆).elim

end Kpz.Hubbard
