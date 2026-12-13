module

public import Quench.FK.Twist

/-!
# Involutive seams and winding clusters

Each visited seam edge contributes one factor of the involution, in
either direction. A closed path has the nonidentity product exactly when
it crosses the seam an odd number of times. The number of such clusters,
rather than the number of odd paths, sets the change in weight.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {V E C : Type*}

/-- A nontrivial colour permutation of order two. -/
structure Seam (C : Type*) where
  g : Equiv.Perm C
  square : g * g = 1
  ne : g ≠ 1

namespace Seam

variable (s : Seam C) (ends : E → V × V) (χ : E → Bool) (ω : Finset E)

/-- The location of the seam is given by the edge indicator χ. -/
def twist (e : E) : Equiv.Perm C := if χ e then s.g else 1

def odd (x : V) := Walk ends (s.twist χ) ω x x s.g

theorem inv : s.g⁻¹ = s.g := inv_eq_of_mul_eq_one_right s.square

theorem twice (a : C) : s.g (s.g a) = a := by
  rw [← Equiv.Perm.mul_apply, s.square, Equiv.Perm.one_apply]

theorem path {x y : V} {p : Equiv.Perm C}
    (h : Walk ends (s.twist χ) ω x y p) : p = 1 ∨ p = s.g := by
  induction h with
  | edge he => unfold twist; split <;> simp
  | refl x => exact Or.inl rfl
  | symm _ ih => rcases ih with rfl | rfl <;> simp [s.inv]
  | trans _ _ ih ik =>
    rcases ih with rfl | rfl <;> rcases ik with rfl | rfl <;> simp [s.square]

theorem odd_mono {ω η : Finset E} (h : ω ⊆ η) {x : V} (hx : s.odd ends χ ω x) :
    s.odd ends χ η x := Walk.mono hx h

theorem odd_link {x y : V} (h : links ends ω x y) (hx : s.odd ends χ ω x) :
    s.odd ends χ ω y := by
  obtain ⟨p, hp⟩ := Walk.exists_of_connected (s.twist χ) h
  have he := hp.symm.trans (Walk.trans hx hp)
  rcases s.path _ _ _ hp with rfl | rfl
  · simpa [odd] using he
  · simpa [odd, s.inv, s.square] using he

theorem odd_iff {x y : V} (h : links ends ω x y) :
    s.odd ends χ ω x ↔ s.odd ends χ ω y :=
  ⟨s.odd_link ends χ ω h, s.odd_link ends χ ω ((links ends ω).symm' h)⟩

theorem odd_out (x : V) :
    s.odd ends χ ω (Quotient.mk (links ends ω) x).out ↔ s.odd ends χ ω x :=
  s.odd_iff ends χ ω (Quotient.eq.mp (Quotient.out_eq _))

theorem fixed_iff (k : Quotient (links ends ω)) (a : C) :
    Walk.fixed ends (s.twist χ) ω k a ↔ (s.odd ends χ ω k.out → s.g a = a) := by
  refine ⟨fun h hk => h _ hk, fun ha p hp => ?_⟩
  rcases s.path _ _ _ hp with rfl | rfl
  · exact one_smul _ _
  · exact ha hp

variable [Fintype C] [Fintype V]

def fixedCount := ∑ a : C, if s.g a = a then (1 : ℝ) else 0

def winding :=
  (univ.filter fun k : Quotient (links ends ω) => s.odd ends χ ω k.out).card

omit [Fintype C] in
theorem winding_pos {x : V} (h : s.odd ends χ ω x) : 0 < s.winding ends χ ω :=
  card_pos.mpr ⟨Quotient.mk (links ends ω) x, mem_filter.mpr
    ⟨mem_univ _, (s.odd_out ends χ ω x).mpr h⟩⟩

omit [Fintype C] in
/-- The geometric input for equality is that every odd path reaches
the marked cluster. -/
theorem winding_one {x : V} (h : s.odd ends χ ω x)
    (hjoin : ∀ y, s.odd ends χ ω y → links ends ω y x) :
    s.winding ends χ ω = 1 := by
  apply card_eq_one.mpr
  refine ⟨Quotient.mk (links ends ω) x, ?_⟩
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun hk => ?_, fun hk => hk ▸ (s.odd_out ends χ ω x).mpr h⟩
  exact (Quotient.out_eq k).symm.trans (Quotient.eq.mpr (hjoin _ hk))

omit [Fintype V] in
theorem choices (k : Quotient (links ends ω)) :
    Walk.choices ends (s.twist χ) ω C k =
      if s.odd ends χ ω k.out then s.fixedCount else q C := by
  by_cases h : s.odd ends χ ω k.out
  · simp [Walk.choices, s.fixed_iff, h, fixedCount]
  simp [Walk.choices, s.fixed_iff, h, q]

theorem partition [Nonempty C] :
    Walk.partition ends (s.twist χ) ω C =
      q C ^ components (links ends ω) * (s.fixedCount / q C) ^ s.winding ends χ ω := by
  rw [Walk.partition, show components (links ends ω) =
    Fintype.card (Quotient (links ends ω)) from Nat.card_eq_fintype_card,
    ← card_univ, ← prod_const, winding, ← prod_const, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [s.choices]
  split
  · exact (mul_div_cancel₀ _ (by simp [q, Fintype.card_ne_zero] : q C ≠ 0)).symm
  rw [mul_one]

variable [DecidableEq V]

/-- A centred, seam-invariant mark of conditional mean m on the fixed
colours can only contribute on a cluster with odd winding. -/
theorem mark (x : V) (f : C → ℝ) (m : ℝ) (hf : ∑ a, f a = 0)
    (hinv : ∀ a, f (s.g a) = f a)
    (hm : (∑ a, if s.g a = a then f a else 0) = m * s.fixedCount) :
    Walk.total ends (s.twist χ) ω (fun c => f (c x)) =
      (if s.odd ends χ ω x then m else 0) * Walk.partition ends (s.twist χ) ω C := by
  apply Walk.total_mark
  have he (a : C) : f (Walk.along ends (s.twist χ) ω x a) = f a := by
    rcases s.path _ _ _ (Walk.along_spec ends (s.twist χ) ω x) with h | h
    · rw [h, Equiv.Perm.one_apply]
    rw [h, hinv]
  by_cases hx : s.odd ends χ ω x
  · simpa [s.choices, s.fixed_iff, s.odd_out, hx, he] using hm
  simp [s.fixed_iff, s.odd_out, hx, he, hf]

end Seam

end Quench.FK
