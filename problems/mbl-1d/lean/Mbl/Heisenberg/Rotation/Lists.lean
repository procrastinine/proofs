module

public import Mbl.Heisenberg.Rotation.Family
public import Mbl.Heisenberg.Trees.Config

/-!
# One-row tests

In addition to the ordered lists, test every single local comparison.
The interval, the scale and two binary strings specify a comparison
uniquely. The resulting count is exponential in the physical length
of the interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real

variable {b : Grid} {I : Span} {q l : ℕ}

namespace Key

def atSpan (b : Grid) (I : Span) : Finset (Key b) := by
  classical
  exact (((Icc 1 I.len) ×ˢ ((univ : Finset (Config b.volume)) ×ˢ univ)).image
    (fun z => (⟨z.1,I,z.2.1,z.2.2⟩ : Key b))).filter Key.Valid

@[simp] theorem mem_atSpan {g : Key b} : g ∈ atSpan b I ↔ g.Valid ∧ g.span = I := by
  classical
  rw [atSpan,mem_filter]
  constructor
  · rintro ⟨h,hg⟩
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact ⟨hg,rfl⟩
  rintro ⟨hg,rfl⟩
  exact ⟨mem_image.mpr ⟨(g.r,g.s,g.t),mem_product.mpr ⟨mem_Icc.mpr
    ⟨hg.positive,hg.scale⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,rfl⟩,hg⟩

theorem count_atSpan (hI : I.Valid b) : ((atSpan b I).card : ℝ) ≤ exp (3*b.B*I.len) := by
  let m := b.B * I.len
  let e (g : Key b) := (g.r,I.configCode g.s,I.configCode g.t)
  have he : Set.MapsTo e (atSpan b I) (↑(Icc 1 I.len ×ˢ
      (range (2^m) ×ˢ range (2^m))) : Set (ℕ × ℕ × ℕ)) := by
    intro g hg
    obtain ⟨hv,he⟩ := mem_atSpan.mp hg
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hv.positive,he ▸ hv.scale⟩,mem_product.mpr
      ⟨mem_range.mpr (Span.configCode_lt hI _),mem_range.mpr (Span.configCode_lt hI _)⟩⟩
  have hi : Set.InjOn e (atSpan b I) := by
    intro g hg k hk he
    obtain ⟨hr,hs,ht⟩ : g.r = k.r ∧ I.configCode g.s = I.configCode k.s ∧
      I.configCode g.t = I.configCode k.t := by simpa [e] using he
    obtain ⟨hv,he₁⟩ := mem_atSpan.mp hg
    obtain ⟨hv',he₂⟩ := mem_atSpan.mp hk
    exact Key.ext hr (he₁.trans he₂.symm)
      (Span.configCode_inj (he₁ ▸ hv.source) (he₂ ▸ hv'.source) hs)
      (Span.configCode_inj (he₁ ▸ hv.target) (he₂ ▸ hv'.target) ht)
  have hlen : (I.len : ℝ) ≤ exp m := by
    have hl : (I.len : ℝ) ≤ m := by exact_mod_cast Nat.le_mul_of_pos_left I.len b.Bpos
    linarith [Real.add_one_le_exp m]
  have hp : (2 : ℝ)^m ≤ exp m := by
    have hh : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) hh m
  refine (Nat.cast_le.mpr (card_le_card_of_injOn e he hi)).trans ?_
  rw [card_product,card_product,Nat.card_Icc,card_range]
  have h : I.len + 1 - 1 = I.len := by omega
  rw [h]
  push_cast
  refine (mul_le_mul hlen (mul_le_mul hp hp (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  unfold m
  push_cast
  ring

end Key

namespace Family

variable (A : Family b q)

/-- At coding length l include singletons only for roots of length l. -/
def lists (I : Span) (l : ℕ) : Finset (List (Key b)) :=
  A.tests I l ∪ if I.len = l then (Key.atSpan b I).image (fun g => [g]) else ∅

lemma mem_lists {u : List (Key b)} :
    u ∈ A.lists I l ↔ u ∈ A.tests I l ∨ I.len = l ∧
      ∃ g : Key b, g.Valid ∧ g.span = I ∧ [g] = u := by
  by_cases he : I.len = l <;> simp [lists,he,and_assoc]

lemma singleton {g : Key b} (hg : g.Valid) : [g] ∈ A.lists g.span g.span.len :=
  (A.mem_lists).mpr (.inr ⟨rfl,g,hg,rfl,rfl⟩)

theorem lists_count (hq : 3 ≤ q) (hI : I.Valid b) (hl : 1 ≤ l) :
    ((A.lists I l).card : ℝ) ≤ 2 * exp ((q : ℝ)*b.B*l) := by
  rw [lists,two_mul]
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (A.count I hI l hl) ?_
  split
  next he =>
    subst l
    refine (Nat.cast_le.mpr card_image_le).trans ((Key.count_atSpan hI).trans ?_)
    exact exp_le_exp.mpr (by gcongr; exact_mod_cast hq)
  next => simp [(exp_pos _).le]

theorem lists_valid (hq : 3 ≤ q) (hI : I.Valid b) (hl : 1 ≤ l)
    {u : List (Key b)} (hu : u ∈ A.lists I l) :
    I.len ≤ q*l ∧ u.length ≤ q*l ∧ Key.Ordered u ∧
      (∀ g ∈ u, g.Valid) ∧ (∀ g ∈ u, g.span.Within I) := by
  rcases (A.mem_lists).mp hu with h | ⟨he,g,hv,hg,rfl⟩
  · exact A.valid I hI l hl u h
  have hle : l ≤ q*l := Nat.le_mul_of_pos_left l (by omega)
  refine ⟨he ▸ hle,hl.trans hle,.inl (by simp),by simpa,?_⟩
  intro k hk
  rw [List.mem_singleton.mp hk,hg]
  exact ⟨le_rfl,le_rfl⟩

end Family

end Mbl.Heisenberg.Rotation
