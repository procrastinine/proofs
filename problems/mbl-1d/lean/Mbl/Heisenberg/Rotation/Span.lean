module

public import Mbl.Heisenberg.Rotation.Preparation

/-!
# Intervals, transitions and local energy comparisons

We use closed integer intervals for the cells and open-left integer
intervals for the corresponding physical sites. A transition is recorded
by a pair of local spin strings with a fixed exterior value.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset

/-- Cell interval. Only valid intervals are used in the expansion. -/
@[ext] structure Span where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

namespace Span

variable {b : Grid} {I J : Span}

def len (I : Span) := (I.hi-I.lo+1).toNat

def Valid (I : Span) (b : Grid) := 1 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ b.n

def cells (I : Span) := Finset.Icc I.lo I.hi

def sites (I : Span) (b : Grid) := b.span I.lo I.hi

def Within (I J : Span) := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

def Meets (I J : Span) := I.lo ≤ J.hi ∧ J.lo ≤ I.hi

def join (I J : Span) : Span := ⟨min I.lo J.lo, max I.hi J.hi⟩

def expand (I : Span) (b : Grid) (r : ℕ) : Span :=
  ⟨max 1 (I.lo-r), min b.n (I.hi+r)⟩

/-- Origin of an initial interaction at cell k. -/
def initial (b : Grid) (k : ℤ) := (⟨k,k⟩ : Span).expand b R

/-- Every contributing bare energy term has support in this collar. -/
def base (I : Span) (b : Grid) := I.expand b (2*R)

/-- Final extent of the two telescoping sums in an inverse. -/
def outer (I : Span) (b : Grid) := I.expand b (I.len + 2*R)

def corner (I : Span) (l r : Bool) : Span :=
  ⟨I.lo + (if l then 1 else 0), I.hi - (if r then 1 else 0)⟩

def residue (I : Span) := I.lo % ((4 + 4*R : ℤ) * I.len)

@[simp] lemma mem_cells {x : ℤ} : x ∈ I.cells ↔ I.lo ≤ x ∧ x ≤ I.hi := mem_Icc

@[simp] lemma mem_sites {x : ℤ} :
    x ∈ I.sites b ↔ x ∈ b.volume ∧ I.lo ≤ b.cell x ∧ b.cell x ≤ I.hi := b.mem_span

@[simp] lemma cells_card (I : Span) : I.cells.card = I.len := by
  rw [cells,Int.card_Icc,len]
  omega

lemma sites_card (h : I.Valid b) : (I.sites b).card ≤ b.B*I.len :=
  b.span_card I.lo I.hi h.2.1

lemma Valid.len_pos (h : I.Valid b) : 1 ≤ I.len := by
  unfold Valid at h
  unfold len
  omega

lemma Valid.len_le (h : I.Valid b) : I.len ≤ b.n := by
  unfold Valid at h
  unfold len
  omega

lemma Valid.expand (h : I.Valid b) (r : ℕ) : (I.expand b r).Valid b := by
  unfold Span.expand Valid at *
  dsimp
  omega

lemma initial_valid {k : ℤ} (hk : k ∈ b.cells) : (initial b k).Valid b :=
  Valid.expand (I := ⟨k,k⟩) ⟨(b.mem_cells.mp hk).1,le_rfl,(b.mem_cells.mp hk).2⟩ _

lemma initial_sites (b : Grid) (k : ℤ) : (initial b k).sites b = b.around k R := by
  ext i
  rw [mem_sites,b.mem_around]
  refine and_congr_right fun hi => ?_
  have hc := b.mem_cells.mp (b.cell_mem hi)
  simp only [initial,expand]
  omega

lemma Within.trans {K : Span} (h : I.Within J) (h' : J.Within K) : I.Within K :=
  ⟨h'.1.trans h.1,h.2.trans h'.2⟩

lemma Within.cells_subset (h : I.Within J) : I.cells ⊆ J.cells :=
  Icc_subset_Icc h.1 h.2

lemma Within.sites_subset (h : I.Within J) (b : Grid) : I.sites b ⊆ J.sites b := by
  intro i hi
  obtain ⟨hv,hl,hr⟩ := mem_sites.mp hi
  exact mem_sites.mpr ⟨hv,h.1.trans hl,hr.trans h.2⟩

lemma Valid.within_expand (h : I.Valid b) (r : ℕ) : I.Within (I.expand b r) := by
  simp only [Within, Span.expand]
  unfold Valid at h
  omega

lemma Valid.join (h : I.Valid b) (h' : J.Valid b) : (I.join J).Valid b := by
  simp only [Valid, Span.join] at *
  omega

lemma within_join_left (I J : Span) : I.Within (I.join J) :=
  ⟨min_le_left _ _,le_max_left _ _⟩

lemma within_join_right (I J : Span) : J.Within (I.join J) :=
  ⟨min_le_right _ _,le_max_right _ _⟩

lemma corner_within (I : Span) (l r : Bool) : (I.corner l r).Within I := by
  simp only [Within,corner]
  split_ifs <;> omega

end Span

variable {b : Grid} {Λ : Finset ℤ}

def xor (x y : Config Λ) : Config Λ := fun i => Bool.xor (x i) (y i)

/-- Zero extension of the string on a physical subset. -/
def mask (S : Finset ℤ) (x : Config Λ) : Config Λ :=
  fun i => if i.val ∈ S then x i else false

def active (b : Grid) (δ : Config b.volume) : Finset ℤ :=
  (univ.filter fun i : ↥b.volume => δ i).image fun i => b.cell i.val

lemma mem_active {δ : Config b.volume} {j : ℤ} :
    j ∈ active b δ ↔ ∃ i : ↥b.volume, δ i = true ∧ b.cell i.val = j := by
  simp [active]

@[simp] lemma xor_cancel_left (x y : Config Λ) : xor x (xor x y) = y := by
  funext i
  simp [xor]

@[simp] lemma xor_cancel_right (x y : Config Λ) : xor (xor x y) y = x := by
  funext i
  simp [xor]

lemma xor_comm (x y : Config Λ) : xor x y = xor y x := by
  funext i
  exact Bool.xor_comm _ _

lemma xor_assoc (x y z : Config Λ) : xor (xor x y) z = xor x (xor y z) := by
  funext i
  exact Bool.xor_assoc _ _ _

/-- The perturbative order, rectangle and strings of a tested difference. -/
@[ext] structure Key (b : Grid) where
  r : ℕ
  span : Span
  s : Config b.volume
  t : Config b.volume
  deriving DecidableEq

namespace Key

def transition (b : Grid) (r : ℕ) (I : Span) (s δ : Config b.volume) : Key b :=
  ⟨r,I,mask (I.sites b) s, mask (I.sites b) (xor s δ)⟩

def change (g : Key b) := active b (xor g.s g.t)

end Key

end Mbl.Heisenberg.Rotation

