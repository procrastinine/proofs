module

public import Mbl.Heisenberg.Trees.CodeSize

/-!
# Finite sets of scalar terms

Every full or pruned tree with prescribed support and weight injects
into the same set of short words. We also count the possible source
strings on that support, since they determine the intermediate labels
and hence the lists of energy differences.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset Packet

variable {b : Grid} {T : Tree b} {I J : Span}

def terms (b : Grid) (I : Span) (w : ℕ) : Set (Tree b) :=
  { T | T.Coded ∧ T.span = I ∧ T.weight = w }

lemma records_into (b : Grid) (I : Span) (w : ℕ) :
    Set.MapsTo (record start) (terms b I w) (words (16000*b.B*w)) := by
  rintro T ⟨h,_,rfl⟩
  exact mem_words h.record_size

lemma records_inj (b : Grid) (I : Span) (w : ℕ) :
    Set.InjOn (record start) (terms b I w) := by
  rintro T ⟨h,hI,_⟩ U ⟨h',hJ,_⟩ he
  exact h.record_inj h' (hI.trans hJ.symm) he

lemma finite_terms (b : Grid) (I : Span) (w : ℕ) : (terms b I w).Finite :=
  Set.Finite.of_injOn (records_into _ _ _) (records_inj _ _ _) (finite_toSet _)

def pool (b : Grid) (I : Span) (w : ℕ) : Finset (Tree b) :=
  (finite_terms b I w).toFinset

@[simp] lemma mem_pool {w : ℕ} :
    T ∈ pool b I w ↔ T.Coded ∧ T.span = I ∧ T.weight = w :=
  Set.Finite.mem_toFinset _

lemma card_pool (b : Grid) (I : Span) (w : ℕ) :
    (pool b I w).card ≤ 5^(16000*b.B*w) := by
  refine le_trans ?_ (card_words _)
  apply card_le_card_of_injOn (record start)
  · simpa only [pool,Set.Finite.coe_toFinset] using records_into b I w
  · simpa only [pool,Set.Finite.coe_toFinset] using records_inj b I w

open scoped Classical in
def full (b : Grid) (I : Span) (w : ℕ) := (pool b I w).filter Valid

lemma mem_full {w : ℕ} : T ∈ full b I w ↔ T.Valid ∧ T.span = I ∧ T.weight = w := by
  simp only [full,mem_filter,mem_pool]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.coded,h.2⟩,h.1⟩⟩

lemma exp_count {m n : ℕ} (h : m ≤ 5^n) : (m:ℝ) ≤ Real.exp (5*n) := by
  rw [mul_comm,Real.exp_nat_mul]
  exact (show (m:ℝ) ≤ 5^n by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 5]) _)

theorem card_full (b : Grid) (I : Span) (w : ℕ) :
    ((full b I w).card:ℝ) ≤ Real.exp (80000*b.B*w) := by
  classical
  have hh := exp_count ((card_filter_le (pool b I w) Valid).trans (card_pool b I w))
  unfold full
  convert hh using 2
  push_cast
  ring

def outputs (b : Grid) (I : Span) : Finset (Config b.volume) :=
  (univ : Finset (Config b.volume)).image (mask (I.sites b))

lemma mem_outputs (I : Span) (s : Config b.volume) :
    mask (I.sites b) s ∈ outputs b I := mem_image.mpr ⟨s,mem_univ _,rfl⟩

lemma outputs_mask {s : Config b.volume} (hs : s ∈ outputs b I) :
    mask (I.sites b) s = s := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hs
  exact Key.mask_idem _ _

lemma card_outputs (h : I.Valid b) : (outputs b I).card ≤ 2^(b.B*I.len) := by
  refine (card_le_card_of_injOn (I.configCode (b := b))
    (t := Finset.range (2^(b.B*I.len))) ?_ ?_).trans (card_range _).le
  · exact fun s _ => mem_range.mpr (I.configCode_lt h s)
  · exact fun s hs t ht => Span.configCode_inj (outputs_mask hs) (outputs_mask ht)

/-- Equality of strings at every physical site of the indicated cells. -/
def Agree (I : Span) (s t : Config b.volume) : Prop :=
  ∀ i : ↥b.volume, i.val ∈ I.sites b → s i = t i

namespace Agree

variable {s t : Config b.volume}

lemma smaller (h : Agree I s t) (hw : J.Within I) : Agree J s t :=
  fun i hi => h i (hw.sites_subset b hi)

lemma masked (h : Agree I s t) : mask (I.sites b) s = mask (I.sites b) t := by
  funext i
  by_cases hi : i.val ∈ I.sites b
  · simp [mask,hi,h i hi]
  · simp [mask,hi]

lemma shifted (h : Agree I s t) (δ : Config b.volume) : Agree I (xor s δ) (xor t δ) :=
  fun i hi => by simp only [xor,h i hi]

lemma endpoint (h : Agree I s t) (U : Tree b) (a : Bool) :
    Agree I (U.endpoint s a) (U.endpoint t a) := by
  cases a
  · exact h
  · exact h.shifted U.shift

lemma key (h : Agree I s t) (U : Tree b) (l r : Bool) : U.key I l r s = U.key I l r t := by
  have hh := h.smaller (I.corner_within l r)
  simp only [Tree.key,Key.transition,hh.masked,(hh.shifted U.shift).masked]

end Agree

lemma Coded.keys_agree (h : T.Coded) {s t : Config b.volume} (he : Agree T.span s t) :
    T.keys s = T.keys t := by
  induction h generalizing s t with
  | leaf | stop => rfl
  | @comm X Y o _ _ _ _ _ _ _ ihx ihy =>
    rw [keys,keys,ihx ((he.smaller (X.span.within_join_left Y.span)).endpoint Y (!o)),
      ihy ((he.smaller (X.span.within_join_right Y.span)).endpoint X o)]
  | @inv0 X J l r hx hm _ ihx =>
    change Agree J s t at he
    rw [keys,keys,he.key X l r,ihx (he.smaller (hm.within hx.span))]
  | @inv1 X Y J l r a hx hm _ ha _ ihx ihy =>
    change Agree J s t at he
    rw [keys,keys,he.key X l r,ihx (he.smaller (hm.within hx.span)),
      ihy ((he.smaller ha.inside).endpoint X a)]
  | @inv2 X Y Z J l r a c hx hm _ ha _ hc _ ihx ihy ihz =>
    change Agree J s t at he
    rw [keys,keys,he.key X l r,ihx (he.smaller (hm.within hx.span)),
      ihy ((he.smaller ha.inside).endpoint X a),ihz ((he.smaller hc.inside).endpoint X c)]

theorem Coded.keys_mask (h : T.Coded) (s : Config b.volume) :
    T.keys (mask (T.span.sites b) s) = T.keys s :=
  h.keys_agree fun i hi => by simp [mask,hi]

end Mbl.Heisenberg.Rotation.Tree
