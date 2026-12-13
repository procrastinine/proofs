module

public import Monitored.Radial

/-!
# Isolated annuli in an arbitrary integer metric

Choose a largest separated set at each scale. Every point of this
set that fails an isolation test supplies an extra point at the
next finer scale. The loss therefore telescopes.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

structure Distance (E : Type*) where
  δ : E → E → ℕ
  refl : ∀ x, δ x x = 0
  symm : ∀ x y, δ x y = δ y x
  tri : ∀ x y z, δ x z ≤ δ x y + δ y z

namespace Distance

variable {E : Type*} (d : Distance E)

def Separated (S : Finset E) (r : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ d.δ x y

theorem exists_net (S : Finset E) (r : ℕ) :
    ∃ U : Finset E, U ⊆ S ∧ d.Separated U r ∧
      ∀ V : Finset E, V ⊆ S → d.Separated V r → V.card ≤ U.card := by
  classical
  let F := S.powerset.filter fun U => d.Separated U r
  have he : ∅ ∈ F := mem_filter.mpr ⟨by simp, by simp [Separated]⟩
  obtain ⟨U,hU,h⟩ := F.exists_max_image Finset.card ⟨_,he⟩
  exact ⟨U, mem_powerset.mp (mem_filter.mp hU).1, (mem_filter.mp hU).2,
    fun V hV he' => h V (mem_filter.mpr ⟨mem_powerset.mpr hV,he'⟩)⟩

def net (S : Finset E) (r : ℕ) := (d.exists_net S r).choose

theorem subset (S : Finset E) (r : ℕ) : d.net S r ⊆ S := (d.exists_net S r).choose_spec.1

theorem separated (S : Finset E) (r : ℕ) : d.Separated (d.net S r) r :=
  (d.exists_net S r).choose_spec.2.1

theorem largest {S U : Finset E} {r : ℕ} (h : U ⊆ S) (he : d.Separated U r) :
    U.card ≤ (d.net S r).card := (d.exists_net S r).choose_spec.2.2 _ h he

/-- The larger gap leaves room for distinct scales to have disjoint supports. -/
def Clear (S : Finset E) (r R : ℕ) (x : E) :=
  ∀ y ∈ S, d.δ x y < r ∨ R ≤ 4 * d.δ x y

def isolated (S : Finset E) (r R : ℕ) : Finset E := by
  classical
  exact (d.net S R).filter (d.Clear S r R)

@[simp] theorem mem_isolated {S : Finset E} {r R : ℕ} {x : E} :
    x ∈ d.isolated S r R ↔ x ∈ d.net S R ∧ d.Clear S r R x := by
  classical
  simp [isolated]

/-- The extra point in each failed gap can be added simultaneously. -/
theorem extra_points {S P : Finset E} {r R : ℕ} (hr : 0 < r) (h : 4*r ≤ R)
    (hP : P ⊆ d.net S R) (hf : ∀ x ∈ P, ¬ d.Clear S r R x) :
    (d.net S R).card + P.card ≤ (d.net S r).card := by
  classical
  have hx (x : E) (hp : x ∈ P) : ∃ y ∈ S, r ≤ d.δ x y ∧ 4 * d.δ x y < R := by
    simpa [Clear, not_or] using hf x hp
  choose! f hmem hne hnear using hx
  have hfar (x : E) (hp : x ∈ P) (y : E) (hy : y ∈ d.net S R) : r ≤ d.δ (f x) y := by
    by_cases he : x = y
    · rw [d.symm, ← he]
      exact hne x hp
    have hdist := d.separated S R x (hP hp) y hy he
    have ht := d.tri x (f x) y
    have hh := hnear x hp
    omega
  have hdiff (x : E) (hp : x ∈ P) (y : E) (hq : y ∈ P) (he : x ≠ y) :
      r ≤ d.δ (f x) (f y) ∧ f x ≠ f y := by
    have hu := d.separated S R x (hP hp) y (hP hq) he
    have h₁ := hnear x hp
    have h₂ := hnear y hq
    have ht := d.tri x (f x) y
    have ht' := d.tri (f x) (f y) y
    rw [d.symm (f y) y] at ht'
    refine ⟨by omega, fun he' => ?_⟩
    rw [he'] at h₁
    rw [he', d.symm (f y) y] at ht
    omega
  have hi : Set.InjOn f P := by
    intro x hx' y hy he
    by_contra hn
    exact (hdiff x hx' y hy hn).2 he
  have hd : Disjoint (d.net S R) (P.image f) := by
    rw [disjoint_left]
    intro y hy hyy
    obtain ⟨x,hp,rfl⟩ := mem_image.mp hyy
    have hd₁ := hnear x hp
    have he : x ≠ f x := by
      intro hh
      have hn := hne x hp
      rw [← hh, d.refl] at hn
      omega
    have hdist := d.separated S R x (hP hp) (f x) hy he
    omega
  have hs : d.net S R ∪ P.image f ⊆ S :=
    union_subset (d.subset S R) (image_subset_iff.mpr hmem)
  rw [← card_image_of_injOn hi, ← card_union_of_disjoint hd]
  apply d.largest hs
  intro x hx' y hy he
  rcases mem_union.mp hx' with hx' | hx'
  · rcases mem_union.mp hy with hy | hy
    · exact le_trans (by omega : r ≤ R) (d.separated S R x hx' y hy he)
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [d.symm]
      exact hfar z hz x hx'
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
    rcases mem_union.mp hy with hy | hy
    · exact hfar z hz y hy
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact (hdiff z hz w hw (fun hzw => he (congrArg f hzw))).1

theorem count_step (S : Finset E) {r R : ℕ} (hr : 0 < r) (h : 4*r ≤ R) :
    2 * (d.net S R).card ≤ (d.net S r).card + (d.isolated S r R).card := by
  classical
  have hh := d.extra_points (P := (d.net S R).filter (fun y => ¬ d.Clear S r R y)) hr h
    (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  have h₁ := card_filter_add_card_filter_not (s := d.net S R) (d.Clear S r R)
  unfold isolated
  omega

def potential (S : Finset E) (B n : ℕ) :=
  ∑ j ∈ range n, (d.net S (B^(j+1))).card

def layer (S : Finset E) (B j : ℕ) : Finset (ℕ × E) :=
  {j} ×ˢ d.isolated S (B^j) (B^(j+1))

variable [DecidableEq E]

def tests (S : Finset E) (B n : ℕ) :=
  (range n).biUnion (d.layer S B)

@[simp] theorem mem_tests {S : Finset E} {B n : ℕ} {x : ℕ × E} :
    x ∈ d.tests S B n ↔ x.1 < n ∧ x.2 ∈ d.isolated S (B^x.1) (B^(x.1+1)) := by
  simp only [tests, layer, mem_biUnion, mem_range, mem_product, mem_singleton]
  simp

theorem card_tests (S : Finset E) (B n : ℕ) :
    (d.tests S B n).card = ∑ j ∈ range n, (d.isolated S (B^j) (B^(j+1))).card := by
  rw [tests, card_biUnion]
  · simp [layer]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    simp only [layer, mem_product, mem_singleton] at hx hy
    exact hij (hx.1.symm.trans hy.1)

theorem enough (S : Finset E) {B : ℕ} (hB : 4 ≤ B) (n : ℕ) :
    d.potential S B n + (d.net S (B^n)).card ≤
      (d.tests S B n).card + S.card := by
  rw [card_tests, potential]
  induction n with
  | zero => simpa using card_le_card (d.subset S 1)
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have hh := d.count_step S (r := B^n) (R := B^(n+1)) (pow_pos (by omega) _)
      (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hB)
    omega

def ringAt (B : ℕ) (x : ℕ × E) (z : E) : Prop :=
  2 * B^x.1 ≤ d.δ x.2 z ∧ 8 * d.δ x.2 z < B^(x.1+1)

theorem ring_disjoint {S : Finset E} {B n : ℕ} (hB : 4 ≤ B)
    {x y : ℕ × E} (hx : x ∈ d.tests S B n) (hy : y ∈ d.tests S B n) (hne : x ≠ y) (z : E) :
    ¬(d.ringAt B x z ∧ d.ringAt B y z) := by
  wlog he : y.1 ≤ x.1 generalizing x y
  · exact fun h => this hy hx hne.symm (le_of_not_ge he) h.symm
  obtain ⟨_,hx',hclear⟩ := (mem_tests d).mp hx |>.imp_right (mem_isolated d).mp
  obtain ⟨_,hy',_⟩ := (mem_tests d).mp hy |>.imp_right (mem_isolated d).mp
  intro h
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  have ht := d.tri x.2 y.2 z
  have hu := d.tri x.2 z y.2
  rw [d.symm z y.2] at hu
  rcases eq_or_lt_of_le he with hh | hh
  · rw [hh] at hy' h₄
    have hs := d.separated _ _ _ hx' _ hy' (fun h => hne (Prod.ext hh.symm h))
    omega
  · have hm := Nat.pow_le_pow_right (n := B) (by omega) (show y.1+1 ≤ x.1 from hh)
    have hm' := Nat.pow_le_pow_right (n := B) (by omega) (show x.1 ≤ x.1+1 by omega)
    rcases hclear y.2 (d.subset _ _ hy') with hu' | hu' <;> omega

theorem net_grows {S : Finset E} (x : E) (r : ℕ) :
    (d.net S r).card ≤ (d.net (insert x S) r).card :=
  d.largest ((d.subset _ _).trans (subset_insert _ _)) (d.separated _ _)

theorem net_grows_strict {S : Finset E} (x : E) (r : ℕ)
    (hx : x ∉ S) (hs : ∀ y ∈ S, r ≤ d.δ x y) :
    (d.net S r).card + 1 ≤ (d.net (insert x S) r).card := by
  have hn : x ∉ d.net S r := fun h => hx (d.subset S r h)
  rw [← card_insert_of_notMem hn]
  apply d.largest (insert_subset_insert x (d.subset S r))
  intro y hy z hz he
  rcases mem_insert.mp hy with hyx | hy₁
  · subst y
    exact hs z (d.subset _ _ (mem_of_mem_insert_of_ne hz he.symm))
  rcases mem_insert.mp hz with hzx | hz₁
  · subst z
    rw [d.symm]
    exact hs y (d.subset _ _ hy₁)
  exact d.separated _ _ y hy₁ z hz₁ he

theorem potential_grows {S : Finset E} (x : E) (B n k : ℕ) (hk : k ≤ n)
    (hx : x ∉ S) (hs : ∀ y ∈ S, B^k ≤ d.δ x y ∨ k = 0) (hp : 0 < B) :
    d.potential S B n + k ≤ d.potential (insert x S) B n := by
  rw [potential, potential, ← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico
    (fun j => (d.net (insert x S) (B^(j+1))).card) hk]
  rw [add_right_comm]
  apply add_le_add _ (sum_le_sum fun _ _ => d.net_grows _ _)
  have ht : ∑ _i ∈ range k, (1:ℕ) = k := by simp
  conv_lhs => rhs; rw [← ht]
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => d.net_grows_strict x _ hx (fun y hy => ?_)
  have hj' := mem_range.mp hj
  exact (Nat.pow_le_pow_right hp (show j+1 ≤ k from hj')).trans ((hs y hy).resolve_right (by omega))

end Distance

end Monitored.Row
