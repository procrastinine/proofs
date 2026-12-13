import Kpz.Profile.ScatterHighest

/-!
# A paired cyclic span

Place the two orders of a product in separate copies of the same
auxiliary space. A pair of operators preserves the paired span if it
takes each pair of vectors in that span to another one. We record the
closure properties used to transfer adjoints and then construct a
unitary whenever the paired span has equal Gram forms and full domain.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

abbrev RelationSpace (ι : Type) := Submodule ℂ ((ι → ℂ) × (ι → ℂ))

def Related (R : RelationSpace ι) (X Y : Matrix ι ι ℂ) : Prop :=
  ∀ p ∈ R, (X *ᵥ p.1, Y *ᵥ p.2) ∈ R

namespace Related

variable {R : RelationSpace ι} {X Y A B : Matrix ι ι ℂ}

lemma add (h : Related R X Y) (g : Related R A B) : Related R (X + A) (Y + B) := by
  intro p hp
  rw [add_mulVec, add_mulVec]
  exact R.add_mem (h p hp) (g p hp)

lemma sub (h : Related R X Y) (g : Related R A B) : Related R (X - A) (Y - B) := by
  intro p hp
  rw [sub_mulVec, sub_mulVec]
  exact R.sub_mem (h p hp) (g p hp)

lemma mul (h : Related R X Y) (g : Related R A B) : Related R (X * A) (Y * B) := by
  intro p hp
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact h (A *ᵥ p.1, B *ᵥ p.2) (g p hp)

lemma smul (c : ℂ) (h : Related R X Y) : Related R (c • X) (c • Y) := by
  intro p hp
  rw [smul_mulVec, smul_mulVec]
  exact R.smul_mem c (h p hp)

lemma zero : Related R 0 0 := by
  intro p _
  rw [zero_mulVec, zero_mulVec]
  exact R.zero_mem

lemma one : Related R 1 1 := by
  intro p hp
  rw [one_mulVec, one_mulVec]
  exact hp

lemma sum {Z W : d → Matrix ι ι ℂ} (h : ∀ i, Related R (Z i) (W i)) :
    Related R (∑ i, Z i) (∑ i, W i) := by
  intro p hp
  rw [sum_mulVec, sum_mulVec]
  have he := R.sum_mem (t := univ) fun i _ => h i p hp
  convert he using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end Related

def RelatesBlocks (R : RelationSpace ι) (X Y : Matrix d d (Matrix ι ι ℂ)) : Prop :=
  ∀ i j, Related R (X i j) (Y i j)

namespace RelatesBlocks

variable {R : RelationSpace ι} {X Y A B : Matrix d d (Matrix ι ι ℂ)}

lemma add (h : RelatesBlocks R X Y) (g : RelatesBlocks R A B) :
    RelatesBlocks R (X + A) (Y + B) :=
  fun i j => (h i j).add (g i j)

lemma sub (h : RelatesBlocks R X Y) (g : RelatesBlocks R A B) :
    RelatesBlocks R (X - A) (Y - B) :=
  fun i j => (h i j).sub (g i j)

lemma mul (h : RelatesBlocks R X Y) (g : RelatesBlocks R A B) :
    RelatesBlocks R (X * A) (Y * B) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Related.sum fun k => (h i k).mul (g k j)

lemma smul (c : ℂ) (h : RelatesBlocks R X Y) : RelatesBlocks R (c • X) (c • Y) :=
  fun i j => (h i j).smul c

lemma one : RelatesBlocks R (1 : Matrix d d (Matrix ι ι ℂ)) 1 := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    exact Related.one
  rw [Matrix.one_apply_ne h]
  exact Related.zero

end RelatesBlocks

def EqualGram (R : RelationSpace ι) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, star p.1 ⬝ᵥ q.1 = star p.2 ⬝ᵥ q.2

def FullDomain (R : RelationSpace ι) : Prop :=
  ∀ x, ∃ y, (x, y) ∈ R

theorem graph_unitary {R : RelationSpace ι} (hg : EqualGram R) (hd : FullDomain R) :
    ∃ U : unitaryGroup ι ℂ, ∀ p ∈ R, U.val *ᵥ p.1 = p.2 := by
  choose y hy using fun i : ι => hd (Pi.single i 1)
  let V : Matrix ι ι ℂ := Matrix.of fun i j => y j i
  have h (p : (ι → ℂ) × (ι → ℂ)) (hp : p ∈ R) : Vᴴ *ᵥ p.2 = p.1 := by
    funext i
    change star (y i) ⬝ᵥ p.2 = p.1 i
    rw [← hg _ (hy i) p hp]
    simp
  have he : Vᴴ * V = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, mulVec_single_one, one_mulVec]
    exact h _ (hy i)
  refine ⟨⟨V, Matrix.mem_unitaryGroup_iff'.mpr he⟩, fun p hp => ?_⟩
  change V *ᵥ p.1 = p.2
  rw [← h p hp, mulVec_mulVec, mul_eq_one_comm.mp he, one_mulVec]

lemma related_intertwines {R : RelationSpace ι} (hd : FullDomain R)
    {U : Matrix ι ι ℂ} (hu : ∀ p ∈ R, U *ᵥ p.1 = p.2)
    {X Y : Matrix ι ι ℂ} (hr : Related R X Y) : U * X = Y * U := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨y, hy⟩ := hd (Pi.single i 1)
  have h : U *ᵥ Pi.single i 1 = y := hu _ hy
  rw [← mulVec_mulVec, ← mulVec_mulVec, h]
  exact hu _ (hr _ hy)

end Kpz.Profile.Scatter
