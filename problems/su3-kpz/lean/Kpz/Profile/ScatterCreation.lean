import Kpz.Profile.ScatterTwoEigenvalues

/-!
# Generating rectangular modules by commuting entries

A highest vector of a rectangle has two blocks of colors. It suffices
to apply the entries transferring one color from the first block to
the second. Indeed their span of words on the highest vector is
stable under every generator, by commuting the generator through the
word. All the transfers commute with one another.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Scatter

structure Transfer (d a : ℕ) where
  src : Fin d
  dst : Fin d
  inside : src.val < a
  outside : a ≤ dst.val

namespace RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

def step (p : Transfer d a) := R.X p.src p.dst

lemma step_commute (p q : Transfer d a) : Commute (R.step p) (R.step q) := by
  have h₁ : p.src ≠ q.dst := fun e => by
    have := p.inside; rw [e] at this; exact this.not_ge q.outside
  have h₂ : q.src ≠ p.dst := fun e => by
    have := q.inside; rw [e] at this; exact this.not_ge p.outside
  have h := R.bracket p.src p.dst q.src q.dst
  rw [ite_eq_right h₁, ite_eq_right h₂, sub_zero] at h
  exact sub_eq_zero.mp h

def create (L : List (Transfer d a)) := (L.map R.step).prod *ᵥ R.ξ

lemma create_nil : R.create [] = R.ξ := by simp [create]

lemma create_cons (p : Transfer d a) (L : List (Transfer d a)) :
    R.create (p :: L) = R.step p *ᵥ R.create L := by
  rw [create, List.map_cons, List.prod_cons, ← mulVec_mulVec]
  rfl

def creations := Submodule.span ℂ (Set.range R.create)

lemma create_mem (L : List (Transfer d a)) : R.create L ∈ R.creations :=
  Submodule.subset_span ⟨L, rfl⟩

lemma step_mem (p : Transfer d a) {v : ι → ℂ} (hv : v ∈ R.creations) :
    R.step p *ᵥ v ∈ R.creations := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨L,rfl⟩ := h
    rw [← R.create_cons]
    exact R.create_mem _
  | zero => rw [mulVec_zero]; exact R.creations.zero_mem
  | add x y _ _ hx hy => rw [mulVec_add]; exact R.creations.add_mem hx hy
  | smul c x _ hx => rw [mulVec_smul]; exact R.creations.smul_mem _ hx

lemma act_create (L : List (Transfer d a)) (i j : Fin d) :
    R.X i j *ᵥ R.create L ∈ R.creations := by
  induction L generalizing i j with
  | nil =>
    rw [R.create_nil]
    have hξ : R.ξ ∈ R.creations := R.create_nil ▸ R.create_mem []
    by_cases hi : i.val < a
    · by_cases hj : j.val < a
      · rw [R.hw.inside j hj i]
        split_ifs
        · exact R.creations.smul_mem _ hξ
        exact R.creations.zero_mem
      exact R.step_mem ⟨i,j,hi,le_of_not_gt hj⟩ hξ
    rw [R.hw.outside i (le_of_not_gt hi) j]
    exact R.creations.zero_mem
  | cons p L ih =>
    have h := R.bracket i j p.src p.dst
    rw [R.create_cons, step, mulVec_mulVec, sub_eq_iff_eq_add.mp h,
      add_mulVec, sub_mulVec, ← mulVec_mulVec]
    refine R.creations.add_mem (R.creations.sub_mem ?_ ?_) (R.step_mem p (ih i j))
    · split_ifs
      · exact ih _ _
      rw [zero_mulVec]
      exact R.creations.zero_mem
    split_ifs
    · exact ih _ _
    rw [zero_mulVec]
    exact R.creations.zero_mem

lemma creations_stable : Stable R.creations R.X := by
  intro i j v hv
  induction hv using Submodule.span_induction with
  | mem v h => obtain ⟨L,rfl⟩ := h; exact R.act_create L i j
  | zero => rw [mulVec_zero]; exact R.creations.zero_mem
  | add x y _ _ hx hy => rw [mulVec_add]; exact R.creations.add_mem hx hy
  | smul c x _ hx => rw [mulVec_smul]; exact R.creations.smul_mem _ hx

theorem mem_creations (v : ι → ℂ) : v ∈ R.creations :=
  R.cyclic _ (R.create_nil ▸ R.create_mem []) R.creations_stable v

theorem creation_test {F : (ι → ℂ) →ₗ[ℂ] ℂ} (hf : F ≠ 0) :
    ∃ L, F (R.create L) ≠ 0 := by
  by_contra! h
  apply hf
  apply LinearMap.ext
  intro v
  have hk : R.creations ≤ LinearMap.ker F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, rfl⟩
    exact h L
  exact hk (R.mem_creations v)

end RectangleModule

end Kpz.Profile.Scatter
