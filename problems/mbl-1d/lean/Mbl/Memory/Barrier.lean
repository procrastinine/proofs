module

public import Mbl.Memory.Interaction
public import Mbl.Memory.Protection

/-!
# Exact propagation barriers

A region whose active degrees of freedom are separated by a frozen
boundary has dynamics independent of the exterior. Diagonal interaction
terms can still see the boundary. The strength, state space and matrix
entries of the interactions on either side are arbitrary.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

variable {I : Type*} {σ : I → Type*} {S T U : Finset I}
    {A B X Y : Op σ} {D : Config σ → ℝ}

theorem OnSites.smul (h : OnSites S A) (c : ℂ) : OnSites S (c • A) where
  support x y he := h.support x y fun hx => he (by simp [Matrix.smul_apply, hx])
  fixed g hg x y := by simp only [Matrix.smul_apply, h.fixed g hg]

variable [DecidableEq I] [Fintype I] [∀ i, DecidableEq (σ i)]

omit [DecidableEq I] in
theorem onSites_diagonal
    (h : ∀ x y, (∀ i ∈ S, x i = y i) → D x = D y) : OnSites S (realDiag D) where
  support x y he := by
    by_cases hn : x = y
    · subst y
      exact fun _ _ => rfl
    · exact (he (Matrix.diagonal_apply_ne _ hn)).elim
  fixed g hg x y := by
    have he : relabel g x = relabel g y ↔ x = y := (Equiv.piCongrRight g).injective.eq_iff
    have hd : D (relabel g x) = D x := h _ _ fun i hi => hg i hi _
    simp [realDiag, Matrix.diagonal_apply, he, hd]

variable [∀ i, Nonempty (σ i)]

/-- If changes in `S` can only be detected in `U`, the diagonal energy
splits into a part on `U` and a part independent of `S`. -/
theorem split_energy (h : Influence D S U) :
    ∃ d e : Config σ → ℝ, realDiag D = realDiag d + realDiag e ∧
      OnSites U (realDiag d) ∧ OnSites (Finset.univ \ S) (realDiag e) := by
  let x₀ : Config σ := Classical.choice inferInstance
  let f : Config σ → Config σ := patch S (fun i => x₀ i)
  let e : Config σ → ℝ := fun x => D (f x)
  let d : Config σ → ℝ := fun x => D x - e x
  refine ⟨d, e, ?_, onSites_diagonal ?_, onSites_diagonal ?_⟩
  · rw [realDiag, realDiag, realDiag, Matrix.diagonal_add]
    congr 1
    funext x
    simp [d]
  · intro x y hxy
    refine h x (f x) (patch_outside _ _ _) y (f y) (patch_outside _ _ _) hxy ?_
    intro i hi
    simp only [f, patch, hxy i hi]
  · intro x y hxy
    have he : f x = f y := by
      funext i
      by_cases hi : i ∈ S
      · simp [f, patch, hi]
      · have h := hxy i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
        simp [f, patch, hi, h]
    simp only [e, he]

variable [∀ i, Fintype (σ i)]

/-- A commuting decomposition with overlap permitted on a classical
boundary. The diagonal terms can interact with the boundary from both
sides. No transverse interaction touches it. -/
theorem barrier_split (h : Influence D S U) (hsu : S ⊆ U) (hut : Disjoint U T)
    (ha : OnSites S A) (hb : OnSites T B) (hah : A.IsHermitian) (hbh : B.IsHermitian) :
    ∃ K L : Op σ, realDiag D + (A + B) = K + L ∧ K.IsHermitian ∧ L.IsHermitian ∧
      Commute K L ∧ OnSites U K ∧ OnSites (Finset.univ \ S) L := by
  have hst := hut.mono_left hsu
  have hts : T ⊆ Finset.univ \ S := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hst hi⟩
  have hsc : Disjoint S (Finset.univ \ S) :=
    Finset.disjoint_left.mpr fun _ hi hm => (Finset.mem_sdiff.mp hm).2 hi
  obtain ⟨d, e, he, hd, he'⟩ := split_energy h
  refine ⟨realDiag d + A, realDiag e + B, ?_, (realDiag_hermitian d).add hah,
    (realDiag_hermitian e).add hbh, ?_, hd.add (ha.mono hsu), he'.add (hb.mono hts)⟩
  · rw [he]
    abel
  · have hde : Commute (realDiag d) (realDiag e) := by
      rw [Commute, SemiconjBy, realDiag, realDiag, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp [mul_comm]
    exact (hde.add_right (hd.commute hb hut)).add_left
      ((ha.commute he' hsc).add_right (ha.commute hb hst))

/-- Zero propagation through the frozen boundary at all times and all
coupling strengths. Both observables can be arbitrary local matrices. -/
theorem barrier_commute (h : Influence D S U) (hsu : S ⊆ U) (hut : Disjoint U T)
    (ha : OnSites S A) (hb : OnSites T B) (hah : A.IsHermitian) (hbh : B.IsHermitian)
    (hx : OnSites S X) (hy : OnSites T Y) (t : ℝ) :
    Commute (orbit (realDiag D + (A + B)) X t) Y := by
  obtain ⟨K, L, he, hk, hl, hkl, hku, hls⟩ := barrier_split h hsu hut ha hb hah hbh
  have hcs : Disjoint (Finset.univ \ S) S :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  have h0 := commuting_split hk.isSelfAdjoint hl.isSelfAdjoint hkl
    (hku.commute hy hut) (hls.commute hx hcs) t
  rw [(hx.commute hy (hut.mono_left hsu)).eq, sub_self, norm_zero] at h0
  rw [he]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- A decomposition into arbitrary Hermitian terms on the two sides,
without an a priori grouping of the terms. -/
theorem barrier_terms {L : Type*} [Fintype L] {F : L → Op σ}
    (h : Influence D S U) (hsu : S ⊆ U) (hut : Disjoint U T)
    (hf : ∀ l, (F l).IsHermitian)
    (hside : ∀ l, F l ≠ 0 → OnSites S (F l) ∨ OnSites T (F l))
    (hx : OnSites S X) (hy : OnSites T Y) (t : ℝ) :
    Commute (orbit (realDiag D + ∑ l, F l) X t) Y := by
  classical
  let s := Finset.univ.filter (fun l => OnSites S (F l))
  let u := Finset.univ.filter (fun l => ¬ OnSites S (F l))
  have h1 : OnSites S (∑ l ∈ s, F l) :=
    onSites_sum s fun _ hl => (Finset.mem_filter.mp hl).2
  have h2 : OnSites T (∑ l ∈ u, F l) := by
    refine onSites_sum u fun l hl => ?_
    by_cases hz : F l = 0
    · rw [hz]
      exact onSites_zero _
    · exact (hside l hz).resolve_left (Finset.mem_filter.mp hl).2
  have he : (∑ l ∈ s, F l) + ∑ l ∈ u, F l = ∑ l, F l :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← he]
  exact barrier_commute h hsu hut h1 h2 (sum_hermitian hf s) (sum_hermitian hf u) hx hy t

end ProductSystem
end Mbl.Memory
