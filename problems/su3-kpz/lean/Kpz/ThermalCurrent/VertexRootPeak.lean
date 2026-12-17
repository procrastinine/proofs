import Kpz.ThermalCurrent.VertexRootUnique

/-!
# Exposed grade-one roots are long

Maximize a first linear functional on all grade-one roots and break
ties with a second functional that vanishes on no Levi root. Repeat
the procedure among the long grade-one roots. A common orientation
makes both maximizers highest in the adjoint representation. For the
second one this uses the far endpoint of each root string, which is
again long. Hence the two maximizers coincide.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


variable {i j : J} {f g μ : L → ℝ} {A : One d} {p : Prop}

structure Peak (R : RootBasis V L J) (ω f g : L → ℝ) (p : Prop) (i : J) : Prop where
  grade : ω ⬝ᵥ R.rootWeight i = 1
  norm : p → R.rootWeight i ⬝ᵥ R.rootWeight i = 2
  maximal : ∀ j, ω ⬝ᵥ R.rootWeight j = 1 → (p → R.rootWeight j ⬝ᵥ R.rootWeight j = 2) →
    f ⬝ᵥ R.rootWeight j ≤ f ⬝ᵥ R.rootWeight i ∧
    (f ⬝ᵥ R.rootWeight j = f ⬝ᵥ R.rootWeight i → g ⬝ᵥ R.rootWeight j ≤ g ⬝ᵥ R.rootWeight i)

lemma peak_exists (hl : ∃ j, ω ⬝ᵥ R.rootWeight j = 1 ∧ R.rootWeight j ⬝ᵥ R.rootWeight j = 2)
    (f g : L → ℝ) (p : Prop) : ∃ i, Peak R ω f g p i := by
  classical
  let S := univ.filter fun i => ω ⬝ᵥ R.rootWeight i = 1 ∧
    (p → R.rootWeight i ⬝ᵥ R.rootWeight i = 2)
  obtain ⟨j,hj,hj'⟩ := hl
  obtain ⟨k,hk,hm⟩ := S.exists_max_image (fun i => f ⬝ᵥ R.rootWeight i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,fun _ => hj'⟩⟩
  obtain ⟨i,hi,hn⟩ :=
    (S.filter fun i => f ⬝ᵥ R.rootWeight i = f ⬝ᵥ R.rootWeight k).exists_max_image
      (fun i => g ⬝ᵥ R.rootWeight i) ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨_,hi,hi'⟩ := mem_filter.mp hi
  refine ⟨i,hi,hi',fun l hl hl' => ?_⟩
  have hs : l ∈ S := mem_filter.mpr ⟨mem_univ _,hl,hl'⟩
  rw [he]
  exact ⟨hm _ hs,fun eq => hn _ (mem_filter.mpr ⟨hs,eq⟩)⟩

def upward (f g μ : L → ℝ) := 0 < f ⬝ᵥ μ ∨ f ⬝ᵥ μ = 0 ∧ 0 < g ⬝ᵥ μ

lemma orientation (h : g ⬝ᵥ μ ≠ 0) : upward f g μ ∨ upward f g (-μ) := by
  simp only [upward,dotProduct_neg,neg_eq_zero,neg_pos]
  rcases lt_trichotomy 0 (f ⬝ᵥ μ) with hf | hf | hf
  · exact Or.inl (Or.inl hf)
  · rcases lt_or_gt_of_ne h with hg | hg
    · exact Or.inr (Or.inr ⟨hf.symm,hg⟩)
    exact Or.inl (Or.inr ⟨hf.symm,hg⟩)
  exact Or.inr (Or.inl hf)

lemma Peak.kill [Nonempty J] (q : Peak R ω f g p i) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (ha : A ∈ lieImage V) (ha' : R.AdjointWeight A μ)
    (hb : adM A Aᴴ = R.linearH μ) (hg : ω ⬝ᵥ μ = 0) (hp : 0 < μ ⬝ᵥ μ)
    (hu : upward f g μ) : adM A (R.E i) = 0 := by
  by_contra hn
  obtain ⟨k,j,hk,hj,hp'⟩ : ∃ (k : ℕ) (j : J), 0 < k ∧
      R.rootWeight j = R.rootWeight i + (k:ℝ) • μ ∧
      (p → R.rootWeight j ⬝ᵥ R.rootWeight j = 2) := by
    by_cases ht : p
    · obtain ⟨k,j,hk,hj,hh⟩ := reflect_long h hc q.grade (q.norm ht) ha ha' hb hg hp hn
      exact ⟨k,j,hk,hj,fun _ => hh⟩
    obtain ⟨j,hj⟩ := grade_one h.positive.ne' hc (lieImage_ad ha (R.root i)) hn
      (ad_weight ha' (R.adjoint_raise i)) (by rw [dotProduct_add,hg,q.grade,zero_add])
    exact ⟨1,j,by decide,by rw [hj,Nat.cast_one,one_smul,add_comm],fun h => (ht h).elim⟩
  have hgj : ω ⬝ᵥ R.rootWeight j = 1 := by
    rw [hj,dotProduct_add,dotProduct_smul,hg,smul_zero,q.grade,add_zero]
  obtain ⟨hf,ht⟩ := q.maximal j hgj hp'
  simp only [hj,dotProduct_add,dotProduct_smul,smul_eq_mul] at hf ht
  rcases hu with hu | ⟨hu,hu'⟩
  · exact (lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr hk) hu)).not_ge hf
  exact (lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr hk) hu')).not_ge
    (ht (by rw [hu,mul_zero,add_zero]))

lemma Peak.up_or_down [Nonempty J] (q : Peak R ω f g p i) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (δ : J) :
    ((ω ⬝ᵥ R.rootWeight δ = 1 ∨ upward f g (R.rootWeight δ)) →
      adM (R.E δ) (R.E i) = 0) ∧
    (ω ⬝ᵥ R.rootWeight δ = 0 → upward f g (-R.rootWeight δ) →
      adM (R.F δ) (R.E i) = 0) := by
  constructor
  · intro he
    rcases hc δ with hg | hg
    · exact q.kill h hc (R.root δ) (R.adjoint_raise δ) (h.coroot δ) hg
        (square_positive R δ) (he.resolve_left (by rw [hg]; norm_num))
    by_contra hn
    have hm := grade_bracket (R.linearH_eig ω δ) (R.linearH_eig ω i)
    exact hn (outside_grade h.positive.ne' hc (lieImage_ad (R.root δ) (R.root i)) hm (by
      rw [show R.values ω δ = 1 from hg,show R.values ω i = 1 from q.grade]
      norm_num))
  intro hg hu
  have he : adM (R.F δ) (R.F δ)ᴴ = R.linearH (-R.rootWeight δ) := by
    rw [show (R.F δ)ᴴ = R.E δ from Matrix.conjTranspose_conjTranspose _,ad_skew,h.coroot]
    simp only [RootBasis.linearH,Pi.neg_apply,Complex.ofReal_neg,neg_smul,sum_neg_distrib]
  exact q.kill h hc (R.F_mem δ) (R.adjoint_lower δ) he
    (by rw [dotProduct_neg,hg,neg_zero]) (by rw [neg_dotProduct,dotProduct_neg,neg_neg]; exact square_positive R δ) hu

theorem peak_long [Nonempty J] {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}
    (h : RootFrame U ρ)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (hg : ∀ δ, g ⬝ᵥ U.rootWeight δ ≠ 0) (q : Peak U ω f g False i) :
    U.rootWeight i ⬝ᵥ U.rootWeight i = 2 := by
  obtain ⟨j,q'⟩ := peak_exists hl f g True
  have he : i = j := by
    apply common_highest h
    intro δ
    have hi := q.up_or_down h hc δ
    have hj := q'.up_or_down h hc δ
    rcases hc δ with hd | hd
    · rcases orientation (f:=f) (hg δ) with hu | hu
      · exact Or.inl ⟨hi.1 (Or.inr hu),hj.1 (Or.inr hu)⟩
      exact Or.inr ⟨hi.2 hd hu,hj.2 hd hu⟩
    exact Or.inl ⟨hi.1 (Or.inl hd),hj.1 (Or.inl hd)⟩
  rw [he]
  exact q'.norm trivial

end Branching
end Kpz.ThermalCurrent
