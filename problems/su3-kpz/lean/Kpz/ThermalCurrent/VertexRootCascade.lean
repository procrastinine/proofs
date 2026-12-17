import Kpz.ThermalCurrent.VertexRootPeak

/-!
# Construction of two coverings by orthogonal roots

Choose a root at the required end of the chamber, then continue
among grade-one roots perpendicular to the choices so far. Each
choice is exposed and therefore long. Any root discarded at that
step is one positive Levi step from the selected root. Reversing
the end of the chamber gives the second covering.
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


variable {dual : Bool} {u : L → ℝ} {i j : J} [Nonempty J]

lemma difference (h : RootFrame R ρ) (hne : i ≠ j)
    (hp : 0 < R.rootWeight i ⬝ᵥ R.rootWeight j) :
    ∃ δ, R.rootWeight δ + R.rootWeight i = R.rootWeight j ∨
      R.rootWeight δ + R.rootWeight j = R.rootWeight i := by
  by_contra! he
  have hi (δ : J) : R.N i δ j = 0 := by
    by_contra hn
    exact (he δ).1 ((add_comm _ _).trans (RootBasis.weight_add hn).symm)
  have hj (δ : J) : R.N j δ i = 0 := by
    by_contra hn
    exact (he δ).2 ((add_comm _ _).trans (RootBasis.weight_add hn).symm)
  have hz : adM (R.F i) (R.E j) = 0 := by
    rw [RootBrackets.F,R.mixed i j hne]
    simp only [hi,hj,Complex.ofReal_zero,zero_smul,zero_add,sum_const_zero]
  have hh := R.norm_identity i j
  rw [hz,ms_zero,zero_sub] at hh
  have hle := mul_nonpos_of_nonneg_of_nonpos h.positive.le
    (neg_nonpos.mpr (ms_nonneg (adM (R.E i) (R.E j))))
  rw [hh] at hle
  exact (not_lt_of_ge hle)
    (mul_pos (ms_pos (h.faithful i)) (mul_pos hp (ms_pos (h.faithful j))))

def side (dual : Bool) (u : L → ℝ) := if dual then u else -u

lemma choice (h : RootFrame R ρ) (hu : ∀ δ, 0 < u ⬝ᵥ R.rootWeight δ)
    (hi : ω ⬝ᵥ R.rootWeight i = 1) (hj : ω ⬝ᵥ R.rootWeight j = 1)
    (hp : 0 < R.rootWeight i ⬝ᵥ R.rootWeight j)
    (he : side dual u ⬝ᵥ R.rootWeight j ≤ side dual u ⬝ᵥ R.rootWeight i) :
    j = i ∨ ∃ δ, ω ⬝ᵥ R.rootWeight δ = 0 ∧ Shift R.rootWeight dual δ i j := by
  by_cases hne : i = j
  · exact Or.inl hne.symm
  obtain ⟨δ,hδ|hδ⟩ := difference h hne hp
  · rw [← hδ,dotProduct_add] at hj he
    refine Or.inr ⟨δ,by linarith,?_⟩
    cases dual
    · exact hδ
    change u ⬝ᵥ R.rootWeight δ + _ ≤ _ at he
    linarith [hu δ]
  rw [← hδ,dotProduct_add] at hi he
  refine Or.inr ⟨δ,by linarith,?_⟩
  cases dual
  · have hn : side false u ⬝ᵥ R.rootWeight δ < 0 := by
      change -u ⬝ᵥ R.rootWeight δ < 0
      rw [neg_dotProduct]
      exact neg_neg_of_pos (hu δ)
    linarith
  exact hδ

def Within (R : RootBasis V L J) (ω : L → ℝ) (dual : Bool) (T : Finset J) (j : J) :=
  ∃ i ∈ T, j = i ∨ ∃ δ, ω ⬝ᵥ R.rootWeight δ = 0 ∧ Shift R.rootWeight dual δ i j

structure PartialCover (R : RootBasis V L J) (ω : L → ℝ) (dual : Bool) (T : Finset J) : Prop where
  grade : ∀ i ∈ T, ω ⬝ᵥ R.rootWeight i = 1
  long : ∀ i ∈ T, R.rootWeight i ⬝ᵥ R.rootWeight i = 2
  orth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R.rootWeight i ⬝ᵥ R.rootWeight j = 0
  reach : ∀ j, ω ⬝ᵥ R.rootWeight j = 1 →
    (∃ i ∈ T, 0 < R.rootWeight i ⬝ᵥ R.rootWeight j) → Within R ω dual T j

def priority (R : RootBasis V L J) (T : Finset J) := -(∑ i ∈ T, R.rootWeight i)

variable {T : Finset J}

lemma PartialCover.off (q : PartialCover R ω dual T) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hj : ω ⬝ᵥ R.rootWeight j = 1) (hne : ¬ Within R ω dual T j) :
    priority R T ⬝ᵥ R.rootWeight j = 0 := by
  rw [priority,neg_dotProduct,sum_dotProduct,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i hi
  apply le_antisymm _ (nonnegative h hc (q.grade i hi) hj)
  exact le_of_not_gt (fun hp => hne (q.reach j hj ⟨i,hi,hp⟩))

lemma PartialCover.perp (q : PartialCover R ω dual T) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hj : ω ⬝ᵥ R.rootWeight j = 1) (hp : 0 ≤ priority R T ⬝ᵥ R.rootWeight j) :
    ∀ i ∈ T, R.rootWeight i ⬝ᵥ R.rootWeight j = 0 := by
  rw [priority,neg_dotProduct,sum_dotProduct,neg_nonneg] at hp
  have hn (i : J) (hi : i ∈ T) := nonnegative h hc (q.grade i hi) hj
  exact fun i hi => le_antisymm ((single_le_sum hn hi).trans hp) (hn i hi)

variable {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}

lemma extend_cover (q : PartialCover U ω dual T) (h : RootFrame U ρ)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (hj : ω ⬝ᵥ U.rootWeight j = 1) (hne : ¬ Within U ω dual T j) :
    ∃ T' : Finset J, PartialCover U ω dual T' ∧ T.card < T'.card := by
  classical
  obtain ⟨u,hu⟩ := h.chamber
  have hs (δ : J) : side dual u ⬝ᵥ U.rootWeight δ ≠ 0 := by
    cases dual
    · change -u ⬝ᵥ U.rootWeight δ ≠ 0
      rw [neg_dotProduct]
      exact neg_ne_zero.mpr (hu δ).ne'
    exact (hu δ).ne'
  obtain ⟨i,hi⟩ := peak_exists hl (priority U T) (side dual u) False
  have hn := peak_long h hc hl hs hi
  have hp := (hi.maximal j hj False.elim).1
  rw [q.off h hc hj hne] at hp
  have ho := q.perp h hc hi.grade hp
  have hnot : i ∉ T := fun he => by linarith [ho i he]
  refine ⟨insert i T,⟨?_,?_,?_,?_⟩,by rw [card_insert_of_notMem hnot]; omega⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl | hm
    · exact hi.grade
    exact q.grade k hm
  · intro k hk
    rcases mem_insert.mp hk with rfl | hm
    · exact hn
    exact q.long k hm
  · intro k hk l ht hkl
    rcases mem_insert.mp hk with hek | hkm <;> rcases mem_insert.mp ht with hel | hlm
    · exact (hkl (hek.trans hel.symm)).elim
    · rw [hek,dotProduct_comm]
      exact ho l hlm
    · rw [hel]; exact ho k hkm
    exact q.orth k hkm l hlm hkl
  intro k hk ht
  by_cases hw : Within U ω dual T k
  · obtain ⟨r,hr,he⟩ := hw
    exact ⟨r,mem_insert_of_mem hr,he⟩
  obtain ⟨r,hr,hr'⟩ := ht
  rcases mem_insert.mp hr with hr | hr
  · subst r
    have hzero : priority U T ⬝ᵥ U.rootWeight i = 0 := by
      rw [priority,neg_dotProduct,sum_dotProduct,neg_eq_zero]
      exact sum_eq_zero ho
    have he := (hi.maximal k hk False.elim).2 ((q.off h hc hk hw).trans hzero.symm)
    exact ⟨i,mem_insert_self _ _,choice h (fun a => hu a) hi.grade hk hr' he⟩
  exact (hw (q.reach k hk ⟨r,hr,hr'⟩)).elim

theorem cover (h : RootFrame U ρ)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
    (dual : Bool) :
    ∃ (I : Type) (_ : Fintype I) (Γ : LongRoots I L), Nonempty (Cover U.rootWeight ω Γ dual) := by
  classical
  let A := {T : Finset J | PartialCover U ω dual T}
  have he : (∅ : Finset J) ∈ A := by
    refine ⟨by simp,by simp,by simp,?_⟩
    simp
  obtain ⟨T,hT,hmax⟩ := Set.exists_max_image A Finset.card (Set.toFinite A) ⟨_,he⟩
  change PartialCover U ω dual T at hT
  let Γ : LongRoots T L :=
    ⟨fun i => U.rootWeight i,fun i => hT.long i i.2,
      fun i j hne => hT.orth i i.2 j j.2 (fun he => hne (Subtype.ext he))⟩
  refine ⟨T,inferInstance,Γ,⟨Subtype.val,fun i => rfl,fun i => hT.grade i i.2,?_⟩⟩
  intro j hj
  have hw : Within U ω dual T j := by
    by_contra hn
    obtain ⟨T',ht',hlt⟩ := extend_cover hT h hc hl hj hn
    exact hlt.not_ge (hmax _ ht')
  obtain ⟨i,hi,hs⟩ := hw
  exact ⟨⟨i,hi⟩,hs⟩

end Branching
end Kpz.ThermalCurrent
