import Kpz.Yangian.SupportedHeight

/-!
# A lowest root meeting two supported labels

Two supported nodes belong to a connected sum of simple roots.
For a single repeated label one may start at the highest root
instead. In either case choose a root of least height among those
of degree at least two below the starting root.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

lemma anti_ne (R : RootBasis V I J) (h : R.N a b c ≠ 0) : R.N b a c ≠ 0 :=
  fun e => h (by rw [R.anti,e,neg_zero])

lemma le_height (D : SimpleRoots R K) (f : K → ℕ) (a : J) : D.degree f a ≤ D.height a :=
  Finset.sum_le_sum fun i _ => by split <;> omega

lemma root_sum_all (D : SimpleRoots R K) (hV : 0 < V.cT) :
    ∃ a, ∀ i, D.m i a = 1 := by
  classical
  obtain ⟨i,hi⟩ := D.simple_positive
  let A := Finset.univ.filter fun s : Finset K => ∃ a, D.RootSum s a
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image A Finset.card
    ⟨{i},Finset.mem_filter.mpr ⟨mem_univ _,_,D.start hi⟩⟩
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hs).2
  by_cases he : s = Finset.univ
  · exact ⟨a, fun j => ha.included j (he.symm ▸ mem_univ _)⟩
  obtain ⟨j,hj,b,hb⟩ := ha.enlarge hV he
  have ht := hm _ (Finset.mem_filter.mpr ⟨mem_univ _,b,hb⟩)
  rw [Finset.card_insert_of_notMem hj] at ht
  omega

lemma distinct_pair (D : SimpleRoots R K) (hV : 0 < V.cT) (hi : 0 < f i)
    (hj : 0 < f j) (hd : i ≠ j) : ∃ a, (∀ k, D.m k a = 1) ∧ 2 ≤ D.degree f a := by
  classical
  obtain ⟨a,ha⟩ := D.root_sum_all hV
  refine ⟨a,ha,?_⟩
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun k => if 0 < f k then D.m k a else 0) (Finset.subset_univ ({i,j} : Finset K))
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hd] at ht
  simpa [hi,hj,ha,degree] using ht

structure MinimalPair (D : SimpleRoots R K) (f : K → ℕ) (γ : J) : Prop where
  two : D.degree f γ = 2
  split : ∀ a b, R.N a b γ ≠ 0 → D.degree f a = 1 ∧ D.degree f b = 1

theorem minimal_pair (D : SimpleRoots R K) (hV : 0 < V.cT)
    {x : J} (h : 2 ≤ D.degree f x) :
    ∃ γ, D.MinimalPair f γ ∧ ∀ i, D.m i γ ≤ D.m i x := by
  classical
  let A := Finset.univ.filter fun a => (∀ i, D.m i a ≤ D.m i x) ∧ 2 ≤ D.degree f a
  obtain ⟨γ,hγ,hm⟩ := Finset.exists_min_image A D.height
    ⟨x,Finset.mem_filter.mpr ⟨mem_univ _,fun _ => le_rfl,h⟩⟩
  obtain ⟨hg,hd⟩ := (Finset.mem_filter.mp hγ).2
  have hlt (a b) (he : R.N a b γ ≠ 0) : D.degree f a < 2 := by
    by_contra! hn
    have ht := hm _ (Finset.mem_filter.mpr ⟨mem_univ _,fun i => by
      have := D.sum _ _ _ he i
      have := hg i
      omega,hn⟩)
    rw [D.height_add he] at ht
    have := D.height_pos b
    omega
  have hs (a b) (he : R.N a b γ ≠ 0) :
      D.degree f a = 1 ∧ D.degree f b = 1 ∧ D.degree f γ = 2 := by
    have hi := hlt _ _ he
    have hj := hlt _ _ (anti_ne R he)
    have := D.degree_add f he
    omega
  rcases D.simple_or_lower hV γ with ⟨i,rfl⟩|⟨i,b,hb⟩
  · have hh := D.le_height f (D.α i)
    rw [D.height_one] at hh
    omega
  exact ⟨γ,⟨(hs _ _ hb).2.2,fun a b he => ⟨(hs a b he).1,(hs a b he).2.1⟩⟩,hg⟩

lemma MinimalPair.nonsimple (h : D.MinimalPair f γ) (i : K) : γ ≠ D.α i := by
  intro he
  have hh := D.le_height f γ
  rw [h.two,he,D.height_one] at hh
  omega

lemma MinimalPair.has_split (h : D.MinimalPair f γ) (hV : 0 < V.cT) :
    ∃ i b, R.N (D.α i) b γ ≠ 0 :=
  (D.simple_or_lower hV γ).resolve_left (fun ⟨i,hi⟩ => h.nonsimple i hi)

lemma degree_one (D : SimpleRoots R K) (h : D.degree f a = 1) :
    ∃ i, 0 < f i ∧ D.m i a = 1 ∧ ∀ j, 0 < f j → j ≠ i → D.m j a = 0 := by
  classical
  obtain ⟨i,hi,ha⟩ : ∃ i, 0 < f i ∧ 0 < D.m i a := by
    by_contra! hn
    have he : D.degree f a = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : 0 < f i
      · simp [hi,Nat.eq_zero_of_le_zero (hn i hi)]
      simp [hi]
    omega
  have hb := D.le_degree hi a
  refine ⟨i,hi,by omega,fun j hj hd => ?_⟩
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun k => if 0 < f k then D.m k a else 0) (Finset.subset_univ ({j,i} : Finset K))
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hd] at ht
  have hs : D.m j a + D.m i a ≤ D.degree f a := by simpa only [degree,ite_eq_left hj,ite_eq_left hi] using ht
  omega

end Kpz.Yangian.SimpleRoots

