import Kpz.ThermalTransport.ColourNorm

/-!
# Ordered remainder terms

At a remainder pivot the unrestricted gates lie to its left, while
every marked site is at or to its right. An interval containing a
mark and a site from that prefix contains the pivot, so at most one
additional block must be excluded from the singleton projections.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Difference

variable {d n N J : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {P : Obs d n} {B S T : Finset (Fin n)} {L : List (Finset (Fin n))}
    {l m : ℕ} {i : Fin n}

def pivotSets (B : Finset (Fin n)) (i : Fin n) (J : ℕ) :=
  ((Ioi i \ B).powersetCard J).image (insert i)

theorem pivot_unmarked (hs : S ∈ (Ioi i \ B).powersetCard J) : i ∉ S :=
  fun h => lt_irrefl i (mem_Ioi.mp (mem_sdiff.mp ((mem_powersetCard.mp hs).1 h)).1)

theorem pivot_data (hi : i ∈ Bᶜ) (hs : S ∈ pivotSets B i J) :
    S.card = J+1 ∧ Disjoint (B ∪ Iio i) S ∧ ∀ j ∈ S, i ≤ j := by
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hs
  obtain ⟨hd',hc⟩ := mem_powersetCard.mp hd
  have hj (j) (h : j ∈ insert i D) : i ≤ j ∧ j ∉ B := by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨le_rfl,mem_compl.mp hi⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hd' h)
    exact ⟨(mem_Ioi.mp h₁).le,h₂⟩
  refine ⟨by rw [card_insert_of_notMem (pivot_unmarked hd),hc],
    disjoint_right.mpr ?_,fun j h => (hj j h).1⟩
  intro j h h'
  exact (mem_union.mp h').elim (hj _ h).2
    (fun h'' => (not_lt_of_ge (hj j h).1) (mem_Iio.mp h''))

theorem pivot_sum {W : Type*} [AddCommMonoid W] (B : Finset (Fin n)) (i : Fin n)
    (J : ℕ) (X : Finset (Fin n) → W) :
    ∑ S ∈ (Ioi i \ B).powersetCard J, X (insert i S) =
      ∑ S ∈ pivotSets B i J, X S := by
  symm
  refine Finset.sum_image ?_
  intro S hS T hT he
  have h := congrArg (fun D : Finset (Fin n) => D.erase i) he
  simpa only [erase_insert (pivot_unmarked hS),erase_insert (pivot_unmarked hT)] using h

theorem pivot_avoid (hp : Independent V P l univ L) (hi : i ∈ Bᶜ)
    (hs : S ∈ pivotSets B i J) (ht : T ∈ pivotSets B i J)
    (b) (hb : b ∈ L) (hd : Disjoint (insert i B) b)
    (hg : (S ∩ b).card + (T ∩ b).card = 1) : Disjoint (B ∪ Iio i) b := by
  have hm : ∃ j ∈ b, i ≤ j := by
    by_cases h₁ : 0 < (S ∩ b).card
    · obtain ⟨j,hj⟩ := card_pos.mp h₁
      exact ⟨j,(mem_inter.mp hj).2,(pivot_data hi hs).2.2 j (mem_inter.mp hj).1⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (T ∩ b).card by omega)
    exact ⟨j,(mem_inter.mp hj).2,(pivot_data hi ht).2.2 j (mem_inter.mp hj).1⟩
  obtain ⟨j,hj,hij⟩ := hm
  refine disjoint_left.mpr fun k hk hk' => ?_
  rcases mem_union.mp hk with hk | hk
  · exact disjoint_left.mp hd (mem_insert_of_mem hk) hk'
  exact disjoint_left.mp hd (mem_insert_self _ _) (hp.convex b hb hk' hj (mem_Iio.mp hk).le hij)


variable {α : Type} [Fintype α] [DecidableEq α] [NeZero d] {R : Gate α d}
    {Q : Fin N → Obs d n} {k : ℕ} {M μ θ : ℝ}

theorem rate_nonneg (hθ : 0 ≤ θ) : 0 ≤ rate θ := by unfold rate; linarith

/-- Two sites suffice to mark all renewal intervals meeting the observable.
This also applies to two cells of any fixed length, provided the interval
boundaries coincide with cell boundaries. -/
def Represented (B : Finset (Fin n)) (L : List (Finset (Fin n))) : Prop :=
  ∃ C : Finset (Fin n), C.card ≤ 2 ∧ ∀ b ∈ L, Disjoint C b → Disjoint B b

theorem Represented.small (hb : B.card ≤ 2) : Represented B L :=
  ⟨B,hb,fun _ _ h => h⟩

theorem order_terms_of_represented (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : Represented B L) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (a : Fin N) (hm : m ≤ J) :
    blockNorm P (∑ S ∈ Bᶜ.powersetCard m, mixed B S (power R (Q a) k)) ≤
      M*(rate θ)^k / 2^m * sqrt sumConstant := by
  obtain ⟨C,hC,hc'⟩ := hb
  refine marked_order (C := C) (E := B) hp hn hi (fun _ hs => (mem_powersetCard.mp hs).2)
    (fun _ _ _ _ b hb h _ => hc' b hb h) (by omega) h₀ (weight_nonneg hθ' hμ _ _) ha
    (mul_nonneg ((norm_nonneg _).trans hQ) (pow_nonneg (rate_nonneg hθ) _))
    _ (fun S _ => mixed_support hc (subset_refl _) S k a) ?_
  intro S hs U hu
  obtain ⟨hd,hs⟩ := mem_powersetCard.mp hs
  exact near_difference hc hθ hθ' hμ hQ
    (disjoint_right.mpr fun _ h => mem_compl.mp (hd h)) (by omega) hu k a

theorem pivot_terms_of_represented (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : Represented B L) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (a : Fin N) (hi' : i ∈ Bᶜ) :
    blockNorm P (∑ S ∈ (Ioi i \ B).powersetCard J, mixed (B ∪ Iio i) (insert i S) (power R (Q a) k)) ≤
      M*exp 1 / 2^(J+1) * sqrt sumConstant := by
  rw [pivot_sum B i J (fun S => mixed (B ∪ Iio i) S (power R (Q a) k))]
  obtain ⟨C,hC,hc'⟩ := hb
  have hcard : (insert i C).card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have hcover (b) (hb : b ∈ L) (hd : Disjoint (insert i C) b) : Disjoint (insert i B) b := by
    rw [disjoint_insert_left] at hd ⊢
    exact ⟨hd.1,hc' b hb hd.2⟩
  refine marked_order (C := insert i C) (E := B ∪ Iio i) hp hn hi
    (fun _ hs => (pivot_data hi' hs).1) (fun _ hs _ ht b hb hd =>
      pivot_avoid hi hi' hs ht b hb (hcover b hb hd))
    hcard h₀ (weight_nonneg hθ' hμ _ _) ha
    (mul_nonneg ((norm_nonneg _).trans hQ) (exp_pos _).le)
    _ (fun S _ => mixed_support hc subset_union_left S k a) ?_
  exact fun _ hs _ hu => far_difference hc hθ hθ' hμ hQ
    (pivot_data hi' hs).2.1 (pivot_data hi' hs).1.le hu k a

theorem order_terms (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : B.card ≤ 2) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (a : Fin N) (hm : m ≤ J) :
    blockNorm P (∑ S ∈ Bᶜ.powersetCard m, mixed B S (power R (Q a) k)) ≤
      M*(rate θ)^k / 2^m * sqrt sumConstant :=
  order_terms_of_represented hp hn hi hc hθ hθ' hμ hQ (Represented.small hb) h₀ ha a hm

theorem pivot_terms (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : B.card ≤ 2) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (a : Fin N) (hi' : i ∈ Bᶜ) :
    blockNorm P (∑ S ∈ (Ioi i \ B).powersetCard J, mixed (B ∪ Iio i) (insert i S) (power R (Q a) k)) ≤
      M*exp 1 / 2^(J+1) * sqrt sumConstant :=
  pivot_terms_of_represented hp hn hi hc hθ hθ' hμ hQ (Represented.small hb) h₀ ha a hi'

end Kpz.ThermalTransport.Difference
