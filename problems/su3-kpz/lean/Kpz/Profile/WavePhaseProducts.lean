module

public import Kpz.Profile.WavePhaseSeparated

/-!
# Bounds for products of phase derivatives

A variation of an ordered product is the sum of terms with just one
varied factor. Consequently each term uses the overlap at the moving
point only once, regardless of the length of the list. This is why
the estimate on the overlap of two lines suffices for every order.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

variable {ι F : Type*} [NormedRing F] [NormedAlgebra ℂ F] [NormOneClass F]
  {z : ι → ℂ} {K : ι → ℝ} {X R : ι → F} {M D : ℝ} {s : ℂ}
  {A : Finset ι} {l : List ι}

private lemma gap_bound (hm : 1 ≤ M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M)
    {v : ι} (hv : v ∈ A) (hl : ∀ i ∈ l, i ∈ A) : ‖(gap z v l)⁻¹‖ ≤ M := by
  cases l with
  | nil => simpa [gap] using hm
  | cons u l => exact hz v hv u (hl u (by simp))

theorem B_bound (hm : 1 ≤ M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M)
    (hr : ∀ i ∈ A, ‖R i‖ ≤ K i) (hl : ∀ i ∈ l, i ∈ A) :
    ‖B z R l‖ ≤ M^l.length * (l.map K).prod := by
  induction l with
  | nil => simp [B,denominator]
  | cons v l ih =>
    have hv := hl v (by simp)
    have htl := fun i hi => hl i (List.mem_cons_of_mem v hi)
    have hh := hr v hv
    rw [B_cons,norm_smul,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    refine (mul_le_mul (gap_bound hm hz hv htl) ((norm_mul_le _ _).trans
      (mul_le_mul hh (ih htl) (norm_nonneg _) ((norm_nonneg _).trans hh)))
      (norm_nonneg _) (zero_le_one.trans hm)).trans_eq ?_
    ring

omit [NormOneClass F] in
private lemma B_telescope (z : ι → ℂ) (X R : ι → F) (v : ι) (l : List ι) (s : ℂ) :
    s • (B z X (v::l) - B z R (v::l)) =
      (gap z v l)⁻¹ • ((s • (X v - R v)) * B z R l +
        X v * (s • (B z X l - B z R l))) := by
  rw [B_cons,B_cons,← smul_sub,smul_comm,smul_mul_assoc,mul_smul_comm,← smul_add,
    sub_mul,mul_sub]
  congr 2
  abel

theorem B_bound_change (hm : 1 ≤ M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M)
    (hr : ∀ i ∈ A, ‖R i‖ ≤ K i) (hx : ∀ i ∈ A, ‖X i‖ ≤ K i)
    (hd : ∀ i ∈ A, ‖s • (X i - R i)‖ ≤ D * K i)
    (hl : ∀ i ∈ l, i ∈ A) :
    ‖s • (B z X l - B z R l)‖ ≤ l.length * D * M^l.length * (l.map K).prod := by
  induction l with
  | nil => simp [B]
  | cons v l ih =>
    have hv := hl v (by simp)
    have htl := fun i hi => hl i (List.mem_cons_of_mem v hi)
    have h1 := hd v hv
    have h2 := hx v hv
    rw [B_telescope,norm_smul,List.length_cons,List.map_cons,List.prod_cons,pow_succ,
      Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul (gap_bound hm hz hv htl) ((norm_add_le _ _).trans
      (add_le_add ((norm_mul_le _ _).trans (mul_le_mul h1 (B_bound hm hz hr htl)
        (norm_nonneg _) ((norm_nonneg _).trans h1))) ((norm_mul_le _ _).trans
        (mul_le_mul h2 (ih htl) (norm_nonneg _) ((norm_nonneg _).trans h2)))))
      (norm_nonneg _) (zero_le_one.trans hm)).trans_eq ?_
    ring

omit [NormOneClass F] [NormedAlgebra ℂ F] in
private lemma map_sum_bound {f : List ι → F} {L : List (List ι)}
    (h : ∀ l ∈ L, ‖f l‖ ≤ D) :
    ‖(L.map f).sum‖ ≤ L.length * D := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*D)]
    exact (norm_add_le _ _).trans (add_le_add (h l (by simp))
      (ih fun m hm => h m (List.mem_cons_of_mem _ hm)))

omit [NormOneClass F] in
private lemma map_sum_change (f g : List ι → F) (L : List (List ι)) (s : ℂ) :
    s • ((L.map f).sum - (L.map g).sum) =
      (L.map fun l => s • (f l - g l)).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_sub_add_comm,smul_add,ih]

private lemma length_of_orders (A : Finset ι) :
    A.toList.permutations'.length = A.card.factorial := by
  rw [← (List.permutations_perm_permutations' A.toList).length_eq,
    List.length_permutations,Finset.length_toList]

theorem observable_bound (L : F →L[ℂ] ℂ) (hm : 1 ≤ M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M)
    (hr : ∀ i ∈ A, ‖R i‖ ≤ K i) :
    ‖observable z L R A‖ ≤
      ‖L‖ * (A.card.factorial * (M^A.card * ∏ i ∈ A, K i)) := by
  rw [observable,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  rw [total,symm,← length_of_orders]
  apply map_sum_bound
  intro l hl
  have hp := List.mem_permutations'.mp hl
  have hb := B_bound hm hz hr (l := l) fun i hi => Finset.mem_toList.mp (hp.mem_iff.mp hi)
  rwa [hp.length_eq,Finset.length_toList,(hp.map K).prod_eq,Finset.prod_map_toList] at hb

theorem observable_bound_change (L : F →L[ℂ] ℂ) (hm : 1 ≤ M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M)
    (hr : ∀ i ∈ A, ‖R i‖ ≤ K i) (hx : ∀ i ∈ A, ‖X i‖ ≤ K i)
    (hd : ∀ i ∈ A, ‖s • (X i - R i)‖ ≤ D * K i) :
    ‖s * (observable z L X A - observable z L R A)‖ ≤
      ‖L‖ * (A.card.factorial * (A.card * D * M^A.card * ∏ i ∈ A, K i)) := by
  rw [observable,observable,← mul_sub,mul_left_comm,← map_sub,← smul_eq_mul s,← map_smul,
    norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  rw [total,total,symm,symm,map_sum_change,← length_of_orders]
  apply map_sum_bound
  intro l hl
  have hp := List.mem_permutations'.mp hl
  have hb := B_bound_change hm hz hr hx hd (l := l)
    fun i hi => Finset.mem_toList.mp (hp.mem_iff.mp hi)
  rwa [hp.length_eq,Finset.length_toList,(hp.map K).prod_eq,Finset.prod_map_toList] at hb

variable [StarRing F] [CStarRing F] [StarModule ℂ F] {E Q : F} {c t : ℝ} {w h : ℂ}

/-- Every ordered product uses the new overlap only to the power
`-1/2`. All the other overlaps are those of the original list. -/
theorem LinePair.moved_bound (hp : LinePair E Q c) (hn : Nearby w (point w h t))
    (ht : t ≠ 0) (hm : 1 ≤ M)
    (hw : ∀ i ∈ A, Separated w (z i) M ∧ Separated (point w h t) (z i) M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M)
    (hr : ∀ i ∈ A, ‖R i‖ ≤ K i) (L : F →L[ℂ] ℂ) :
    ‖(Complex.I * (t:ℂ))⁻¹ *
      (observable z L (moved z R w h t (c:ℂ) E Q) A - observable z L R A)‖ ≤
      (‖L‖ * A.card.factorial * A.card * (8*M*factorBound M*‖h‖) *
        (M * factorBound M^2)^A.card) * (cost c * ∏ i ∈ A, K i) := by
  let X := moved z R w h t (c:ℂ) E Q
  let K' := fun i => factorBound M ^ 2 * K i
  let D := 8 * M * factorBound M * ‖h‖ * cost c
  have hb : 1 ≤ factorBound M^2 := one_le_pow₀ (factorBound_one M)
  have hr' : ∀ i ∈ A, ‖R i‖ ≤ K' i := by
    intro i hi
    exact (hr i hi).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (hr i hi)) hb)
  have hx : ∀ i ∈ A, ‖X i‖ ≤ K' i := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := hw i hi
    exact (hp.conjugate_bound hn hi₁ hi₂ (R i)).trans
      (mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _))
  have hd : ∀ i ∈ A, ‖(Complex.I * (t:ℂ))⁻¹ • (X i - R i)‖ ≤ D * K' i := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := hw i hi
    have hm' := hi₁.pos
    have hb' := zero_le_one.trans (factorBound_one M)
    have hd' : 0 ≤ D := by unfold D cost; positivity
    exact (hp.quotient_bound hn hi₁ hi₂ (R i) ht rfl).trans
      (mul_le_mul_of_nonneg_left (hr' i hi) hd')
  refine (observable_bound_change L hm hz hr' hx hd).trans_eq ?_
  unfold D K'
  rw [Finset.prod_mul_distrib,Finset.prod_const,mul_pow]
  ring

end Kpz.Profile.PhaseWord
