module

public import Quench.Measurement.WindowVariance
public import Mathlib.Algebra.Field.GeomSum

/-!
# Summing the cost of end paths

The sites can form any finite abelian group. An interval follows a given
step in that group. We include every translate, allowing a window to
cross the seam of a ring.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open MeasureTheory

variable {G Ω : Type*} [AddCommGroup G] [Fintype G] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} {L : ℕ}

/-- Windows which might share an interior. -/
def near (L : ℕ) (a i j : G) : Prop :=
  ∃ k ∈ range L, j = i + k • a ∨ i = j + k • a

omit [Fintype G] in
theorem near_symm (a : G) (i j : G) : near L a i j → near L a j i :=
  fun ⟨k,hk,h⟩ => ⟨k,hk,h.symm⟩

theorem near_size (a i : G) [DecidableRel (near L a)] :
    ((univ.filter (near L a i)).card : ℝ) ≤ 2 * L := by
  classical
  let f (j : ℕ) := i + j • a
  let g (j : ℕ) := i - j • a
  have sub : univ.filter (near L a i) ⊆ (range L).image f ∪ (range L).image g := by
    intro k hk
    obtain ⟨j,hj,he⟩ := (mem_filter.mp hk).2
    rw [mem_union]
    rcases he with h|h
    · exact .inl (mem_image.mpr ⟨j,hj,h.symm⟩)
    · exact .inr (mem_image.mpr ⟨j,hj,sub_eq_iff_eq_add.mpr h⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  simp only [card_range, ← two_mul] at h
  exact_mod_cast h

/-- Squared input in one window, with a formula for all windows together. -/
def weight (L : ℕ) (a : G) (v : G → ℝ) (i : G) :=
  ∑ j ∈ range L, v (i + j • a)^2

theorem weight_sum (L : ℕ) (a : G) (v : G → ℝ) :
    ∑ i, weight L a v i = L * ∑ i, v i ^ 2 := by
  unfold weight
  rw [sum_comm]
  have he (j : ℕ) : ∑ i, v (i + j • a) ^ 2 = ∑ i, v i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (j • a)) (fun i => v i ^ 2)
  simp only [he, sum_const, card_range, nsmul_eq_mul]

def ends (L : ℕ) (r : ℝ) (j : ℕ) := r^j + r^(L-1-j)

theorem ends_sum {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ j ∈ range L, ends L r j ≤ 2 / (1-r) := by
  unfold ends
  rw [sum_add_distrib, sum_range_reflect (fun i => r^i), geom_sum_eq hr1.ne]
  have h : (r^L - 1) / (r - 1) = (1 - r^L) / (1-r) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  simp only [h, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr L]) (by linarith)

theorem cost_sum (a : G) (v : G → ℝ) {r B : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hB : 0 ≤ B) {b : G → ℝ}
    (h : ∀ i, b i ≤ B * ∑ j ∈ range L, ends L r j * v (i+j•a)^2) :
    ∑ i, b i ≤ (B * (2 / (1-r))) * ∑ i, v i ^ 2 := by
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  have he (j : ℕ) : ∑ i, v (i + j • a)^2 = ∑ i, v i^2 :=
    Equiv.sum_comp (Equiv.addRight (j • a)) (fun i => v i ^ 2)
  simp only [← mul_sum, he, ← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ends_sum hr hr1 L) (sum_nonneg fun _ _ => sq_nonneg _)) hB

theorem cyclic_variance [IsFiniteMeasure μ] (a : G) (v : G → ℝ)
    {C c B r : ℝ} (hL : 0 < (L : ℝ)) (hC : 0 < C)
    (hr : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B)
    (hc : B * (2 / (1-r)) / L < c)
    {ν : G → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
    {f d : G → Ω → ℝ} {b : G → ℝ} {m : G → MeasurableSpace Ω}
    (hb : ∀ i, b i ≤ B * ∑ j ∈ range L, ends L r j * v (i+j•a)^2)
    (h : ∀ i, Block μ (ν i) (m i) (f i) (d i) (weight L a v i) (b i) c C)
    {u : Ω → ℝ} (hu : MemLp u 2 μ)
    (ht : ∀ i, StronglyMeasurable[m i] (u - f i))
    (ho : ∀ i j, ¬near L a i j → StronglyMeasurable[m i] (fluct μ (m j) (f j))) :
    (c - B*(2/(1-r))/L)^2 / (2*C) * ∑ i, v i ^ 2 ≤ pair μ u u := by
  classical
  have hd : ∑ i, b i ≤ B * (2 / (1-r)) / L * ∑ i, weight L a v i := by
    rw [weight_sum, ← mul_assoc, div_mul_cancel₀ _ hL.ne']
    exact cost_sum a v hr hr1 hB hb
  have hw := window_variance (near L a) (near_symm a) (by positivity) hC hc
    (fun i => near_size a i) hd h hu ht ho
  rw [weight_sum] at hw
  refine le_trans (le_of_eq ?_) hw
  field_simp

end Quench.Discrimination
end
