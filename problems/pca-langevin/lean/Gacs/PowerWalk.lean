import Gacs.PowerScale
import Gacs.QuantumResolution

/-!
# Large collections of failed updates along walks

For a power tail above the spatial dimension, group Toom witnesses according
to their size. For each group the resolution recursion yields two geometric
bounds. One controls the expanded terms and the other controls all operations
above the largest size used in the recursion.
-/

open Real Gacs.Toom

noncomputable section

namespace Gacs.Hybrid.Power

variable {Ω : Type*} (r : RecordBound Pt Ω)

def Dense (p : Pt) (L n : ℕ) : Set Ω := by
  classical
  exact {a | ∃ T ∈ reach L p, n ≤ (T.filter fun u => u ∈ r.fails a).card}

theorem dense_event (p : Pt) (L n : ℕ) :
    r.Event (reach L p) (cube L p) n (Dense r p L n) := by
  classical
  intro a ha
  obtain ⟨T, ht, hn⟩ := ha
  refine ⟨T, ht, Nat.cast_le.mpr (hn.trans (Finset.card_le_card ?_))⟩
  intro u hu
  obtain ⟨h, h'⟩ := Finset.mem_filter.mp hu
  simp only [Finset.mem_filter]
  exact ⟨reach_cube ht (le_refl _) h, h, h'⟩

theorem dense_one {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ W, (∑ i ∈ r.bin W ∅ 0, (r.degree W i:ℝ)*r.b i) ≤ W.card * ε)
    {L : ℕ} (hl : 1 ≤ L) (p : Pt) :
    r.amp (Dense r p L 1) ∅ ∅ ≤ (3*L:ℝ)^3 * ε := by
  classical
  let W := cube L p
  let J := r.bin W ∅ 0
  let A := Dense r p L 1
  have he := dense_event r p L 1
  have hx : r.amp A ∅ ∅ ≤ ∑ i ∈ J, r.b i := by
    suffices hi : ∀ S : Finset ℕ, ∀ I : Finset ℕ, J ⊆ I ∪ S →
        r.amp A I ∅ ≤ ∑ i ∈ S, r.b i by exact hi J ∅ Finset.subset_union_right
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro I h
      have hc : ∀ i ∈ r.gates, i ∉ I → r.degree W i ≤ 0 := by
        intro i hi hn
        by_contra! hb
        have hg := h (Finset.mem_filter.mpr ⟨hi, by simp, hb⟩)
        exact hn (by simpa using hg)
      rw [r.no_tests (by simp : Disjoint I (∅ : Finset ℕ)) (by norm_num : (0:ℝ)<↑(1:ℕ)) he hc]
      simp
    | @insert i S hi ih =>
      intro I h
      have ht : J ⊆ insert i I ∪ S := by
        intro j hj
        have := h hj
        simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
        tauto
      rw [Finset.sum_insert hi, add_comm]
      by_cases hy : i ∈ I
      · rw [Finset.insert_eq_of_mem hy] at ht
        exact le_add_of_le_of_nonneg (ih I ht) (r.nonneg i)
      refine (r.split A I ∅ i (by simp) hy (by simp)).trans (add_le_add (ih _ ht) ?_)
      simpa using r.norm A I {i} (by simp [hy])
  have h := hd W
  refine hx.trans ((Finset.sum_le_sum ?_).trans (h.trans ?_))
  · intro i hi
    have h' := (Finset.mem_filter.mp hi).2.2
    exact le_mul_of_one_le_left (r.nonneg i) (by exact_mod_cast h')
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast cube_card _ _ hl) hε

theorem dense_first {B : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hd : Decay r B ε)
    {L : ℕ} (hl : 1 ≤ L) (p : Pt) :
    r.amp (Dense r p L 1) ∅ ∅ ≤ (3*L:ℝ)^3 * ε := by
  apply dense_one r hε _ hl p
  intro W
  simpa [cap] using hd W 0

def length (B N j : ℕ) := 8*N*B^(j+1)

theorem cap_tail {B N : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : Decay r B ε) (j : ℕ) (p : Pt) :
    (∑ i ∈ r.bin (cube (length B N j) p) ∅ (cap B (j+1)), r.b i) ≤
       ε * (24*N*B:ℝ)^3 * ((1:ℝ)/8)^j := by
  let L := length B N j
  have hL : 1 ≤ L := by unfold L length; exact Nat.succ_le_of_lt (by positivity)
  let W := cube L p
  have hW : (W.card:ℝ) ≤ (3*L:ℝ)^3 := by exact_mod_cast cube_card _ _ hL
  have hr := rate_pos B
  have hb : 0 < (B:ℝ) := by positivity
  have hx : 8 * (B:ℝ)^2 ≤ rate B := by
    unfold rate
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have hr' : (1:ℝ) ≤ rate B := by
    have : (2:ℝ) ≤ B := by exact_mod_cast hB
    nlinarith
  rw [← mul_le_mul_iff_right₀ (pow_pos hb j)]
  rw [Finset.mul_sum]
  have h' := hd W (j+1)
  refine le_trans (Finset.sum_le_sum ?_) (h'.trans ?_)
  · intro i hi
    apply mul_le_mul_of_nonneg_right _ (r.nonneg i)
    have hd' := (Finset.mem_filter.mp hi).2.2
    rw [cap] at hd'
    exact_mod_cast hd'.le
  · calc
      _ ≤ ((3:ℝ)*L)^3 * ε / (8 * (B:ℝ)^2)^j := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hW hε)
          (by positivity)
        exact (pow_le_pow_left₀ (by positivity) hx _).trans
          (pow_le_pow_right₀ hr' (Nat.le_succ j))
      _ = _ := by
        unfold L length
        push_cast
        rw [mul_pow (8:ℝ), ← pow_mul, mul_comm 2 j, pow_mul, pow_succ (B:ℝ), div_pow]
        field_simp
        ring

theorem dense_le {B K N : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K) (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : Decay r B ε)
    (hk : 16 * B * coeff B K ε * (B+1:ℝ) ≤ 1) (j : ℕ) (p : Pt) :
    r.amp (Dense r p (length B N j) (N*B^j)) ∅ ∅ ≤
      exp (-(N:ℝ)/2)^(j+1) + ε * (24*N*B:ℝ)^3 * ((1:ℝ)/8)^j := by
  let L := length B N j
  have hL : 1 ≤ L := by unfold L length; exact Nat.succ_le_of_lt (by positivity)
  have hE := r.multiscale (cap B) (slope B) (loss B K L ε) rfl
    (fun i => (slope_pos hB i).le) (slope_decreasing hB) (scale r hB hK hL hε hd p) (j+1)
  refine (r.tail hE _ (dense_event _ _ _ _)).trans
    (add_le_add ?_ (cap_tail _ hB hN hε hd j p))
  rw [← exp_nat_mul, exp_le_exp]
  have hsum : ∑ i ∈ Finset.range (j+1), loss B K L ε i ≤ (N:ℝ)*B^j / 2 := by
    apply (sum_loss hB hK L hε (j+1)).trans
    unfold L length
    push_cast
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (N:ℝ)*B^j)
    linarith
  push_cast
  rw [slope]
  calc
    _ ≤ ((j+1:ℝ)/B^j) * ((N:ℝ)*B^j/2-N*B^j) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hsum (le_refl _)) (by positivity)
    _ = _ := by field_simp; ring

end Gacs.Hybrid.Power
