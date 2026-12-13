module

public import Quench.Potts.Marks.Bare
public import Quench.Potts.Marks.Projection

/-!
# Control of the high-energy tail of a two-spin trace

A bound on the vertical correlator for comparable side lengths
controls all the high-energy matrix elements together. A positive
fraction of the available time can be set aside for decay in either
of the two spectral indices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Filter Topology Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {l : ℝ} {P : Bulk l} {f : C → ℝ} {ι : Type*} {v : Filter ι}
  {n s t : ι → ℕ} [∀ i, NeZero (n i)] {A : ι → ℝ} {x y ε : ℝ}

def AxisBound (v : Filter ι) (P : Bulk l) (f : C → ℝ)
    (n : ι → ℕ) [∀ i, NeZero (n i)] (A : ι → ℝ) : Prop :=
  ∀ r B : ℝ, 0 < r → 0 < B → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ i in v, ∀ t s : ℕ, r*n i ≤ t → r*n i ≤ s → (t:ℝ)+s ≤ B*n i →
      axis P f (n i) t s ≤ M * A i

namespace RowSpectrum

variable {m k b d : ℕ} [NeZero m]

omit [Nonempty C] in
theorem strength_left (S : RowSpectrum C m) (P : Bulk l) (f : C → ℝ)
    (hk : k ≤ d) (i j : Fin m → C) :
    S.strength P f b d i j = S.base P i^k * S.strength P f b (d-k) i j := by
  simp only [strength]
  rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]

omit [Nonempty C] in
theorem strength_right (S : RowSpectrum C m) (P : Bulk l) (f : C → ℝ)
    (hk : k ≤ b) (i j : Fin m → C) :
    S.strength P f b d i j = S.base P j^k * S.strength P f (b-k) d i j := by
  simp only [strength]
  rw [← mul_assoc,mul_left_comm (S.base _ _^k),← pow_add,Nat.add_sub_of_le hk]

variable (D : Calibrated C P) {S : RowSpectrum C m}

include D

theorem Orthonormal.strength_sum (h : S.Orthonormal) (f : C → ℝ) (b d : ℕ) :
    ∑ p : (Fin m → C) × (Fin m → C), S.strength P f b d p.1 p.2 =
      axis P f m b d := by
  rw [Fintype.sum_prod_type,axis_expansion D h]
  rfl

theorem Orthonormal.strength_tail (h : S.Orthonormal) (f : C → ℝ)
    (hk : k ≤ b) (hk' : k ≤ d) (hε : 0 < ε) {R : ℝ}
    (small : ∀ i, R ≤ S.scaled P i → S.base P i ^ k ≤ ε)
    (G : Finset ((Fin m → C) × (Fin m → C)))
    (hG : ∀ p ∈ G, R ≤ S.scaled P p.1 ∨ R ≤ S.scaled P p.2) :
    ∑ p ∈ G, S.strength P f b d p.1 p.2 ≤
      ε * (axis P f m b (d-k) + axis P f m (b-k) d) := by
  rw [← h.strength_sum D,← h.strength_sum D,← sum_add_distrib,Finset.mul_sum]
  have hp := S.strength_nonneg P f
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ G)
    fun p _ _ => mul_nonneg hε.le (add_nonneg (hp _ _ _ _) (hp _ _ _ _)))
  refine sum_le_sum fun p hP => ?_
  rcases hG p hP with hi|hj
  · rw [S.strength_left P f hk']
    exact mul_le_mul (small _ hi) (le_add_of_nonneg_right (hp _ _ _ _)) (hp _ _ _ _) hε.le
  rw [S.strength_right P f hk]
  exact mul_le_mul (small _ hj) (le_add_of_nonneg_left (hp _ _ _ _)) (hp _ _ _ _) hε.le

end RowSpectrum

theorem AxisBound.tails (h : AxisBound v P f n A) (D : Calibrated C P)
    (hn : Tendsto n v atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) v (𝓝 x)) (hx : 0 < x)
    (hs : Tendsto (fun i => (s i:ℝ)/n i) v (𝓝 y)) (hy : 0 < y) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ i in v, ∀ (S : RowSpectrum C (n i)), S.Orthonormal →
      ∀ G : Finset ((Fin (n i) → C) × (Fin (n i) → C)),
        (∀ p ∈ G, R ≤ S.scaled P p.1 ∨ R ≤ S.scaled P p.2) →
        ∑ p ∈ G, S.strength P f (t i) (s i) p.1 p.2 ≤ ε * A i := by
  let r := min x y / 3
  let B := x+y+1
  let k := fun i => ⌊r*(n i:ℝ)⌋₊
  have hr : 0 < r := by unfold r; positivity
  have hB : 0 < B := by unfold B; positivity
  have hk : Tendsto (fun i => (k i:ℝ)/n i) v (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  obtain ⟨M,hM,h₁⟩ := h r B hr hB
  have hd : 0 < ε/(2*M) := by positivity
  obtain ⟨R,h₂⟩ := D.base_decay hn hk hr hd
  have ha : 2*r < x := by unfold r; linarith [min_le_left x y]
  have hb : 2*r < y := by unfold r; linarith [min_le_right x y]
  refine ⟨R,?_⟩
  filter_upwards [h₁,h₂,ht.eventually (lt_mem_nhds ha),hs.eventually (lt_mem_nhds hb),
    (ht.add hs).eventually (gt_mem_nhds (show x+y < B by unfold B;linarith))]
      with i hi hj h₃ h₄ h₅
  have hp : 0 < (n i:ℝ) := by exact_mod_cast NeZero.pos _
  have h₆ : (k i:ℝ) ≤ r*n i := Nat.floor_le (by positivity)
  have h₇ : 0 < r*n i := by positivity
  rw [lt_div_iff₀ hp] at h₃ h₄
  rw [← add_div,div_lt_iff₀ hp] at h₅
  have ht' : k i ≤ t i := by exact_mod_cast (show (k i:ℝ) ≤ t i by linarith)
  have hs' : k i ≤ s i := by exact_mod_cast (show (k i:ℝ) ≤ s i by linarith)
  have hL := hi (t i) (s i-k i) (by linarith)
    (by rw [Nat.cast_sub hs'];linarith) (by rw [Nat.cast_sub hs'];linarith)
  have hR := hi (t i-k i) (s i)
    (by rw [Nat.cast_sub ht'];linarith) (by linarith) (by rw [Nat.cast_sub ht'];linarith)
  intro S hS G hG
  refine (hS.strength_tail D f ht' hs' hd (hj S) G hG).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hL hR) hd.le).trans_eq ?_)
  field_simp
  ring

end Quench.Potts
