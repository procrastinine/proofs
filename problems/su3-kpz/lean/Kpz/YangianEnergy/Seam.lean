import Kpz.YangianEnergy.Range
import Kpz.ThermalState.CutComparison

/-!
# Adding the last bond of a ring

The two ends of a cut chain are neighbouring sites of the ring.
Grow a region in both directions from their common bond. Its shells
contain at most two bonds, so the imaginary-time locality estimate
controls the ratio of Gibbs weights uniformly in the length. The
argument permits arbitrary bond operators with a common norm bound
and commuting disjoint supports.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

open Amplification Fin.NatCast

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def distance (i : Fin (n+1)) := min (i.val+1) (n-i.val)

lemma step (i : Fin (n+1)) :
    distance (i+1) ≤ distance i + 1 ∧ distance i ≤ distance (i+1) + 1 := by
  unfold distance
  rw [Fin.val_add_one]
  split
  · subst i
    simp
  · omega

lemma apart {i j : Fin (n+1)} (h : distance i + 1 < distance j) : Apart 1 i j := by
  intro a b ha hb he
  rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;>
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl <;>
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, add_left_inj] at he
  · subst j
    omega
  · subst i
    have := (step j).2
    omega
  · subst j
    have := (step i).1
    omega
  · subst j
    omega

def front (n r : ℕ) : Finset (Fin (n+1)) := univ.filter fun i => distance i < r

def edge (n r : ℕ) := front n (r+1) \ front n r

lemma mem_front {i : Fin (n+1)} {r : ℕ} : i ∈ front n r ↔ distance i < r := by
  simp [front]

lemma mem_edge {i : Fin (n+1)} {r : ℕ} : i ∈ edge n r ↔ distance i = r := by
  rw [edge, mem_sdiff, mem_front, mem_front]
  omega

lemma edge_size (n r : ℕ) : (edge n r).card ≤ 2 := by
  let f := fun i : Fin (n+1) => i.val
  have hi : Function.Injective f := fun _ _ e => Fin.ext e
  have he : (edge n r).image f ⊆ {r-1,n-r} := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_edge, distance] at hi
    rw [mem_insert, mem_singleton]
    unfold f
    omega
  rw [← card_image_of_injective _ hi]
  exact (card_le_card he).trans (card_le_two)

def partialEnergy (A : Fin (n+1) → Mat ι) (r : ℕ) := ∑ i ∈ front n r, A i

variable (A B : Fin (n+1) → Mat ι) (t : ℝ)

omit [Fintype ι] [DecidableEq ι] in
lemma partial_zero : partialEnergy A 0 = 0 := by simp [partialEnergy, front]

omit [Fintype ι] [DecidableEq ι] in
lemma partial_full : partialEnergy A (n+1) = ∑ i, A i := by
  have he : front n (n+1) = univ := by
    ext i
    simp only [mem_front, distance, mem_univ, iff_true]
    omega
  rw [partialEnergy, he]

omit [Fintype ι] [DecidableEq ι] in
lemma partial_step (r : ℕ) :
    partialEnergy A r - partialEnergy A (r+1) = - ∑ i ∈ edge n r, A i := by
  have he : front n r ⊆ front n (r+1) := by
    intro i hi
    exact mem_front.mpr (Nat.lt_succ_of_lt (mem_front.mp hi))
  rw [← neg_sub, partialEnergy, partialEnergy, ← Finset.sum_sdiff_eq_sub he, edge]

lemma partial_step_norm {K : ℝ} (hk : 0 ≤ K) (h : ∀ i, ‖A i‖ ≤ K) (r : ℕ) :
    ‖partialEnergy A r - partialEnergy A (r+1)‖ ≤ 2*K := by
  rw [partial_step, norm_neg]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast edge_size n r) hk

omit [DecidableEq ι] in
lemma partial_commute (ha : Band A A 1) (r : ℕ) :
    Commute (partialEnergy A r) (partialEnergy A (r+1) - partialEnergy A (r+2)) := by
  rw [partial_step]
  refine (Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ha (apart ?_)).neg_right
  rw [mem_front] at hi
  rw [mem_edge] at hj
  omega

def window (r : ℕ) (b : Bool) := (-t) • partialEnergy (if b then B else A) r

lemma ratio_layers {K : ℝ} (hk : 0 ≤ K) (ha : Band A A 1) (hb : Band B B 1)
    (hA : ∀ i, ‖A i‖ ≤ K) (hB : ∀ i, ‖B i‖ ≤ K)
    (he : ∀ i, i ≠ Fin.last n → A i = B i) :
    Layers (fun r => direct (window A B t r)) (corner (1 : Mat ι)) (4 * |t| * K) where
  step r := by
    rw [← map_sub]
    have hc : ∀ b, ‖(window A B t r - window A B t (r+1)) b‖ ≤ |t| * (2*K) := by
      intro b
      rw [Pi.sub_apply, window, window, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply partial_step_norm _ hk
      split <;> assumption
    exact (mul_le_mul_of_nonneg_left (direct_norm _ (by positivity) hc)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer r := by
    rw [← map_sub]
    unfold Commute SemiconjBy
    rw [direct_corner, corner_direct, Matrix.mul_one, Matrix.one_mul]
    simp only [Pi.sub_apply, window, Bool.false_eq_true, ite_false, ite_true, ← smul_sub, partial_step]
    have h : ∑ i ∈ edge n (r+1), A i = ∑ i ∈ edge n (r+1), B i := by
      refine sum_congr rfl fun i hi => he i ?_
      rintro rfl
      simp [mem_edge, distance] at hi
    rw [h]
  inner r := by
    rw [← map_sub]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    simp only [Pi.mul_apply, Pi.sub_apply, window, ← smul_sub]
    have hm : Band (if b then B else A) (if b then B else A) 1 := by
      split <;> assumption
    exact (((partial_commute _ hm r).smul_left (-t)).smul_right (-t)).eq

def factor (K t : ℝ) := 2 * Real.exp (2 * (4 * |t| * K) * Real.exp (4 * |t| * K))

theorem ratio [Nonempty ι] {K : ℝ} (hk : 0 ≤ K) (ha : Band A A 1) (hb : Band B B 1)
    (hA : ∀ i, ‖A i‖ ≤ K) (hB : ∀ i, ‖B i‖ ≤ K)
    (he : ∀ i, i ≠ Fin.last n → A i = B i) :
    ‖weight (∑ i, A i) t * weight (∑ i, B i) (-t)‖ ≤ factor K t := by
  have h := (ratio_layers A B t hk ha hb hA hB he).bounded (n+1)
  have hz : window A B t 0 = 0 := by
    funext b
    rw [window, partial_zero, smul_zero, Pi.zero_apply]
  have hw : imaginary (direct (window A B t (n+1))) 1 (corner (1 : Mat ι)) =
      corner (weight (∑ i, A i) t * weight (∑ i, B i) (-t)) := by
    rw [imaginary_corner, Matrix.mul_one]
    simp only [window, Bool.false_eq_true, ite_false, ite_true, partial_full, weight,
      ← smul_neg, neg_smul, one_smul, neg_neg]
  rwa [hz, map_zero, norm_zero, mul_zero, zero_add, hw, corner_norm, corner_norm,
    norm_one, one_mul] at h

end Seam

end Kpz.Yangian.Periodic
