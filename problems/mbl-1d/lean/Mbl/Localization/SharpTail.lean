module

public import Mbl.Localization.CenterLaw
public import Mbl.Localization.Assignment

/-!
# Spin modes at the full spatial rate

A bound by q to the physical distance gives a geometric sum starting
at the first site beyond any radius. The same power bounds the tail of
the assigned eigenmode. No factor for the size of the interval appears.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℤ}
    {H : Matrix I I ℝ} {U : Modes H} {q : ℝ} {i : I}

/-- Uniform decay in the physical distance from a site. -/
def GeometricAt (p : I → ℤ) (i : I) (U : Modes H) (q : ℝ) : Prop :=
  ∀ j, i ≠ j → U.overlap i j ≤ q ^ distance p i j

theorem sum_distance_tail (hp : Function.Injective p) (i : I) (R : ℕ)
    (hq : 0 ≤ q) (hq' : q < 1) :
    ∑ j ∈ Finset.univ \ window (distance p i) R, q ^ distance p i j ≤
      2 * q ^ (R + 1) / (1 - q) := by
  let T := Finset.univ \ window (distance p i) R
  let f j := distance p i j - (R + 1)
  have he (j : I) (hj : j ∈ T) : distance p i j = R + 1 + f j := by
    have := mt mem_window.mpr (Finset.mem_sdiff.mp hj).2
    unfold f
    omega
  have hl : Set.InjOn f ↑(T.filter fun j => p j < p i) := by
    intro j hj k hk h
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hk
    have he' := he j hj
    have he'' := he k hk
    unfold distance at he' he''
    apply hp
    omega
  have hr : Set.InjOn f ↑(T.filter fun j => ¬ p j < p i) := by
    intro j hj k hk h
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hk
    have he' := he j hj
    have he'' := he k hk
    unfold distance at he' he''
    apply hp
    omega
  calc
    _ = q ^ (R + 1) * ∑ j ∈ T, q ^ f j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [he j hj, pow_add]
    _ ≤ _ := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun j => p j < p i)]
      exact (mul_le_mul_of_nonneg_left (add_le_add
        (Bridge.sum_inj_geom f hl hq hq') (Bridge.sum_inj_geom f hr hq hq'))
        (pow_nonneg hq _)).trans_eq (by ring)

theorem GeometricAt.tail (h : GeometricAt p i U q) (hp : Function.Injective p)
    (hq : 0 ≤ q) (hq' : q < 1) (R : ℕ) :
    ∑ j ∈ Finset.univ \ window (distance p i) R, U.overlap i j ≤
      2 * q ^ (R + 1) / (1 - q) := by
  refine le_trans ?_ (sum_distance_tail hp i R hq hq')
  exact Finset.sum_le_sum fun j hj => h j (by rintro rfl; simp at hj)

theorem GeometricAt.leakage (h : GeometricAt p i U q) (hp : Function.Injective p)
    (hq : 0 ≤ q) (hq' : q < 1) : U.leakage i ≤ 2 * q / (1 - q) := by
  have hh := h.tail hp hq hq' 0
  have he : Finset.univ \ window (distance p i) 0 = Finset.univ.erase i := by
    ext j
    simp [distance, sub_eq_zero, hp.eq_iff, eq_comm]
  rwa [he, Nat.zero_add, pow_one] at hh

theorem GeometricAt.small (h : GeometricAt p i U q) (hp : Function.Injective p)
    (hq : 0 ≤ q) (hq' : q < 1 / 3) : U.leakage i < 1 :=
  (h.leakage hp hq (by linarith)).trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))

theorem GeometricAt.absolute_tail (h : GeometricAt p i U q) (hp : Function.Injective p)
    (hq : 0 ≤ q) (hq' : q < 1 / 3) (R : ℕ) :
    ∑ j ∈ Finset.univ \ window (distance p i) R, |U.entry (U.assignment i) j| ≤
      4 * q ^ (R + 1) / (1 - q) := by
  have hl := h.small hp hq hq'
  refine (Finset.sum_le_sum fun j _ => (U.assigned i hl).pointwise hl j).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.tail hp hq (by linarith) R)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {x : ℤ → ℝ} {j a b : ℤ}

/-- An event on the full line certifies this local profile in every
finite interval containing the center. -/
theorem Centered.geometric (h : Centered A x j q 0)
    (u : Finset.Icc a b) (hu : (u : ℤ) = j) (V : Modes (sampled A (Finset.Icc a b) x)) :
    GeometricAt (sites (Finset.Icc a b)) u V q := by
  intro v hv
  have hne : j ≠ (v : ℤ) := fun he => hv (Subtype.ext (hu.trans he))
  have hpos : 0 < distance id j (v : ℤ) := by simp [distance, sub_ne_zero, hne]
  have he : distance (sites (Finset.Icc a b)) u v = distance id j (v : ℤ) := by
    change distance id (u : ℤ) (v : ℤ) = _
    rw [hu]
  rw [he]
  exact h v hpos a b u v hu rfl V

end Extension

end Mbl.Localization
