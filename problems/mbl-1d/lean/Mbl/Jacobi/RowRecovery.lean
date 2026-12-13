module

public import Mbl.Jacobi.Triangle
public import Mbl.Jacobi.ResponseDecay
public import Mathlib.Analysis.Real.Sqrt

/-!
# From local responses to one whole row

The boundary terms on a rectangle are small by weighted propagation.
The interior terms are estimated using the gap between the two
principal restrictions. Differentiating repeatedly at x introduces a
source in column x, proportional to the row at the previous order.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

variable {n : ℕ} {A : Chain n} {x y q k : ℕ} {M L H D U b r : ℝ}
    {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Per-order loss for the inhomogeneous commutator. -/
def recoveryCost (n q : ℕ) (M U : ℝ) := 1 + U * n * (q + 4 * M)

lemma recoveryCost_one (n q : ℕ) (hm : 0 ≤ M) (hu : 0 ≤ U) : 1 ≤ recoveryCost n q M U :=
  le_add_of_nonneg_right (by positivity)

namespace Green

variable {P : Green A R} {F : R →ₗ[ℝ] ℝ}

private lemma row_step (hM : Bounded A M) (hu : 0 ≤ U) (hε : P.ε = 1)
    (hx : 1 ≤ x) (hxy : x < y) (hgap : A.WindowGap (above n x) (below n y) U)
    (hr : 0 ≤ r) (hk : k < q) (h : A.Boundary (P.bulk F x y k) x y r)
    (hp : 0 < k → ∀ i, 1 ≤ i → i ≤ n →
      |F (P.factor x y (k-1) * P.g x i)| ≤ recoveryCost n q M U ^ k * r)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    |F (P.factor x y k * P.g x i)| ≤ recoveryCost n q M U ^ (k+1) * r := by
  let C := recoveryCost n q M U
  have hm := zero_le_one.trans hM.one
  have hC : 1 ≤ C := recoveryCost_one n q hm hu
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hc : 0 ≤ q * (C ^ k * r) := by positivity
  have hh : ∀ i j, x < i → i ≤ n → 1 ≤ j → j < y → j < i →
      |A.commutator (P.bulk F x y k) i j| ≤ q * (C ^ k * r) := by
    intro i j hi hin hj _ hji
    rw [P.comm_bulk F hε x y k (by omega) hin hj (by omega) (by omega)]
    split
    · rcases Nat.eq_zero_or_pos k with hk' | hk'
      · rw [hk', Nat.cast_zero, zero_mul, abs_zero]
        simpa only [hk'] using hc
      · rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (Nat.cast_le.mpr hk.le) (hp hk' i (by omega) hin)
          (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_zero]; exact hc
  have hh' : |F (P.factor x y k * P.g x i)| ≤ |P.bulk F x y k x i| := by
    rw [P.bulk_row, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((by linarith : 1 ≤ (k:ℝ)+2).trans (le_abs_self _))
  refine hh'.trans ?_
  rcases le_or_gt i x with hix | hix
  · exact (h.left i hi hix).trans (le_mul_of_one_le_left hr (one_le_pow₀ hC))
  rw [P.bulk_symm F x y k x i]
  refine (Chain.recover_triangle hM h hr hc hu hgap hh hix hin hx hxy hix).trans ?_
  calc
    _ ≤ U*n * (q * (C^k*r) + 4*M * (C^k*r)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr (one_le_pow₀ hC)) (by positivity)))
        (by positivity)
    _ = (U*n*(q + 4*M)) * (C^k*r) := by ring
    _ ≤ C ^ (k+1) * r := by
      rw [pow_succ', mul_assoc C]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem row_recovery (hM : Bounded A M) (hu : 0 ≤ U) (hε : P.ε = 1)
    (hx : 1 ≤ x) (hxy : x < y) (hgap : A.WindowGap (above n x) (below n y) U)
    (hr : 0 ≤ r) (h : ∀ k < q, A.Boundary (P.bulk F x y k) x y r)
    (k : ℕ) (hk : k < q) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    |F (P.factor x y k * P.g x i)| ≤ recoveryCost n q M U ^ q * r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (recoveryCost_one n q (zero_le_one.trans hM.one) hu) (show k+1 ≤ q from hk)) hr)
  induction k generalizing i with
  | zero => exact row_step hM hu hε hx hxy hgap hr hk (h _ hk) (by omega) i hi hin
  | succ k ih =>
    exact row_step hM hu hε hx hxy hgap hr hk (h _ hk) (fun _ => ih (by omega)) i hi hin

end Green

namespace Modes

variable {d : Fin n → ℝ} (S : Modes A) (P : Poles S.e d R)

/-- The two exterior rows, central diagonal, and central edge data have
one common error bound after weighted recovery. -/
theorem boundary (hM : Bounded A M) (hL : 0 ≤ L)
    (h : ∀ a, 1 ≤ L * |S.separation a|) (hg : PoleGap S.e H) (hD : 0 ≤ D) (hd : ∀ a, |d a| ≤ D)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ n) (hk : k < q) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : (S.full P).Tested P.L x y k b) :
    A.Boundary ((S.full P).bulk P.L x y k) x y (Real.sqrt (exteriorCost n q M L H D * b)) := by
  have he := exteriorCost_one (n := n) (q := q) hM.one hL hg.nonneg hD
  have hb'' : b ≤ Real.sqrt (exteriorCost n q M L H D * b) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right (hb'.trans he) hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hjx
    rw [(S.full P).bulk_symm P.L x y k x j, ← (S.full P).left_match P.L rfl k hj hjx hxy
      (hxy.trans hy)]
    exact Real.le_sqrt_of_sq_le (S.exterior_bound P hM hL h hg hD hd hj hjx
      (hxy.trans hy) hxy hy (Or.inl le_rfl) hk hb ht)
  · intro i hyi hin
    rw [(S.full P).bulk_symm P.L x y k i y, ← (S.full P).right_match P.L rfl k hx hxy hyi hy]
    exact Real.le_sqrt_of_sq_le (S.exterior_bound P hM hL h hg hD hd (hx.trans hxy) hyi
      hin hxy hy (Or.inr le_rfl) hk hb ht)
  · intro i hxi hiy
    exact (ht.diagonal rfl hx hxi hiy hy).trans hb''
  · intro i hxi hiy
    rw [(S.full P).bulk_symm P.L x y k (i+1) i]
    exact (ht.neighbor rfl hx hxi hiy hy).trans (mul_le_mul_of_nonneg_left hb'' (by norm_num))

end Modes

end Mbl.Jacobi
