module

public import Mbl.Localization.Patterns

/-!
# Comparing approximate eigenvectors on an interval

When a vector is restricted to a set, its eigenvalue equation acquires
a residual coming from the omitted sites. Testing two such equations
against one another cancels the symmetric hopping terms. This will
control both a change of the center field and a change of the exterior.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I : Type*} {S : Finset I} {i j : I} {A B : Matrix I I ℝ}
    {x y u v : I → ℝ} {z w δ g : ℝ}

/-- The eigenvalue equation restricted to a finite set, including the
random onsite term. -/
def residual (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ) (z : ℝ) (u : I → ℝ) (k : I) :=
  (∑ l ∈ S, A k l * u l) + (x k - z) * u k

/-- A residual bound on every row of the compressed operator. -/
def Approximate (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ)
    (z : ℝ) (u : I → ℝ) (δ : ℝ) : Prop :=
  ∀ k ∈ S, |residual A S x z u k| ≤ δ

theorem SameOn.residual (h : SameOn S A B) (hi : i ∈ S) (x u : I → ℝ) (z : ℝ) :
    Localization.residual A S x z u i = Localization.residual B S x z u i := by
  unfold Localization.residual
  exact congrArg (· + (x i - z) * u i) (Finset.sum_congr rfl fun j hj => by rw [h i hi j hj])

theorem Approximate.transfer (h : Approximate A S x z u δ) (he : SameOn S A B) :
    Approximate B S x z u δ := by
  intro i hi
  rw [← he.residual hi]
  exact h i hi

theorem residual_change (A : Matrix I I ℝ) (S : Finset I) (x u : I → ℝ) (z w : ℝ) (i : I) :
    residual A S x w u i = residual A S x z u i + (z - w) * u i := by
  unfold residual
  ring

theorem Approximate.change (h : Approximate A S x z u δ) {η : ℝ} (hz : |z - w| ≤ η)
    (hu : ∀ i, |u i| ≤ 1) : Approximate A S x w u (δ + η) := by
  intro i hi
  rw [residual_change _ _ _ _ z w]
  refine (abs_add_le _ _).trans (add_le_add (h i hi) ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)).trans ((mul_one _).le.trans hz)

/-- A divided difference for two restricted eigenvalue equations. -/
theorem residual_identity (ha : A.IsHermitian) (S : Finset I) (x y u v : I → ℝ) (z w : ℝ) :
    (∑ k ∈ S, (v k * residual A S x z u k - u k * residual A S y w v k)) =
      ∑ k ∈ S, (x k - y k + w - z) * (u k * v k) := by
  have he : (∑ k ∈ S, v k * ∑ l ∈ S, A k l * u l) =
      ∑ k ∈ S, u k * ∑ l ∈ S, A k l * v l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ha.isSymm.apply k l]
    ring
  simp only [residual, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, he,
    add_sub_add_left_eq_sub]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Approximate.test (h : Approximate A S x z u δ) (hδ : 0 ≤ δ)
    (hv : ∑ k ∈ S, |v k| ≤ 2) :
    |∑ k ∈ S, v k * residual A S x z u k| ≤ 2 * δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ S, |v k| * δ := Finset.sum_le_sum fun k hk => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h k hk) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hv hδ

theorem Approximate.compare (ha : A.IsHermitian) (hδ : 0 ≤ δ)
    (h : Approximate A S x z u δ) (h' : Approximate A S y w v δ)
    (hu : ∑ k ∈ S, |u k| ≤ 2) (hv : ∑ k ∈ S, |v k| ≤ 2) :
    |∑ k ∈ S, (x k - y k + w - z) * (u k * v k)| ≤ 4 * δ := by
  rw [← residual_identity ha, Finset.sum_sub_distrib]
  exact (abs_sub _ _).trans ((add_le_add (h.test hδ hv) (h'.test hδ hu)).trans_eq (by ring))

variable [Fintype I] [DecidableEq I]

theorem Hopping.entry_le (h : Hopping A g) (hij : i ≠ j) : |A i j| ≤ g :=
  (Finset.single_le_sum (fun k _ => abs_nonneg (A i k))
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).trans (h i)

/-- The discarded tail controls the defect of an exact eigenmode in
the smaller eigenvalue problem. -/
theorem Hopping.restrict (h : Hopping A g) (hg : g ≤ 1)
    (he : (A + diagonal x) *ᵥ u = z • u)
    (ht : ∑ k ∈ Finset.univ \ S, |u k| ≤ δ) :
    Approximate A S x z u δ := by
  intro i hi
  have hrow := congrFun he i
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul] at hrow
  change (∑ l, A i l * u l) + x i * u i = z * u i at hrow
  have heq : residual A S x z u i = -(∑ l ∈ Finset.univ \ S, A i l * u l) := by
    rw [residual, Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    linarith
  rw [heq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans ht)
  have hn : i ≠ j := by rintro rfl; exact (Finset.mem_sdiff.mp hj).2 hi
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ((h.entry_le hn).trans hg) (abs_nonneg _)).trans_eq
    (one_mul _)

end Mbl.Localization
