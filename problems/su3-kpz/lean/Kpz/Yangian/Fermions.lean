import Kpz.Yangian.Local

/-!
# Exterior operators for the symplectic square

On the exterior algebra of a symplectic vector space, let C be
exterior multiplication by pᵢ and D contraction by the coordinate
dual to qᵢ. Their canonical anticommutation relations suffice for
the two-column construction. All indices start at zero.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

/-- Operators on the full exterior algebra. Indices beyond the
rank can be assigned zero operators. -/
structure Fermions (m n : ℕ) where
  C : ℕ → One m
  D : ℕ → One m
  Ω : One m
  nonzero : Ω ≠ 0
  vacantC : ∀ i, (C i)ᴴ * Ω = 0
  vacantD : ∀ i, D i * Ω = 0
  CC : ∀ i j, C i * C j = -(C j * C i)
  CD : ∀ i j, C i * D j = -(D j * C i)
  DD : ∀ i j, D i * D j = -(D j * D i)
  CDstar : ∀ i j, C i * (D j)ᴴ = -((D j)ᴴ * C i)
  normC : ∀ i, i < n → (C i)ᴴ * C i = 1 - C i * (C i)ᴴ
  normD : ∀ i, i < n → D i * (D i)ᴴ = 1 - (D i)ᴴ * D i
  offC : ∀ i j, i ≠ j → (C i)ᴴ * C j = -(C j * (C i)ᴴ)
  offD : ∀ i j, i ≠ j → D i * (D j)ᴴ = -((D j)ᴴ * D i)

namespace Fermions

variable {m n : ℕ} (F : Fermions m n)

lemma anti_symm {X Y : One m} (h : X * Y = -(Y * X)) : Y * X = -(X * Y) := by
  rw [h, neg_neg]

lemma anti_star {X Y : One m} (h : X * Y = -(Y * X)) : Xᴴ * Yᴴ = -(Yᴴ * Xᴴ) := by
  rw [← conjTranspose_mul, ← conjTranspose_mul, h, conjTranspose_neg, neg_neg]

lemma anti_square {X : One m} (h : X * X = -(X * X)) : X * X = 0 := by
  have he : (2 : ℂ) • (X * X) = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

lemma anti_even {X Y Z : One m} (hy : X * Y = -(Y * X)) (hz : X * Z = -(Z * X)) :
    X * (Y * Z) = Y * Z * X := by
  rw [← mul_assoc, hy, neg_mul, mul_assoc, hz, mul_neg, neg_neg, mul_assoc]

lemma anti_sum {X Y Z : One m} (hy : X * Y = -(Y * X)) (hz : X * Z = -(Z * X)) :
    X * (Y + Z) = -((Y + Z) * X) := by
  rw [mul_add, hy, hz, add_mul, neg_add]

lemma DC (i j : ℕ) : F.D i * F.C j = -(F.C j * F.D i) := anti_symm (F.CD j i)

lemma starCD (i j : ℕ) : (F.C i)ᴴ * F.D j = -(F.D j * (F.C i)ᴴ) := by
  simpa only [conjTranspose_conjTranspose] using anti_star (F.CDstar i j)

def B (i : ℕ) := F.C i + F.D i

lemma CB (i j : ℕ) : F.C i * F.B j = -(F.B j * F.C i) :=
  anti_sum (F.CC i j) (F.CD i j)

lemma DB (i j : ℕ) : F.D i * F.B j = -(F.B j * F.D i) :=
  anti_sum (F.DC i j) (F.DD i j)

lemma BB (i j : ℕ) : F.B i * F.B j = -(F.B j * F.B i) :=
  anti_symm (anti_sum (anti_symm (F.CB i j)) (anti_symm (F.DB i j)))

/-- A doubled column entry uses one creation and one annihilation.
A single entry can use either. -/
def factor (a i : ℕ) := if i < a then F.C i * F.D i else F.B i

def product (a k : ℕ) : ℕ → One m
  | 0 => 1
  | l+1 => F.factor a k * product a (k+1) l

lemma product_succ (a k l : ℕ) : F.product a k (l+1) =
    F.product a k l * F.factor a (k+l) := by
  induction l generalizing k with
  | zero => rw [product, product, product, mul_one, one_mul, add_zero]
  | succ l ih =>
    rw [product, ih, product, mul_assoc, show k+1+l=k+(l+1) by omega]

lemma transport {X : One m} {a k l : ℕ}
    (hc : ∀ i, k ≤ i → i < k+l → X * F.C i = -(F.C i * X))
    (hd : ∀ i, k ≤ i → i < k+l → X * F.D i = -(F.D i * X)) :
    ∃ z : ℂ, z ≠ 0 ∧ X * F.product a k l = z • (F.product a k l * X) := by
  induction l generalizing k with
  | zero => exact ⟨1, one_ne_zero, by rw [product, mul_one, one_mul, one_smul]⟩
  | succ l ih =>
    obtain ⟨z,hz,he⟩ := ih (k := k+1) (fun i hi hj => hc i (by omega) (by omega))
      (fun i hi hj => hd i (by omega) (by omega))
    have h₁ := hc k le_rfl (by omega)
    have h₂ := hd k le_rfl (by omega)
    rw [product, ← mul_assoc, factor]
    split
    · exact ⟨z,hz,by rw [anti_even h₁ h₂, mul_assoc, he, mul_smul_comm,
        mul_assoc (F.C k * F.D k)]⟩
    exact ⟨-z,neg_ne_zero.mpr hz,by rw [B, anti_sum h₁ h₂, neg_mul, mul_assoc, he,
      mul_smul_comm, mul_assoc (F.C k + F.D k), neg_smul]⟩

end Fermions

end Kpz.Yangian
