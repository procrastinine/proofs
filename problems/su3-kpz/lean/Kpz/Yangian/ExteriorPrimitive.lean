import Kpz.Yangian.Fermions

/-!
# Primitive exterior monomials

Using at most one of pᵢ and qᵢ at each index gives a primitive
exterior monomial. Such a monomial is vacant at all earlier
indices, and a new creation at an earlier index preserves its
inner product with any other monomial on the same tail.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian.Fermions

variable {m n : ℕ} {F : Fermions m n} {k p q : ℕ} {X Y : One m}

/-- Exterior monomials on indices k through n−1 using no
conjugate pair. The second index is the degree. -/
inductive Primitive (F : Fermions m n) : ℕ → ℕ → One m → Prop where
  | vacuum (k : ℕ) : Primitive F k 0 F.Ω
  | skip {k r : ℕ} {X : One m} : Primitive F (k+1) r X → Primitive F k r X
  | p {k r : ℕ} {X : One m} : k < n → Primitive F (k+1) r X →
    Primitive F k (r+1) (F.C k * X)
  | q {k r : ℕ} {X : One m} : k < n → Primitive F (k+1) r X →
    Primitive F k (r+1) ((F.D k)ᴴ * X)

namespace Primitive

lemma vacant (h : F.Primitive k p X) {j : ℕ} (hj : j < k) :
    (F.C j)ᴴ * X = 0 ∧ F.D j * X = 0 := by
  induction h with
  | vacuum k => exact ⟨F.vacantC j, F.vacantD j⟩
  | skip _ ih => exact ih (by omega)
  | @p k _ X _ _ ih =>
    obtain ⟨hc,hd⟩ := ih (by omega)
    rw [← mul_assoc, ← mul_assoc, F.offC _ _ hj.ne, F.DC, neg_mul, neg_mul,
      mul_assoc, mul_assoc, hc, hd, mul_zero, neg_zero]
    exact ⟨rfl,rfl⟩
  | @q k _ X _ _ ih =>
    obtain ⟨hc,hd⟩ := ih (by omega)
    rw [← mul_assoc, ← mul_assoc, anti_star (F.CD j k), F.offD _ _ hj.ne,
      neg_mul, neg_mul, mul_assoc, mul_assoc, hc, hd, mul_zero, neg_zero]
    exact ⟨rfl,rfl⟩

lemma noC (hx : F.Primitive (k+1) p X) : Xᴴ * F.C k = 0 := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
    congrArg Matrix.conjTranspose (hx.vacant (Nat.lt_succ_self k)).1

lemma noD (hx : F.Primitive (k+1) p X) : F.D k * X = 0 :=
  (hx.vacant (Nat.lt_succ_self k)).2

lemma cancelC (hx : F.Primitive (k+1) p X) (hk : k < n) :
    (F.C k * X)ᴴ * F.C k = Xᴴ := by
  rw [conjTranspose_mul, mul_assoc, F.normC k hk, mul_sub, mul_one, ← mul_assoc,
    hx.noC, zero_mul, sub_zero]

lemma cancelD (hx : F.Primitive (k+1) p X) (hk : k < n) :
    F.D k * ((F.D k)ᴴ * X) = X := by
  rw [← mul_assoc, F.normD k hk, sub_mul, one_mul, mul_assoc, hx.noD, mul_zero, sub_zero]

theorem exists_tail (F : Fermions m n) (k p : ℕ) (hp : k+p ≤ n) :
    ∃ X, F.Primitive k p X ∧ Xᴴ * X ≠ 0 := by
  induction p generalizing k with
  | zero =>
    exact ⟨F.Ω, .vacuum k, fun h => F.nonzero (Matrix.conjTranspose_mul_self_eq_zero.mp h)⟩
  | succ p ih =>
    obtain ⟨X,hx,hn⟩ := ih (k+1) (by omega)
    exact ⟨_, .p (by omega) hx, by rw [← mul_assoc, hx.cancelC (by omega)]; exact hn⟩

end Primitive

end Kpz.Yangian.Fermions
