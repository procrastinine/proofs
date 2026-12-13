module

public import Mbl.Counting.Twist
public import Mbl.Counting.ScaleDecayTrade
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Comparing twists on two finite time scales

Translate the short time average to n nearby cuts. Its variation at
an angle difference is controlled by the motion of the short averages
at the two angles. The trace pairing with the spatial mean tests the
size of the angle difference in the original dynamics.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open Mbl.Limits MeasureTheory Filter Finset Real
open scoped InnerProductSpace Topology

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Changing the twist costs the two errors of invariance and twice
the distance between the two comparison vectors. -/
lemma change (U V : Dynamics E) (s : ℝ) (x y : E) :
    ‖V.U s x - U.U s x‖^2 ≤
    4 * ‖U.U s x - x‖^2 + 4 * ‖V.U s y - y‖^2 + 16 * ‖y - x‖^2 := by
  have hb : ‖V.U s x - U.U s x‖ ≤
      ‖U.U s x - x‖ + ‖V.U s y - y‖ + 2 * ‖y - x‖ := by
    simp only [← dist_eq_norm]
    have hi := dist_triangle (V.U s x) (V.U s y) (U.U s x)
    rw [(V.U s).isometry.dist_eq, dist_comm x y] at hi
    have hj := dist_triangle (V.U s y) y (U.U s x)
    have hk := dist_triangle y x (U.U s x)
    rw [dist_comm x (U.U s x)] at hk
    linarith
  have hh (a b c : ℝ) : (a + b + 2*c)^2 ≤ 4*a^2 + 4*b^2 + 16*c^2 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-2*c),sq_nonneg (b-2*c),sq_nonneg a,
      sq_nonneg b,sq_nonneg c]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (hh _ _ _)

/-- The normalized spatial average of the translated left products. -/
def products {n : ℕ} (P : Fin n → K) := (n:ℝ)⁻¹ • ∑ k, P k

/-- Finite comparison at one angle. In the trace Hilbert space o
represents the identity, X represents the squared difference of
unitaries, and P k represents a translated positive product. -/
theorem compare {n : ℕ} (hn : 0 < n) (U V : Dynamics E) (s : ℝ)
    (x y : Fin n → E) (P : Fin n → K) (o X : K)
    {w a b r m δ : ℝ} (hw : 0 ≤ w) (hX : ‖X‖ ≤ 4)
    (hm : m ≤ ⟪o,X⟫_ℝ)
    (ha : ∀ k, ‖U.U s (x k) - x k‖^2 ≤ a)
    (hb : ∀ k, ‖V.U s (y k) - y k‖^2 ≤ b)
    (hr : ∀ k, ‖y k - x k‖^2 ≤ r)
    (hp : ∀ k, ⟪P k,X⟫_ℝ = ‖V.U s (x k) - U.U s (x k)‖^2)
    (hmix : ‖w • o - products P‖ ≤ δ) :
    w * m ≤ 4*a + 4*b + 16*r + 4*δ := by
  have h₁ : ⟪products P,X⟫_ℝ ≤ 4*a + 4*b + 16*r := by
    rw [products, real_inner_smul_left, sum_inner,
      inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
    have hk (i : Fin n) (_ : i ∈ univ) : ⟪P i,X⟫_ℝ ≤ 4*a + 4*b + 16*r := by
      rw [hp]
      apply (change U V s (x i) (y i)).trans
      linarith [ha i,hb i,hr i]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum hk
  have h₂ : ⟪w • o - products P,X⟫_ℝ ≤ δ * 4 := by
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul hmix hX (norm_nonneg _) ((norm_nonneg _).trans hmix))
  rw [inner_sub_left,real_inner_smul_left] at h₂
  linarith [mul_le_mul_of_nonneg_left hm hw]

end Mbl.Counting.ScaleDecay

