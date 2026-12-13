module

public import Kpz.Profile.WaveSchurMesh

/-!
# Order and monotonicity for the two real coordinates
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


abbrev X := Axis.X (coeff A.L) A.L (scale coeff A.L)
abbrev Y := Axis.Y (coeff A.L) A.L (scale coeff A.L)
abbrev cdf := P (coeff A.L) A.L (scale coeff A.L)
abbrev r := radius (coeff A.L)

lemma cdf_eq (t : ℝ) (i : ℕ) : A.cdf t i = A.X i t * A.Y i t := rfl

lemma cdf_le (t : ℝ) (i : ℕ) : A.cdf t i ≤ 1 :=
  P_le Picard.flow A.length_pos.le (initial_scale A.L A.length_pos.le) t i

lemma cdf_limit (t : ℝ) : Tendsto (A.cdf t) atTop (𝓝 1) :=
  P_limit Picard.flow A.length_pos.le (initial_scale A.L A.length_pos.le) t

lemma bounds (i : ℕ) : 0 ≤ coeff A.L i ∧ coeff A.L i ≤ 1 :=
  ⟨(Picard.flow.positive A.length_pos i).le,
    (le_abs_self _).trans (Picard.flow.bounded _ A.length_pos.le i)⟩

lemma r_pos (i : ℕ) : 0 < A.r i := Picard.flow.radius_pos A.length_pos.le i

lemma r_sq (i : ℕ) : A.r i ^ 2 = 1 - coeff A.L (i+1)^2 :=
  sq_sqrt (Picard.flow.factor A.length_pos.le (i+1)).1

lemma r_le (i : ℕ) : A.r i ≤ 1 := by
  nlinarith only [A.r_sq i, sq_nonneg (coeff A.L (i+1))]

lemma transfers (i : ℕ) (t : ℝ) :
    A.r i * A.X (i+1) t =
      exp t * A.X i t + coeff A.L (i+1)*(exp t)⁻¹ * A.Y i t ∧
    A.r i * A.Y (i+1) t =
      coeff A.L (i+1)*exp t*A.X i t + (exp t)⁻¹*A.Y i t :=
  Axis.transfer Picard.flow A.length_pos.le _ t i

lemma coords_nonneg (i : ℕ) (t : ℝ) : 0 ≤ A.X i t ∧ 0 ≤ A.Y i t := by
  induction i with
  | zero =>
    unfold X Y
    rw [initial_Y, initial_X]
    exact ⟨(mul_pos (positive_scale _ _) (exp_pos _)).le,
      (mul_pos (positive_scale _ _) (exp_pos _)).le⟩
  | succ i ih =>
    obtain ⟨hx,hy⟩ := ih
    obtain ⟨ha,hb⟩ := A.transfers i t
    have hp := (A.bounds (i+1)).1
    constructor
    · apply nonneg_of_mul_nonneg_right _ (A.r_pos i)
      rw [ha]
      positivity
    · apply nonneg_of_mul_nonneg_right _ (A.r_pos i)
      rw [hb]
      positivity

lemma inverse_le {t : ℝ} (ht : 0 ≤ t) : (exp t)⁻¹ ≤ 1 := by
  rw [← exp_neg]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr ht)

lemma order {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : A.Y i t ≤ A.X i t := by
  induction i with
  | zero => unfold Y X; rw [initial_Y]
  | succ i ih =>
    obtain ⟨hx,hy⟩ := A.coords_nonneg i t
    have ho := mul_le_mul ((inverse_le ht).trans (one_le_exp_iff.mpr ht)) ih hy (exp_pos t).le
    have hp := mul_nonneg (sub_nonneg.mpr (A.bounds (i+1)).2) (sub_nonneg.mpr ho)
    apply le_of_mul_le_mul_left _ (A.r_pos i)
    obtain ⟨ha,hb⟩ := A.transfers i t
    rw [ha,hb]
    linarith only [hp]

lemma grows (t : ℝ) (i : ℕ) : exp t * A.X i t ≤ A.X (i+1) t := by
  have hb := (A.bounds (i+1)).1
  have hy := (A.coords_nonneg i t).2
  have ha := mul_le_mul_of_nonneg_right (A.r_le i) (A.coords_nonneg (i+1) t).1
  rw [(A.transfers i t).1,one_mul] at ha
  exact (le_add_of_nonneg_right (by positivity)).trans ha

lemma across (t : ℝ) {i j : ℕ} (h : i ≤ j) :
    A.X i t * exp (((j:ℝ)-i)*t) ≤ A.X j t := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.cast_succ,show (j:ℝ)+1-i = 1+((j:ℝ)-i) by ring,add_mul,one_mul,exp_add,
      mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (A.grows _ _)

end Mesh

end Kpz.Profile.Schur

