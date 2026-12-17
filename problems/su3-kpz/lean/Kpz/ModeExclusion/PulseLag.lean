import Kpz.ModeExclusion.PulseChannel

/-!
# Spatial covariance bound for a scalar register observable

Predict a translated cut against any observation in the initial half-line
by iterating the one-site transfer. Summing over a lag window uses the
resolvent bound in the invariant sector. The resulting estimate is linear
in the window length for the squared norm of its sum.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

variable {x : Hs d}

/-- Predict a future register observable from the left half-line. -/
lemma future (G : Gate ι d) (A : Mat ι) (hx : x ∈ HL (Set.Iic 0)) (m : ℕ) :
    ⟪x,G.bn A m⟫_ℂ = ⟪x,G.bn ((channel G)^[m] A) 0⟫_ℂ := by
  rw [bn_translate,inner_Sh]
  induction m generalizing x with
  | zero => simp [Sh_zero]
  | succ m ih =>
    rw [Nat.cast_succ, neg_add, ← Sh_add, ih (shift_left_mem hx), inner_shift_bn G _
      hx, Function.iterate_succ_apply']
    rfl

lemma future_sum (G : Gate ι d) (A : Mat ι) (hx : x ∈ HL (Set.Iic 0)) (m : ℕ) :
    (∑ i ∈ range m, ⟪x,G.bn A i⟫_ℂ) = ⟪x,G.bn (∑ i ∈ range m,(channel G)^[i] A) 0⟫_ℂ := by
  induction m with
  | zero =>
    have hz : G.bn 0 0 = 0 := by simpa using bn_smul G A 0 0
    simp [hz]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, future G A hx, bn_add, inner_add_right]

lemma Product.window {G : Gate (ι × κ) d} (h : Product G R W v)
    (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) (hi : Invariant R W D) (ht : tauA D = 0)
    (hx : x ∈ HL (Set.Iic 0)) (m : ℕ) :
    S.V.cT * ‖∑ i ∈ range m, ⟪x,G.bn D i⟫_ℂ‖ ≤
      ‖x‖ * (8 * (halfWidth b t ^ 2 + v^2) * normalizedHS D) := by
  rw [future_sum G D hx]
  apply (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (G.norm_bn_le _) (norm_nonneg _))) S.cV_pos.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.partial hS ha ha₁ hb hb₁ hw hi ht m) (norm_nonneg _)

/-- A bound on all initial partial sums of the autocorrelation yields
a linear estimate on the variance, without absolute summation. -/
lemma translate_bound (x : Hs d) {c L : ℝ} (hc : 0 < c)
    (h : ∀ m : ℕ, c * ‖∑ i ∈ range m, ⟪x, Sh i x⟫_ℂ‖ ≤ L) (m : ℕ) :
    c * ‖∑ i ∈ range m, Sh i x‖^2 ≤ 2*m*L := by
  induction m with
  | zero => simp
  | succ m ih =>
    let F (j : ℕ) := ∑ i ∈ range j, Sh i x
    have he : F (m+1) - x = Sh 1 (F m) := by
      dsimp [F]
      rw [sum_range_succ', map_sum, Nat.cast_zero, Sh_zero, add_sub_cancel_right]
      simp_rw [Nat.cast_succ,Sh_add,add_comm (1:ℤ)]
    have hz := congrArg (fun y => ‖y‖^2) he
    rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re,
      LinearIsometryEquiv.norm_map] at hz
    have hb := h (m+1)
    rw [← inner_sum] at hb
    have hu := (mul_le_mul_of_nonneg_left
      (Complex.re_le_norm ⟪x,F (m+1)⟫_ℂ) hc.le).trans hb
    change c * ‖F m‖ ^ 2 ≤ _ at ih
    change c * ‖F (m+1)‖ ^ 2 ≤ _
    rw [Nat.cast_succ]
    linarith only [ih,hu,congrArg (fun z : ℝ => c*z) hz,mul_nonneg hc.le (sq_nonneg ‖x‖)]

theorem Product.spatial {G : Gate (ι × κ) d} (h : Product G R W v)
    (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) (hi : Invariant R W D) (ht : tauA D = 0)
    (m : ℕ) :
    S.V.cT * ‖∑ i ∈ range m, G.bn D i‖^2 ≤
      16 * m * (halfWidth b t ^ 2 + v^2) * normalizedHS D^2 := by
  have hf := h.window hS ha ha₁ hb hb₁ hw hi ht (G.bn_mem (Q := D) 0)
  have he (i : ℕ) := bn_translate G D i
  simp_rw [he] at hf ⊢
  apply (translate_bound _ S.cV_pos hf m).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (G.norm_bn_le (Q:=D) 0)
    (mul_nonneg (by positivity) (normalizedHS_nonneg _))) (by positivity)).trans_eq ?_
  unfold normalizedHS
  ring

end Kpz.ModeExclusion.Quantum
