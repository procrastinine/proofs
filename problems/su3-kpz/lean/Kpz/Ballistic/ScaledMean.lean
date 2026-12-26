import Kpz.Ballistic.ScaledRegister

/-!
# Polarization per unit width

The quadratic growth of the trace form gives upper and lower estimates
for the scaled mean. The error in the lower estimate vanishes when
the dimensions grow at most polynomially.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

variable {n : ℕ → ℕ} [∀ s, NeZero (n s)] (A : ∀ s, Rep 𝔤 (Fin (n s)))
variable {s : ℕ} {lo hi : ℝ}

def singles (s : ℕ) := Generators.single (A s)

omit [∀ s, NeZero (n s)] in
lemma scaled_le (hb : (A s).cT ≤ hi*(s:ℝ)^2) :
    Real.sqrt ((N:ℝ)*(A s).cT) ≤ Real.sqrt ((N:ℝ)*hi) * s := by
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N))).trans_eq ?_
  rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]

lemma scaled_norm (p : Fin N → ℝ) (hs : 0 < s) (hb : (A s).cT ≤ hi*(s:ℝ)^2) :
    ‖perWidth (singles A) p s‖ ≤ Real.sqrt ((N:ℝ)*hi) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro b
  rw [perWidth,Pi.smul_apply,norm_smul,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg _),
    inv_mul_le_iff₀ (by positivity),mul_comm]
  change ‖(gibbs (-(A s).act p) 1 ((A s).T b)).re‖ ≤ _
  refine le_trans (Complex.abs_re_le_norm (gibbs (-(A s).act p) 1 ((A s).T b))) ?_
  refine (norm_gibbs_le _ _ _ (by simp [(A s).act_herm])).trans ?_
  exact (generator_bound (A s) b).trans (scaled_le A hb)

lemma scaled_lower (p : Fin N → ℝ) (hs : 0 < s)
    (ha : lo*(s:ℝ)^2 ≤ (A s).cT) (hb : (A s).cT ≤ hi*(s:ℝ)^2) :
    (p ⬝ᵥ p) * lo ≤ (p ⬝ᵥ perWidth (singles A) p s + error (n s) / s) *
      ((∑ b, |p b|) * Real.sqrt ((N:ℝ)*hi)) := by
  let D := A s
  let C := (∑ b, |p b|) * Real.sqrt ((N:ℝ)*hi)
  have hc : 0 ≤ C := by unfold C; positivity
  have hw : ‖D.act p‖ ≤ C * s := by
    unfold C
    rw [mul_assoc]
    exact (norm_act D p).trans (mul_le_mul_of_nonneg_left (scaled_le A hb) (by positivity))
  obtain ⟨J,_,⟨R⟩⟩ := resolve_two (D.act_herm p) (D.act_herm p) (Commute.refl _)
  obtain ⟨i,hit⟩ := maximum R
  have ht := near_top R i hit
  rw [Fintype.card_fin] at ht
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < (s:ℝ) by positivity))
  calc
    _ = (p ⬝ᵥ p) * (lo*(s:ℝ)^2) := mul_assoc _ _ _
    _ ≤ (p ⬝ᵥ p) * D.cT := mul_le_mul_of_nonneg_left ha (by simpa using dotProduct_self_star_nonneg p)
    _ ≤ _ := top_lower R i hit hw
    _ ≤ ((gibbs (-D.act p) 1 (D.act p)).re + error (n s)) * (C * s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [perWidth,dotProduct_smul,smul_eq_mul,polarization_dot]
      unfold C D singles Generators.single Generators.act combination Rep.act
      field_simp

end Gaps

end Kpz.Ballistic
