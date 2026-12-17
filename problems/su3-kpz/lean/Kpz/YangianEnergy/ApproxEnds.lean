import Kpz.YangianEnergy.SeamStrip

/-!
# Decay for observables concentrated near the two ends

We allow a geometric sequence of approximations supported on
increasing end strips. This applies both to a change of the Gibbs
weight and to that change multiplied by an imaginary-time insertion.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

open Kpz.Setting

variable {d n : ℕ} [NeZero d] {M D : ℝ} {η : Bond d} {X A : Obs d (n+1)}

/-- Geometric approximation by the first and last p+1 sites. -/
def EndEstimate (X : Obs d (n+1)) (D : ℝ) :=
  ∀ p ≤ n, ∃ Y, endsOnly (p+1) Y ∧ ‖Y‖ ≤ D ∧ ‖X-Y‖ ≤ D * (1/2)^p

lemma approx_decay (B : Buffer M) (he : correctionBound η (1/2) ≤ M)
    (hx : EndEstimate X D) {k r : ℕ}
    (hK : 2 * (d:ℝ)^3 ≤ B.q^k) (hr : 2*r ≤ n+1) (hr' : 1 ≤ r)
    (ha : Before (n+1-r) A) (ha' : After r A) :
    ‖connected (bondEnergy η (univ : Finset (Fin n))) 1 X A‖ ≤
      (2 + (d:ℝ)^3 * (3 * B.coeff)) * (1/2)^(r/(2*k+3)) * D * ‖A‖ := by
  let p := r / (2*k+3)
  have hp : p * (2*k+3) ≤ r := Nat.div_mul_le_self _ _
  have hp' : p + 2*(k*p) + 2*p ≤ r := by
    rw [show p + 2*(k*p) + 2*p = p * (2*k+3) by ring]
    exact hp
  have ht : k*p = 0 ∨ p+1 + 2*(k*p) + 1 ≤ r := by
    by_cases h : p = 0
    · left; simp [h]
    · have : 1 ≤ p := Nat.pos_of_ne_zero h
      right
      omega
  have hq := B.qpos
  have hc := B.coeff_pos
  have hz : (d:ℝ)^3 / B.q^k ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu := pow_le_pow_left₀ (by positivity) hz p
  rw [div_pow, ← pow_mul, ← pow_mul] at hu
  obtain ⟨Y,hy,hn,hd⟩ := hx p (by omega)
  let O := bondEnergy η (univ : Finset (Fin n))
  have h₁ := norm_connected O 1 (bondEnergy_herm _ _) (X-Y) A
  have h₂ := ends_decay B he hr (show p+1 ≤ r by omega) ht hy ha ha'
  have hv := norm_le_norm_sub_add (connected O 1 X A) (connected O 1 Y A)
  rw [← connected_sub_left] at hv
  have ha₁ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  have ha₂ : ‖connected O 1 Y A‖ ≤
      (d:ℝ)^3 * (3 * B.coeff) * (1/2)^p * D * ‖A‖ := by
    refine h₂.trans ?_
    rw [show 3*(p+1) = 3*p+3 by ring, pow_add]
    calc
      _ = (d:ℝ)^(3*p) / B.q^(k*p) * ((d:ℝ)^3 * (3 * B.coeff) * ‖Y‖ * ‖A‖) := by ring
      _ ≤ (1/2)^p * ((d:ℝ)^3 * (3 * B.coeff) * D * ‖A‖) := by
        exact mul_le_mul hu (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  exact (hv.trans (add_le_add ha₁ ha₂)).trans_eq (by unfold p; ring)

theorem approx_geometric (d : ℕ) [NeZero d] (B : Buffer M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {η : Bond d}, correctionBound η (1/2) ≤ M → ∀ {D : ℝ}, 0 ≤ D →
      ∀ {n r : ℕ} {X A : Obs d (n+1)}, EndEstimate X D → 2*r ≤ n+1 → 1 ≤ r →
        Before (n+1-r) A → After r A →
        ‖connected (bondEnergy η (univ : Finset (Fin n))) 1 X A‖ ≤ C * ρ^r * D * ‖A‖ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 * (d:ℝ)^3) B.rate
  obtain ⟨ρ,hp,hr,he⟩ := decay_base (2*k+3) (by omega)
  have hc := B.coeff_pos
  refine ⟨(2 + (d:ℝ)^3 * (3 * B.coeff))*2,ρ,by positivity,hp,hr,?_⟩
  intro η hη D hD n r X A hx hn hr' ha ha'
  refine (approx_decay B hη hx hk.le hn hr' ha ha').trans ?_
  rw [mul_assoc _ 2 (ρ^r)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he r) (by positivity)) hD) (norm_nonneg _)

end Seam
end Kpz.Yangian.Periodic
