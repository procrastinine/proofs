import Kpz.ThermalVertex.Current
import Kpz.ThermalCurrent.UniformPacket

/-!
# Uniform row bounds and local response

Only four estimates on a scattering row enter the renewal argument.
They compare the register spin to the chosen size, bound the loss
in conjugation, control the singleton gap and determine the ordered
coefficient of a finite sweep. The estimates use one constant at
all sufficiently large sizes and rapidity multipliers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalCurrent.ScalarBlock
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B D k p m χ b E : ℝ} {v : Fin N → ℝ}

/-- A size and rapidity estimate independent of the construction of the gate. -/
structure Good [NeZero d] (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (A : Rep G α) (R : Gate α d) (s : ℕ) (Λ B : ℝ) : Prop where
  bound : 1 ≤ B
  spin : ‖A.act v‖ ≤ B*s
  loss : (Λ*s)^2 * vertexCost R (A.act v) ^ 2 ≤ 2 * SpinInput.variance A v * B
  singleton : ∃ z : ℂ, R.ChargeGate (A.act v) (V.act v) z ∧
    1 ≤ B * (Λ*s)^2 * (1 - ‖z‖^2)
  pair : ∃ a b E : ℝ, B⁻¹ ≤ |Λ^3*s*b| ∧ |Λ^3*s*b| ≤ B ∧ Λ^4*s*E ≤ B ∧
    SweepEstimate V v A R a b E

def localCost (B : ℝ) (L : Law) (χ p m : ℝ) (J : ℂ) :=
  L.c⁻¹ / χ * (p + B*m) + L.c⁻¹ / χ * B * ‖J‖

theorem local_error {r : ℝ}
    (hΛ : 1 ≤ Λ) (hs : Λ^2 ≤ r) (hk : |k| * (Λ*r)^2 ≤ 1)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (he : Λ^4*r*E ≤ B) :
    Λ^3 * r * (|k| * p + E * m) ≤ (p + B*m)/Λ := by
  rw [le_div_iff₀ (zero_lt_one.trans_le hΛ)]
  nlinarith only [mul_le_mul_of_nonneg_right (FamilySize.phase_small hΛ hs hk) hp,
    mul_le_mul_of_nonneg_right he hm]

theorem local_estimates {r : ℝ} {L : Law} {f : ℂ →L[ℂ] ℂ} {J : ℂ}
    (hΛ : 1 ≤ Λ) (hs : Λ^2 ≤ r) (hk : |k| * (Λ*r)^2 ≤ 1)
    (hc : 0 < χ) (hp : 0 ≤ p) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hd : localCost B L χ p m J ≤ D)
    (hl : B⁻¹ ≤ |Λ^3*r*b|) (hu : |Λ^3*r*b| ≤ B) (he : Λ^4*r*E ≤ B)
    (hf : ‖f 1 * (χ:ℂ) - (b:ℂ)*J‖ ≤ |k| * p + E*m) :
    ∃ a : ℝ, L.c⁻¹/χ * B⁻¹ ≤ |a| ∧
      ‖rescale L Λ r f 1‖ ≤ D ∧ ‖(a:ℂ)*J - rescale L Λ r f 1‖ ≤ D/Λ := by
  let a := L.c⁻¹ / χ * (Λ^3*r*b)
  let F := L.c⁻¹ / χ * (p + B*m)
  have hc' := L.cpos
  have hB' := zero_lt_one.trans_le hB
  have hΛ' := zero_lt_one.trans_le hΛ
  have hs' := (sq_pos_of_pos hΛ').trans_le hs
  have ha : |a| = L.c⁻¹ / χ * |Λ^3*r*b| := by
    rw [abs_mul,abs_of_pos (show 0 < L.c⁻¹/χ by positivity)]
  have he' : ‖(a:ℂ)*J - rescale L Λ r f 1‖ ≤ F/Λ := by
    refine (FamilySize.normalize_current hΛ hs' hc hf).trans ?_
    unfold F
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (local_error hΛ hs hk hp hm he) (by positivity)
  refine ⟨a,ha.symm ▸ mul_le_mul_of_nonneg_left hl (by positivity),?_,
    he'.trans (div_le_div_of_nonneg_right ?_ hΛ'.le)⟩
  · have hf' : F/Λ ≤ F := div_le_self (by unfold F; positivity) hΛ
    have hj : ‖(a:ℂ)*J‖ ≤ L.c⁻¹ / χ * B * ‖J‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,ha]
      gcongr
    rw [norm_sub_rev] at he'
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add (he'.trans hf') hj).trans hd)
  exact (le_add_of_nonneg_right (by positivity)).trans hd

end Kpz.ThermalVertex
