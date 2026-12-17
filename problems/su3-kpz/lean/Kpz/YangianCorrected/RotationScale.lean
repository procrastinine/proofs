import Kpz.YangianCorrected.RotationResidue

/-!
# The normalized symmetric spin and its Casimir
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {s p : ℕ} {z : ℂ} {K D b : ℝ}
open Metric

def cas (s : ℕ) : ℂ := ((s:ℂ)⁻¹)^2 * ((s:ℂ)*(s+2)/4)
def rate (s : ℕ) : ℂ := (s:ℂ)⁻¹ * Complex.I

lemma norm_rate (s : ℕ) : ‖rate s‖ = (s:ℝ)⁻¹ := by
  rw [rate,norm_mul,Complex.norm_I,norm_inv,Complex.norm_natCast,mul_one]

lemma norm_cas (hs : 0 < s) : ‖cas s‖ ≤ 1 := by
  have he : (s:ℂ)*(s+2)/4 = ((s:ℝ)*(s+2)/4:ℝ) := by push_cast;rfl
  rw [cas,he,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,
    Complex.norm_of_nonneg (by positivity)]
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₂ : 0 < (s:ℝ) := by positivity
  field_simp
  linarith

lemma normal_link {x y z : A} (h : x*y-y*x = Complex.I • z) (s : ℕ) :
    ((s:ℂ)⁻¹ • x)*((s:ℂ)⁻¹ • y) - ((s:ℂ)⁻¹ • y)*((s:ℂ)⁻¹ • x) =
      rate s • ((s:ℂ)⁻¹ • z) := by
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,← smul_sub,← smul_sub,
    h,rate,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

variable {α : Type} [Fintype α] [DecidableEq α]

lemma normalized_aux (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    Normalized (normal s (jointAux α s)) (cas s) (rate s) := by
  have he (i j k : Fin 3) (h : ⁅spin s i,spin s j⁆ = Complex.I • spin s k) :
      jointAux α s i * jointAux α s j - jointAux α s j * jointAux α s i =
        Complex.I • jointAux α s k := by
    rw [Ring.lie_def] at h
    simp only [jointAux,Function.comp_apply,← map_mul,← map_sub,h,map_smul]
  refine ⟨?_,normal_link (he 0 1 2 (vector s).xy) s,
    normal_link (he 1 2 0 (vector s).yz) s,normal_link (he 2 0 1 (vector s).zx) s⟩
  simp only [dot,normal,Pi.smul_apply,jointAux,Function.comp_apply,smul_mul_assoc,
    mul_smul_comm,← Finset.smul_sum,← map_mul,← map_sum,casimir,map_smul,map_one,cas,
    pow_two,mul_smul]

lemma normal_aux_norm (α : Type) [Fintype α] [DecidableEq α] (hs : 0 < s) :
    ‖normal s (jointAux α s)‖ ≤ 1 := by
  rw [normal,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one]
  exact jointAux_norm α hs

def discrepancy (s : ℕ) (T Q : Cartesian A) (U : Aˣ) (z : ℂ) :=
  scalarFactor (cas s) z • change T U + leading (normal s T) Q z

lemma discrepancy_one (s : ℕ) (T : Cartesian A) (z : ℂ) :
    discrepancy s T 0 1 z = 0 := by
  rw [discrepancy,change,act_one,leading,map_zero,map_zero]
  simp

theorem discrepancy_bound {Q Z : Cartesian (PairM (SymIdx 2 s) α)}
    {U : (PairM (SymIdx 2 s) α)ˣ} (hs : 0 < s) (hu : Bounded U 2)
    (hc : Conserves U (jointAux α s) Q) (hK : 1 ≤ K) (hQ : ‖Q‖ ≤ K)
    (hZ : ‖Z‖ ≤ K) (hz : ‖z‖ ≤ 1)
    (he : ∀ i, ‖equation s (jointAux α s) Q Z U z i‖ ≤ 24*K/s) :
    ‖discrepancy s (jointAux α s) Q U z‖ ≤ 800*K^2/s := by
  have hk := zero_le_one.trans hK
  have h₁ := residue_le hs hu hc hK hQ hZ hz he
  have h₂ : ‖change (jointAux α s) U + (2:ℂ) • Q‖ ≤ 5*K := by
    rw [hc.transfer,two_smul,sub_add_add_cancel]
    exact (norm_add_le ..).trans ((add_le_add (hu.two hQ) hQ).trans_eq (by ring))
  refine ((normalized_aux α s).estimate (normal_aux_norm α hs) (norm_cas hs)
    hz Q (change (jointAux α s) U)).trans ?_
  rw [norm_rate]
  calc
    _ ≤ 8*(93*K^2/s) + (s:ℝ)⁻¹*(7*(5*K)) := by gcongr
    _ ≤ 800*K^2/s := by
      have h₃ : 0 < (s:ℝ) := by positivity
      field_simp
      nlinarith

end Kpz.Yangian.Corrected.Symmetric.Rotation

