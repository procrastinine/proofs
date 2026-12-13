module

public import Squeezing.GraphEnergyMeanPrediction

@[expose] public section

/-!
# A near-optimal pressure trial with bounded covariance rows

The extra objective rewards the sum of squared one-site means. A large
row of connected two-point functions then makes a single measurement
profitable. Its information cost and its energy disturbance are both
bounded independently of the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open QuarticThermal.Distance
variable {N : ℕ} {σ ρ G : Op N} {D δ : ℝ}

/-- The cost in the linear part of the pressure after dephasing one spin. -/
def Stable (G : Op N) (D : ℝ) : Prop :=
  ∀ σ : Op N, Density σ → ∀ A : Single, Axis A → ∀ i : Fin N,
    mean σ G ≤ mean σ (pinch (halfProject (localOp A i)) G G) + D

def Rows (σ : Op N) (B : ℝ) : Prop :=
  ∀ A : Single, Axis A → ∀ i : Fin N, (∑ j, covariance σ A i j ^ 2) ≤ B

def score (G : Op N) (δ : ℝ) {σ : Op N} (d : Density σ) :=
  d.entropy + mean σ G + δ * intensity σ

def Near (G : Op N) (δ : ℝ) {σ : Op N} (d : Density σ) :=
  ∀ ρ : Op N, ∀ e : Density ρ, score G δ e ≤ score G δ d + 1

theorem near_exists (hG : G.toLinearMap.IsSymmetric) (hδ : 0 < δ) :
    ∃ σ : Op N, ∃ d : Density σ, Near G δ d := by
  let s := {x : ℝ | ∃ σ : Op N, ∃ d : Density σ, x = score G δ d}
  have hs : s.Nonempty := ⟨_,_,gibbs_density hG 0,rfl⟩
  have hb : BddAbove s := by
    obtain ⟨b,E,he⟩ := eigenbasis G hG
    let : NeZero (2^N) := ⟨by positivity⟩
    refine ⟨Real.log (partition E (-1)) + δ*(3*N),?_⟩
    rintro x ⟨ρ,d,rfl⟩
    unfold score
    linarith only [d.variational he (-1),mul_le_mul_of_nonneg_left (intensity_le d) hδ.le]
  obtain ⟨x,⟨σ,d,rfl⟩,hx⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ zero_lt_one)
  exact ⟨σ,d,fun ρ e => (le_csSup hb (show score G δ e ∈ s from ⟨ρ,e,rfl⟩)).trans
    (by linarith only [hx])⟩

namespace Near
variable {d : Density σ} (h : Near G δ d)
include h

theorem shifted (hδ : 0 < δ) (A : Single) (i : Fin N) (s : ℝ) :
    Capped (G + (δ:ℂ) • fields σ A i s) (score G δ d + 1) := by
  intro ρ e
  rw [mean_add,mean_scale]
  apply le_trans _ (h ρ e)
  rw [score,←add_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (fields_le e σ A i s) hδ.le) _

theorem bounded (hδ : 0 < δ) :
    Capped G (d.entropy + mean σ G + 3*δ*N + 1) := by
  intro ρ e
  have hh := h ρ e
  unfold score at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (intensity_le d) hδ.le,
    mul_nonneg hδ.le (intensity_nonneg ρ)]

theorem rows (hG : G.toLinearMap.IsSymmetric) (hD : Stable G D) (hδ : 0 < δ) :
    Rows σ (4+(D+2)/δ) := by
  intro A ha i
  have hs (s : ℝ) : (G + (δ:ℂ) • fields σ A i s).toLinearMap.IsSymmetric :=
    hG.add (scalar_symmetric (fields_symm _ _ _ _) δ)
  have hx := (h.shifted hδ A i 1).pinching (h.shifted hδ A i (-1)) (hs 1) (hs (-1))
    (half_symm (ha.pauli i).1) (half_sq (ha.square i)) σ d
  rw [pinch_add,pinch_scale,mean_add,mean_scale,score] at hx
  rw [←sub_le_iff_le_add',le_div_iff₀ hδ]
  linarith only [hx,hD σ d A ha i,
    mul_le_mul_of_nonneg_left (fields_gain d ha i) hδ.le,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Near

theorem select (hG : G.toLinearMap.IsSymmetric) (hD : Stable G D) (hδ : 0 < δ) :
    ∃ σ : Op N, ∃ d : Density σ, Rows σ (4+(D+2)/δ) ∧
      Capped G (d.entropy + mean σ G + 3*δ*N + 1) := by
  obtain ⟨σ,d,h⟩ := near_exists hG hδ
  exact ⟨σ,d,h.rows hG hD hδ,h.bounded hδ⟩

end Squeezing.GraphEnergy.MeanField
