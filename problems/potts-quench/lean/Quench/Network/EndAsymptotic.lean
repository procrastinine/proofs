module

public import Quench.Network.Limit
public import Quench.Network.Symmetry

/-!
# The neutral covariance of a single eigenvector at free ends
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Ground

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
    {P : Network J E} {σ : C → ℝ}
variable [Nonempty C] (Ω : Ground P C) {y : (J → C) → ℝ} {e : ℝ}

open Slab

theorem norm_tendsto (hp : ∀ j, 0 < P.field j) :
    Tendsto (fun m : ℕ => Slab.norm (P.heat C Ω.energy m)) atTop
      (𝓝 (Slab.norm (Perron.projection Ω.x))) :=
  norm_limit ((Ω.heat_limit hp).comp tendsto_natCast_atTop_atTop)

theorem norm_positive : 0 < Slab.norm (Perron.projection Ω.x) := by
  unfold Slab.norm dotProduct mulVec
  simp only [Pi.one_apply,one_mul,mul_one,dotProduct]
  exact sum_pos (fun i _ => sum_pos (fun j _ => Perron.projection_positive Ω.pos i j)
    univ_nonempty) univ_nonempty

theorem mean_eigen (he : P.H C *ᵥ y = e • y) (z : (J → C) → ℝ) (t : ℝ) :
    mean (P.heat C Ω.energy t) z y =
    Real.exp (t*(Ω.energy-e)) * (z ⬝ᵥ y) / Slab.norm (P.heat C Ω.energy t) := by
  rw [mean,heat,Heat.eigen_exp he,dotProduct_smul,smul_eq_mul]

theorem mean_reverse (y z : (J → C) → ℝ) (t : ℝ) :
    mean (P.heat C Ω.energy t) y z = mean (P.heat C Ω.energy t) z y := by
  rw [mean,mean,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,P.heat_symm,dotProduct_comm]

theorem rescaled_cov (he : P.H C *ᵥ y = e • y) (t : ℝ) (ht : 0 ≤ t) :
    cov (P.heat C Ω.energy t) y y *
      (Slab.norm (P.heat C Ω.energy t) / Real.exp (t*(Ω.energy-e))) =
    y ⬝ᵥ y - Real.exp (t*(Ω.energy-e)) / Slab.norm (P.heat C Ω.energy t) *
      ((1 : (J → C) → ℝ) ⬝ᵥ y)^2 := by
  rw [cov,Ω.mean_reverse y 1]
  simp only [Ω.mean_eigen he]
  have := Slab.norm_pos P C Ω.energy ht
  field_simp

theorem cov_leading (hp : ∀ j, 0 < P.field j) (he : P.H C *ᵥ y = e • y)
    (h : Ω.energy < e) :
    Tendsto (fun m : ℕ => cov (P.heat C Ω.energy m) y y *
      (Slab.norm (P.heat C Ω.energy m) / Real.exp (m*(Ω.energy-e)))) atTop (𝓝 (y ⬝ᵥ y)) := by
  have hx := (Heat.vanish h).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((hx.div (Ω.norm_tendsto hp) Ω.norm_positive.ne').mul_const
    (((1 : (J → C) → ℝ) ⬝ᵥ y)^2)).const_sub (y ⬝ᵥ y)
  rw [zero_div,zero_mul,sub_zero] at ht
  exact ht.congr fun m => (Ω.rescaled_cov he m (Nat.cast_nonneg _)).symm

theorem First.form (L : Ω.First σ) (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)
    (v : (J → C) → ℝ) (h : v ⬝ᵥ Ω.x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      v ⬝ᵥ (P.heat C Ω.energy t *ᵥ v) ≤ K * Real.exp (t * (Ω.energy - L.level)) := by
  obtain ⟨K,hK,hb⟩ := Ω.magnet_controls hp hq hσ hσ₀ v h
  have hn := Heat.norm_pos (show Ω.magnet σ ≠ 0 from fun hh => by
    have hp := L.positive
    simp [hh] at hp)
  refine ⟨K*(Ω.magnet σ ⬝ᵥ Ω.magnet σ),mul_pos hK hn,fun t ht => ?_⟩
  rw [mul_assoc]
  exact (le_abs_self _).trans ((hb t ht).trans
    (mul_le_mul_of_nonneg_left (L.upper Ω.energy t ht) hK.le))

end Quench.FK.Network.Ground
end
