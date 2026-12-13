module

public import Mbl.Barrier.Extension

/-!
# Extending an approximate conserved sign past a new segment

On every larger system, the cost of the new commutator depends only on
the residual interaction and the commutator of the split energies. The
external Hamiltonian can have arbitrary norm.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

variable {D : Type*} [CStarAlgebra D] {S R : Matrix ι ι ℂ}

lemma Conserved.unitary (h : Conserved H S w) (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] D) :
    φ S ∈ unitary D := by
  rw [Unitary.mem_iff, ← map_star, h.hermitian.isSelfAdjoint.star_eq, ← map_mul, h.square, map_one]
  exact ⟨rfl, rfl⟩

theorem Conserved.extend (h : Conserved H S w) (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] D)
    (R : Matrix ι ι ℂ) {X : D} (hX : Commute (φ S) X) (B : D) :
    ‖(φ H + φ R + X + B) * φ S - φ S * (φ H + φ R + X + B)‖ ≤
      33/w * ‖H*R-R*H‖ + 2*‖B‖ := by
  have hm : φ S * φ H = φ H * φ S := by rw [← map_mul, ← map_mul, h.commutes.eq]
  have hu := h.unitary φ
  rw [norm_sub_rev, mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, hX.eq, hm,
    show φ H * φ S + φ S * φ R + X * φ S + φ S * B -
        (φ H * φ S + φ R * φ S + X * φ S + B * φ S) =
        (φ S * φ R - φ R * φ S) + (φ S * B - B * φ S) by abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← map_mul, ← map_mul, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans (h.transfer R)
  · exact (norm_sub_le _ _).trans (by
      rw [CStarRing.norm_mem_unitary_mul _ hu, CStarRing.norm_mul_mem_unitary _ hu, two_mul])

/-- The single sign supplied by the field test works for all extensions at once. -/
theorem renew (hH : H.IsHermitian) (hw : 0 < w)
    (hv : ¬ QuasiVisible H T w (1/4)) (hQ : Q.IsHermitian)
    (hq : Q*Q = 1) (hc : ‖Q-T‖ ≤ 1/4) (hs : ‖H*Q-Q*H‖ ≤ w/4) :
    Conserved H (rounded hH T) w ∧ ‖rounded hH T-Q‖ ≤ 33/w * ‖H*Q-Q*H‖ ∧
    ∀ (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] D) (R : Matrix ι ι ℂ) (X B : D), Commute (φ H) X →
      ‖(φ H + φ R + X + B) * φ (rounded hH T) -
        φ (rounded hH T) * (φ H + φ R + X + B)‖ ≤ 33/w * ‖H*R-R*H‖ + 2*‖B‖ := by
  have h := rounded_conserved hH hw hv hq hc hs
  refine ⟨h, rounded_error hH hw hv hQ hq hc hs, ?_⟩
  intro φ R X B hX
  apply h.extend φ R _ B
  refine spectral_commute φ hH.eigenvectorUnitary.property (coords_spectral hH)
    (f := mark hH.eigenvectorUnitary T) ?_ hX
  intro i j hij
  exact separated hH.eigenvectorUnitary.property (coords_spectral hH) hw hv hq hc
    ((div_le_iff₀ hw).mpr (by linarith)) (by rw [hij, sub_self, abs_zero]; exact hw.le)

end Mbl.Barrier
