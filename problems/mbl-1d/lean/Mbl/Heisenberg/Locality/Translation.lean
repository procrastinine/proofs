module

public import Mbl.Heisenberg.Disorder
public import Mbl.Heisenberg.Locality.Correlation
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Translation covariance

A shift of the longitudinal fields is equivalent to a relabeling of
sites. The finite matrix identities pass to the infinite-volume limit
because translation preserves exhaustion by finite volumes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator
open Filter
open scoped Topology

namespace Locality

variable {Λ : Finset ℤ} {i k : ℤ}

def translate (k : ℤ) (Λ : Finset ℤ) : Finset ℤ := Λ.image (k + ·)

@[simp] theorem mem_translate : k + i ∈ translate k Λ ↔ i ∈ Λ := by simp [translate]

theorem translate_tendsto (k : ℤ) : Tendsto (translate k) atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  filter_upwards [eventually_ge_atTop (S.image (· - k))] with Λ hΛ
  intro i hi
  exact mem_image.mpr ⟨i-k, hΛ (mem_image_of_mem (· - k) hi), by omega⟩

def translateSite (k : ℤ) (Λ : Finset ℤ) : ↥Λ ≃ ↥(translate k Λ) where
  toFun i := ⟨k + i.val, mem_translate.mpr i.property⟩
  invFun j := ⟨j.val - k, by
    apply (mem_translate (k := k)).mp
    rw [add_sub_cancel]
    exact j.property⟩
  left_inv i := Subtype.ext (by dsimp; omega)
  right_inv i := Subtype.ext (by dsimp; omega)

def translateConfig (k : ℤ) (Λ : Finset ℤ) : Config (translate k Λ) ≃ Config Λ where
  toFun s := s ∘ translateSite k Λ
  invFun s := s ∘ (translateSite k Λ).symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

def translateOp (k : ℤ) (Λ : Finset ℤ) : Op Λ ≃⋆ₐ[ℂ] Op (translate k Λ) :=
  Matrix.reindexStarAlgEquiv ℂ ℂ (translateConfig k Λ).symm

theorem translateOp_apply (k : ℤ) (A : Op Λ) (s r : Config (translate k Λ)) :
    translateOp k Λ A s r = A (translateConfig k Λ s) (translateConfig k Λ r) := rfl

theorem translateOp_Z (k : ℤ) (Λ : Finset ℤ) (i : ℤ) :
    translateOp k Λ (Z Λ i) = Z (translate k Λ) (k+i) := by
  by_cases hi : i ∈ Λ
  · rw [Z, dite_eq_left hi, Z, dite_eq_left (mem_translate.mpr hi)]
    ext s r
    rw [translateOp_apply, Ising.siteZ, Ising.siteZ, realDiag, realDiag,
      diagonal_apply, diagonal_apply]
    simp only [(translateConfig k Λ).injective.eq_iff]
    rfl
  · simp [Z, hi]

private theorem translate_swap (k : ℤ) (i j : ↥Λ) (s : Config (translate k Λ)) :
    translateConfig k Λ (swapSites (translateSite k Λ i) (translateSite k Λ j) s) =
      swapSites i j (translateConfig k Λ s) := by
  let e := translateSite k Λ
  funext p
  change s (Equiv.swap (e i) (e j) (e p)) = s (e (Equiv.swap i j p))
  by_cases hi : p = i
  · subst p
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases hj : p = j
  · subst p
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hi) (e.injective.ne hj),
    Equiv.swap_apply_of_ne_of_ne hi hj]

theorem translateOp_swapOp (k : ℤ) (i j : ↥Λ) :
    translateOp k Λ (swapOp i j) =
      swapOp (translateSite k Λ i) (translateSite k Λ j) := by
  ext s r
  rw [translateOp_apply, swapOp, swapOp, Matrix.of_apply, Matrix.of_apply, ← translate_swap]
  simp only [(translateConfig k Λ).injective.eq_iff]

theorem translateOp_exchange (k : ℤ) (Λ : Finset ℤ) (i : ℤ) :
    translateOp k Λ (exchange Λ i) = exchange (translate k Λ) (k+i) := by
  by_cases h : i ∈ Λ ∧ i+1 ∈ Λ
  · have h' : k+i ∈ translate k Λ ∧ k+i+1 ∈ translate k Λ := by
      simpa only [add_assoc, mem_translate] using h
    rw [exchange, dite_eq_left h, exchange, dite_eq_left h', map_sub, map_smul, map_smul,
      map_one, translateOp_swapOp]
    have he : translateSite k Λ (⟨i+1,h.2⟩ : ↥Λ) = ⟨k+i+1,h'.2⟩ :=
      Subtype.ext (add_assoc _ _ _).symm
    rw [he]
    rfl
  · simp [exchange, add_assoc, h]

theorem translateOp_H (k : ℤ) (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) :
    translateOp k Λ (H Λ W (shift k ω)) = H (translate k Λ) W ω := by
  rw [H, map_sum, H]
  conv_rhs => arg 1; rw [translate]
  rw [sum_image (add_right_injective k).injOn]
  exact sum_congr rfl fun i _ => by
    rw [map_add, translateOp_exchange, map_smul, translateOp_Z]
    rfl

theorem translateOp_propagator (k : ℤ) (A : Op Λ) (t : ℝ) :
    translateOp k Λ (propagator A t) = propagator (translateOp k Λ A) t := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [propagator, NormedSpace.map_exp _ (StarAlgEquiv.isometry (translateOp k Λ)).continuous,
    propagator, ← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]

theorem translateOp_orbit (k : ℤ) (H X : Op Λ) (t : ℝ) :
    translateOp k Λ (orbit H X t) = orbit (translateOp k Λ H) (translateOp k Λ X) t := by
  simp only [orbit, mixedOrbit, map_mul, map_star, translateOp_propagator]

theorem normalizedTrace_translateOp (k : ℤ) (A : Op Λ) :
    normalizedTrace (translateOp k Λ A) = normalizedTrace A := by
  have he : trace (translateOp k Λ A) = trace A :=
    (translateConfig k Λ).sum_comp fun x => A x x
  rw [normalizedTrace, he, Fintype.card_congr (translateConfig k Λ)]
  rfl

end Locality

open Locality

theorem finiteCorr_shift (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (k i j : ℤ) (t : ℝ) :
    finiteCorr Λ W (shift k ω) i j t = finiteCorr (translate k Λ) W ω (k+i) (k+j) t := by
  rw [finiteCorr, ← normalizedTrace_translateOp k, map_mul, translateOp_orbit,
    translateOp_H, translateOp_Z, translateOp_Z]
  rfl

theorem lineCorr_shift (W : ℝ) (ω : ℤ → ℝ) (k i j : ℤ) (t : ℝ) :
    lineCorr W (shift k ω) i j t = lineCorr W ω (k+i) (k+j) t := by
  refine tendsto_nhds_unique (finiteCorr_tendsto W (shift k ω) i j t) ?_
  exact ((finiteCorr_tendsto W ω (k+i) (k+j) t).comp (translate_tendsto k)).congr
    (fun Λ => (finiteCorr_shift Λ W ω k i j t).symm)

end Mbl.Heisenberg
