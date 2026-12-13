module

public import Mbl.Counting.BlockWindow

/-!
# Matrix evolution on the Hilbert space of square-summable entries

Vectorizing the entries gives a Hilbert space on which conjugation by a
unitary is isometric. We use it to apply the time average estimates to a
Gibbs state, by multiplying observables on the right by the square root
of the density matrix before vectorizing.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Memory Mbl.Limits Matrix NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

abbrev HS (K : Type*) [Fintype K] := EuclideanSpace ℂ (K × K)

variable {K : Type*} [Fintype K]

/-- Write the columns of a matrix as a single Hilbert space vector. -/
def pack : Matrix K K ℂ ≃ₗ[ℂ] HS K where
  toFun X := WithLp.toLp 2 fun p => X p.2 p.1
  invFun x := Matrix.of fun i j => x (j,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv x := by ext ⟨i,j⟩; rfl

lemma pack_inner (X Y : Matrix K K ℂ) : ⟪pack X,pack Y⟫_ℂ = trace (star X * Y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct,
    Fintype.sum_prod_type]
  rfl

lemma pack_norm_sq (X : Matrix K K ℂ) : ‖pack X‖^2 = (trace (star X * X)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), pack_inner]
  rfl

variable [DecidableEq K] {G : Matrix K K ℂ}

lemma pack_mul_le (X Y : Matrix K K ℂ) : ‖pack (X * Y)‖ ≤ ‖X‖ * ‖pack Y‖ := by
  have h := Mbl.Counting.mass_mul_le (Matrix.PosSemidef.one (n := K) (R := ℂ)) X Y
  simp only [Mbl.Counting.mass_trace,mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, pack_norm_sq, pack_norm_sq]

lemma orbit_add (G X : Matrix K K ℂ) (s t : ℝ) :
    orbit G X (s+t) = orbit G (orbit G X t) s := by
  have he : propagator G (s+t) = propagator G s * propagator G t := by
    let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [propagator,propagator,propagator,add_smul]
    exact exp_add_of_commute (((Commute.refl (Complex.I • G)).smul_left s).smul_right t)
  simp only [orbit,mixedOrbit,he,star_mul,mul_assoc]

theorem pack_orbit_norm (hG : IsSelfAdjoint G) (X : Matrix K K ℂ) (t : ℝ) :
    ‖pack (orbit G X t)‖ = ‖pack X‖ := by
  have hU := (Unitary.mem_iff.mp (propagator_unitary hG t)).1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : star (orbit G X t) = orbit G (star X) t := by
    simp only [orbit, mixedOrbit, star_mul, star_star, mul_assoc]
  rw [pack_norm_sq, pack_norm_sq, he, ← orbit_mul hG, orbit, mixedOrbit,
    trace_mul_cycle, hU, one_mul]

def evolution (hG : IsSelfAdjoint G) (t : ℝ) : HS K ≃ₗᵢ[ℂ] HS K where
  toFun x := pack (orbit G (pack.symm x) t)
  invFun x := pack (orbit G (pack.symm x) (-t))
  map_add' x y := by simp only [map_add, orbit, mixedOrbit, mul_add, add_mul]
  map_smul' c x := by
    simp only [map_smul, orbit, mixedOrbit, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    change pack (orbit _ (pack.symm (pack _)) _) = x
    simp only [LinearEquiv.symm_apply_apply, ← orbit_add, neg_add_cancel,
      orbit_zero, LinearEquiv.apply_symm_apply]
  right_inv x := by
    change pack (orbit _ (pack.symm (pack _)) _) = x
    simp only [LinearEquiv.symm_apply_apply, ← orbit_add, add_neg_cancel,
      orbit_zero, LinearEquiv.apply_symm_apply]
  norm_map' x := by
    change ‖pack (orbit _ _ _)‖ = _
    rw [pack_orbit_norm hG, LinearEquiv.apply_symm_apply]

lemma evolution_pack (hG : IsSelfAdjoint G) (X : Matrix K K ℂ) (t : ℝ) :
    evolution hG t (pack X) = pack (orbit G X t) := by
  change pack (orbit G (pack.symm (pack X)) t) = _
  rw [LinearEquiv.symm_apply_apply]

def dynamics (hG : IsSelfAdjoint G) : Dynamics (HS K) where
  U := evolution hG
  zero x := by
    obtain ⟨X,rfl⟩ := pack.surjective x
    rw [evolution_pack, orbit_zero]
  add s t x := by
    obtain ⟨X,rfl⟩ := pack.surjective x
    rw [evolution_pack, evolution_pack, evolution_pack, orbit_add]
  continuous x := by
    obtain ⟨X,rfl⟩ := pack.surjective x
    simp_rw [evolution_pack]
    exact pack.toContinuousLinearEquiv.continuous.comp
      (continuous_iff_continuousAt.mpr fun t =>
        (mixedOrbit_hasDerivAt hG G X t).continuousAt)

lemma derivative (hG : IsSelfAdjoint G) (X : Matrix K K ℂ) :
    HasDerivAt (fun t => (dynamics hG).U t (pack X))
      (pack (Complex.I • (G * X - X * G))) 0 := by
  have hd := mixedOrbit_hasDerivAt hG G X 0
  rw [mixedOrbit_zero] at hd
  change HasDerivAt (fun t => evolution hG t (pack X)) _ _
  simp_rw [evolution_pack]
  exact (pack.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd

end Mbl.Heisenberg.Thermal
