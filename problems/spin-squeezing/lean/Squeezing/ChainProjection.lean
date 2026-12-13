module

public import Squeezing.ChainOperators

@[expose] public section


/-! # The symmetric-subspace projector of the finite qubit chain

Two constructions are identified: averaging the actual Hilbert-space site
permutations, and the explicit orbit kernel on computational configurations.
This connects the exchange gap and compressed OAT identities for the very
same continuous linear projection.
-/
noncomputable section
namespace Squeezing.ChainProjection

open ChainOperators Exchange
open scoped BigOperators InnerProductSpace

abbrev SiteGroup (n : ℕ) := Equiv.Perm (Fin n)

def projector (n : ℕ) : ChainOperators.Op n :=
  (Fintype.card (SiteGroup n) : ℝ)⁻¹ •
    ∑ p : SiteGroup n, (permute p).toLinearIsometry.toContinuousLinearMap

theorem projector_apply {n : ℕ} (v : Space n) : projector n v =
    (Fintype.card (SiteGroup n) : ℝ)⁻¹ • ∑ p : SiteGroup n, permute p v := by
  simp only [projector, smul_apply, sum_apply]
  rfl

theorem permute_projector {n : ℕ} (g : SiteGroup n) (v : Space n) :
    permute g (projector n v) = projector n v := by
  rw [projector_apply, RCLike.real_smul_eq_coe_smul (K:=ℂ), map_smul, map_sum]
  congr 1
  simp_rw [←permute_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun p => permute p v)

theorem projector_permute {n : ℕ} (g : SiteGroup n) (v : Space n) :
    projector n (permute g v) = projector n v := by
  rw [projector_apply, projector_apply]
  congr 1
  simp_rw [←permute_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun p => permute p v)

theorem projector_range {n : ℕ} (v : Space n) : Exchange.Symmetric (fun x => projector n v x) := by
  intro p x
  exact congrArg (fun w : Space n => w x) (permute_projector p v)

theorem projector_fixes {n : ℕ} (v : Space n) (hv : Exchange.Symmetric (fun x => v x)) :
    projector n v = v := by
  have hs (p : SiteGroup n) : permute p v = v := by
    apply PiLp.ext
    intro x
    exact hv p x
  have hN : (Fintype.card (SiteGroup n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [projector_apply, hs, ←Nat.cast_smul_eq_nsmul ℝ, smul_smul,hN]

theorem projector_idempotent {n : ℕ} (v : Space n) : projector n (projector n v) = projector n v :=
  projector_fixes _ (projector_range _)

theorem projector_hermitian {n : ℕ} (v w : Space n) :
    ⟪projector n v,w⟫_ℂ = ⟪v,projector n w⟫_ℂ := by
  have h (g : SiteGroup n) : ⟪permute g v,w⟫_ℂ = ⟪v,permute g⁻¹ w⟫_ℂ := by
    have he := (permute g).inner_map_map v (permute g⁻¹ w)
    rwa [← permute_mul, mul_inv_cancel, permute_one] at he
  simp only [projector_apply, RCLike.real_smul_eq_coe_smul (K:=ℂ), inner_smul_real_left,
    inner_smul_real_right, sum_inner, inner_sum, h]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (SiteGroup n)) (fun g => ⟪v,permute g w⟫_ℂ)

private def kernelVec {n : ℕ} (v : Space n) : Space n := WithLp.toLp 2 (project fun x => v x)

private theorem kernel_hermitian_form {n : ℕ} (v w : Space n) :
    ⟪kernelVec v,w⟫_ℂ = ⟪v,kernelVec w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change (∑ x, w x * star (∑ y, kernel x y*v y)) = ∑ x, (∑ y, kernel x y*w y) * star (v x)
  simp only [star_sum, star_mul, kernel_hermitian, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The projector used in the spectral gap equals the kernel used in the OAT
compression, on every input vector. -/
theorem projector_coord {n : ℕ} (v : Space n) (x : Config n) :
    projector n v x = project (fun y => v y) x := by
  have ha (w : Space n) : kernelVec (projector n w) = projector n w := by
    apply PiLp.ext
    intro q
    exact congrFun (project_fixes (projector_range w)) q
  have hb (w : Space n) : projector n (kernelVec w) = kernelVec w :=
    projector_fixes _ (project_symmetric _)
  have H : projector n v = kernelVec v := by
    apply ext_inner_right ℂ
    intro w
    calc
      _ = ⟪kernelVec (projector n v),w⟫_ℂ := by rw [ha]
      _ = ⟪projector n v,kernelVec w⟫_ℂ := kernel_hermitian_form ..
      _ = ⟪v,projector n (kernelVec w)⟫_ℂ := projector_hermitian ..
      _ = ⟪kernelVec v,w⟫_ℂ := by rw [hb, kernel_hermitian_form]
  exact congrArg (fun z : Space n => z x) H

theorem projector_kills_exchange {n : ℕ} (v : Space n) : projector n (exchangeH n v) = 0 := by
  simp only [exchangeH, sum_apply, sub_apply,
    ContinuousLinearMap.id_apply, swapOp_apply, map_sum, map_sub, projector_permute, sub_self,
    Finset.sum_const_zero]

theorem chain_gap {n : ℕ} (hn : 0 < n) (v : Space n) :
    (1/(2*(n:ℝ)^4))*‖v-projector n v‖^2 ≤ (⟪v,exchangeH n v⟫_ℂ).re := by
  have hh := exchange_gap hn v
  rw [PathGap.offAverage_eq, ←projector_apply] at hh
  simpa [div_eq_inv_mul] using! hh

theorem compressed_anisotropy (n : ℕ) (v : Space (n+2)) (x : Config (n+2)) :
    projector (n+2) (zz n (projector (n+2) v)) x =
    (((∑ i, z x i)^2-((n+2:ℕ):ℂ)/4)/(n+2:ℕ)) * projector (n+2) v x := by
  simp only [projector_coord, zz, diagonal_apply]
  exact congrFun (projected_twisting n (fun y => v y)) x

end Squeezing.ChainProjection
