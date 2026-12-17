import Kpz.ThermalRegister.Flow
import Kpz.ThermalCurrent.Compose

/-!
# Transfer of a sector test through a correlated interval

Conjugate by the row, apply the register test, and contract the two
rows against the physical density. This defines a linear operator
on register tests. If the density is invariant then the diagonal
sector tests span an invariant subspace of this operator.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


variable (U P)

def transfer :
    Module.End ℂ (Matrix α α ℂ) →ₗ[ℂ] Module.End ℂ (Matrix α α ℂ) where
  toFun F := vadj U ∘ₗ LinearMap.mulRight ℂ (siteHom α ι P) ∘ₗ liftLin F ∘ₗ vcj U
  map_add' F G := by
    refine LinearMap.ext fun X => ?_
    have he (Z : Matrix (α × ι) (α × ι) ℂ) : liftL (F+G) Z = liftL F Z + liftL G Z :=
      blkM_ext fun a b => by rw [blkM_add, blkM_liftL, blkM_liftL, blkM_liftL]; rfl
    simp only [LinearMap.comp_apply, LinearMap.add_apply, liftLin_apply, he, map_add]
  map_smul' z F := by
    refine LinearMap.ext fun X => ?_
    have he (Z : Matrix (α × ι) (α × ι) ℂ) : liftL (z • F) Z = z • liftL F Z :=
      blkM_ext fun a b => by rw [blkM_smul, blkM_liftL, blkM_liftL]; rfl
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, liftLin_apply,
      he, map_smul]

theorem transfer_apply (F : Module.End ℂ (Matrix α α ℂ)) (X : Matrix α α ℂ) :
    transfer U P F X = vadj U (liftL F (vcj U X) * siteHom α ι P) := rfl

theorem lift_site (F : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × ι) (α × ι) ℂ) :
    liftL F (Z * siteHom α ι P) = liftL F Z * siteHom α ι P :=
  blkM_ext fun a b => by
    simp only [siteHom_apply, blkM_liftL, blkM_mul_onekron, map_sum, map_smul]

variable {U P}

/-- The unitary scattering vertex and the density share a spin symmetry.
The physical total spins may form a reducible representation. -/
structure Symmetric (A : Rep S.𝔤 α) (U : Matrix (α × ι) (α × ι) ℂ) (P : Matrix ι ι ℂ) :
    Prop where
  unitary : Uᴴ * U = 1
  positive : 0 ≤ P
  normalized : ntr P = 1
  spin : ∃ T : Fin N → Matrix ι ι ℂ, (∀ b, Commute U
    (auxHom α ι (A.T b) + siteHom α ι (T b))) ∧ ∀ b, Commute P (T b)

theorem Symmetric.inverse (h : Symmetric A U P) : Symmetric A Uᴴ P := by
  have hU := mul_eq_one_comm.mp h.unitary
  obtain ⟨T,ht,hp⟩ := h.spin
  exact ⟨by rw [conjTranspose_conjTranspose, hU], h.positive, h.normalized, T,
    fun b => comm_conjTranspose_of_unitary hU (ht b), hp⟩

theorem sweep_symmetric {R : Gate α d} (hr : Rotates R A S.V)
    {n : ℕ} {ρ : Obs d n} (hp : SpinInvariant S.V ρ) (hp₀ : 0 ≤ ρ) (hn : ntr ρ = 1) :
    Symmetric A R.Ug ρ :=
  ⟨R.Ug_unitary.1, hp₀, hn, fun b => sumSpin (S.V.T b) n, fun b => sweep_commutes (hr b) n, hp⟩

theorem Symmetric.transfer_covariant (h : Symmetric A U P) (j : Fin (Sec.k+1)) :
    Covariant A (transfer U P (Sec.P j)) := by
  obtain ⟨T,ht,hp⟩ := h.spin
  have hU := h.unitary
  have hv := mul_eq_one_comm.mp hU
  intro b
  refine LinearMap.ext fun X => ?_
  have hz : adM (auxHom α ι (A.T b) + siteHom α ι (T b)) (siteHom α ι P) = 0 := by
    rw [ad_apply, Matrix.add_mul, Matrix.mul_add, aux_site_comm, ← map_mul,
      ← map_mul, (hp b).eq, sub_self]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, transfer_apply, transfer_apply,
    vcj_adM (D := T) hU hv (fun a => (ht a).eq), liftL_adM,
    ← vadj_adM (D := T) hU hv (fun a => (ht a).eq), ad_mul]
  change _ = vadj U (_ + _ * adM (auxHom α ι (A.T b) + siteHom α ι (T b)) (siteHom α ι P))
  rw [hz, Matrix.mul_zero, add_zero]

variable (Sec U P) [Nonempty α] [Nonempty ι]

theorem transfer_trace (j : Fin (Sec.k+1)) (X Y : Matrix α α ℂ) :
    pairing X (transfer U P (Sec.P j) Y) =
      (Fintype.card α:ℂ) * ntr (P * ptrA
        ((liftL (Sec.P j) (vcj U X))ᴴ * liftL (Sec.P j) (vcj U Y))) := by
  have hα : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hι : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pairing, transfer_apply, ntr, Kpz.Rows.Finite.trace_mul_ptrA,
    Matrix.trace_mul_comm (siteHom α ι P), Matrix.mul_assoc, Sec.trace_liftL,
    lift_site, Sec.liftL_idem, trace_vcj]
  field_simp

theorem transfer_frame (i j : Fin (Sec.k+1)) :
    (∑ p : α × α, pairing (Sec.P i (unit p)) (transfer U P (Sec.P j) (Sec.P i (unit p)))) =
      (Fintype.card α:ℂ) * ntr (P * flow (A := A) Sec U i j) := by
  simp only [transfer_trace Sec, flow, Finset.mul_sum, ntr_sum]

theorem projected_sum (i : Fin (Sec.k+1)) :
    (∑ p : α × α, pairing (Sec.P i (unit p)) (Sec.P i (unit p))) =
      (dim (A := A) Sec i:ℂ) := by
  have he := (Sec.isProj i).trace
  rw [linearMap_trace_eq_sum] at he
  simp only [dim, Complex.ofReal_natCast, pairing_proj A, Sec.P_idem, pairing_unit]
  exact he

variable {Sec U P}

theorem flow_positive (i j : Fin (Sec.k+1)) : 0 ≤ flow (A := A) Sec U i j :=
  sum_nonneg fun _ _ => ptr_positive (star_mul_self_nonneg _)

theorem flow_real (hp : 0 ≤ P) (i j : Fin (Sec.k+1)) :
    0 ≤ ntr (P * flow (A := A) Sec U i j) := by
  have hc : (CFC.sqrt P)ᴴ = CFC.sqrt P := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)
  have ht := ThermalState.trace_nonneg
    (sandwich_nonneg (flow_positive (A := A) (Sec := Sec) (U := U) i j) (CFC.sqrt P))
  rw [trace_mul_cycle, hc, CFC.sqrt_mul_sqrt_self P] at ht
  rw [ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩) ht

theorem kernel_nonneg (hp : 0 ≤ P) (i j : Fin (Sec.k+1)) :
    0 ≤ kernel (A := A) Sec U P i j := by
  exact mul_nonneg (div_nonneg (by positivity) (dim_pos (A := A) Sec i).le)
    (Complex.nonneg_iff.mp (flow_real hp i j)).1

theorem Symmetric.sector (h : Symmetric A U P) (i j : Fin (Sec.k+1)) (X : Matrix α α ℂ) :
    transfer U P (Sec.P j) (Sec.P i X) = (kernel (A := A) Sec U P i j:ℂ) • Sec.P i X := by
  obtain ⟨z,hz⟩ := (h.transfer_covariant j).diagonal Sec i
  have he := transfer_frame Sec U P i j
  simp only [hz, pairing_smul', ← Finset.mul_sum, projected_sum] at he
  have hreal := (Complex.nonneg_iff.mp (flow_real (A := A) (Sec := Sec) (U := U) h.positive i j)).2
  have hn := Complex.ofReal_ne_zero.mpr (dim_pos (A := A) Sec i).ne'
  rw [hz, kernel, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hreal.symm)]
  refine congrArg (fun r : ℂ => r • Sec.P i X) ?_
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  exact he

end Kpz.ThermalRegister
