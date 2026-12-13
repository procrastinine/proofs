module

public import Squeezing.VelocityPointerTransfer
public import Squeezing.VelocityDirectReadout

@[expose] public section

/-!
# Applying the phase measurement to spin one-half

Both pointers measure intensive total spins. Their settings depend
only on the number of spins. In particular neither the ordered radius
nor a future observation time is used to construct the output density.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum FieldGround.Layers HybridCasimir

variable {N k : ℕ} {H : Op N} {m K β : ℝ}

def spinX (N : ℕ) := ((N:ℂ)⁻¹) • jx N
def spinY (N : ℕ) := ((N:ℂ)⁻¹) • jy N

theorem spacing_large (hn : 0 < N) : 1 ≤ Real.sqrt (N:ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hn)

theorem volume_pos (hn : 0 < N) : (0:ℝ) < N := by exact_mod_cast hn

theorem spinX_star (N : ℕ) : star (spinX N) = spinX N := by
  have hx : star (jx N) = jx N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
  rw [spinX,star_const,hx,Complex.star_def,map_inv₀,map_natCast]

theorem spinY_star (N : ℕ) : star (spinY N) = spinY N := by
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric 1 0)
  rw [spinY,star_const,hy,Complex.star_def,map_inv₀,map_natCast]

theorem intensive (A : Single) (ha : Pauli A) (hk : 1 ≤ k) (hn : 0 < N) :
    Average ((N:ℂ)⁻¹ • halfSpin N A) k (1/2) (Real.sqrt (N:ℝ)^2) := by
  have hp := volume_pos hn
  have h := (Spin.pauli ha N).smul ((N:ℂ)⁻¹)
  rw [norm_inv,Complex.norm_natCast] at h
  rw [Real.sq_sqrt hp.le]
  apply h.grow hk
  · exact le_of_eq (by ring)
  exact le_of_eq (by field_simp)

theorem spinX_local (hk : 1 ≤ k) (hn : 0 < N) :
    Local k (1/2) (Real.sqrt (N:ℝ)) (spinX N) := by
  apply local_self _ (spinX_star N)
  rw [spinX,x_halfSpin]
  exact intensive _ x_pauli hk hn

theorem spinY_local (hk : 1 ≤ k) (hn : 0 < N) :
    Local k (1/2) (Real.sqrt (N:ℝ)) (spinY N) := by
  apply local_self _ (spinY_star N)
  rw [spinY,jy,y_halfSpin]
  exact intensive _ y_pauli hk hn

theorem spinX_norm (hn : 0 < N) : ‖spinX N‖ ≤ 1 :=
  (Expansion.norm (spinX_local le_rfl hn).1).trans (by norm_num)

theorem spinY_norm (hn : 0 < N) : ‖spinY N‖ ≤ 1 :=
  (Expansion.norm (spinY_local le_rfl hn).1).trans (by norm_num)

theorem spinX_comm (N : ℕ) : comm (jz N) (spinX N) = Complex.I • spinY N := by
  rw [spinX,comm_scalar,comm_eq,(spin_algebra N).2.2,smul_comm]
  rfl

theorem spinY_comm (N : ℕ) : comm (jz N) (spinY N) = -Complex.I • spinX N := by
  rw [spinY,comm_scalar,commute_flip,comm_eq,jy,(spin_algebra N).2.1,
    ←Spin.scalar_neg,smul_comm]
  rfl

theorem spinX_slow (hn : 0 < N) : Slow (jz N) (spinX N) := by
  unfold Slow
  rw [spinX_comm,comm_scalar,spinY_comm,norm_smul,norm_smul,norm_smul,norm_neg,
    Complex.norm_I,one_mul,one_mul,one_mul]
  exact ⟨spinY_norm hn,spinX_norm hn⟩

theorem spinY_slow (hn : 0 < N) : Slow (jz N) (spinY N) := by
  unfold Slow
  rw [spinY_comm,comm_scalar,spinX_comm,norm_smul,norm_smul,norm_smul,norm_neg,
    Complex.norm_I,one_mul,one_mul,one_mul]
  exact ⟨spinX_norm hn,spinY_norm hn⟩

theorem pair_plane (N : ℕ) : spinX N + Complex.I • spinY N = Spin.plane N 1 := by
  rw [Spin.plane,Spin.bare,one_mul,Complex.ofReal_natCast,spinX,spinY,smul_add,
    smul_comm Complex.I]

theorem spin_charge (N : ℕ) : Charged (jz N) (spinX N+Complex.I • spinY N) 1 := by
  rw [pair_plane]
  exact Charged.one (Spin.raises _ _)

theorem pair_scale (N : ℕ) (hm : 0 < m) :
    spinX N+Complex.I • spinY N = (m:ℂ) • Spin.plane N m := by
  rw [pair_plane,Spin.plane,Spin.plane,smul_smul,one_mul,Complex.ofReal_mul,mul_inv,
    ←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne'),one_mul]

def meterX (hn : 0 < N) : Meter (spinX N) :=
  meter (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (spinX_star N)) (spinX_norm hn)

def meterY (hn : 0 < N) : Meter (spinY N) :=
  meter (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (spinY_star N)) (spinY_norm hn)

def sample (H : Op N) (hn : 0 < N) (β : ℝ) :=
  state H (jz N) (meterX hn) (meterY hn) (width (Real.sqrt N)) β

def mixture (hn : 0 < N) := discard (w:=width (Real.sqrt N)) (meterX hn) (meterY hn)

theorem sample_trace (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (β : ℝ) :
    basisTrace (sample H hn β) = 1 :=
  state_trace h (Axial.spin_ladder N).symmetric _ _ _ _

theorem sample_compatible (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (β : ℝ) :
    Compatible H (jz N) (sample H hn β) (mixture hn) β :=
  state_compatible h (Axial.spin_ladder N).symmetric _ _ _ _

theorem sample_work (h : H.toLinearMap.IsSymmetric) (hn : 0 < N)
    (e : Expansion H k K (K*N)) (hβ : 0 < β) :
    workload H (mixture hn) β ≤ workloadBound (k+1) K (1/2) β :=
  work_bound h (e.grow (by omega) le_rfl le_rfl) _ _
    (spinX_local (by omega) hn) (spinY_local (by omega) hn) (spacing_large hn) hβ

end Squeezing.Velocity.Pointer
