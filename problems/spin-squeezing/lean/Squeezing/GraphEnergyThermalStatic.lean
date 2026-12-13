module

public import Squeezing.GraphEnergyThermalEntropy

@[expose] public section

/-!
# Planar order in every density matrix with low energy

A deficit in planar spin length comes from the sum of two positive
quantities, the total-spin deficit and the axial second moment. The
spectral cap for the planar spin gives a bound on its mean-square
error by this same sum.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open Mixed MixedNoise GraphDynamics
variable {N : ℕ} {σ H : Op N} {c C u R w δ : ℝ}

def planeError (N : ℕ) : Op N :=
  (((1/(N:ℝ)^2):ℝ):ℂ) • planar N - ((1/4:ℝ):ℂ) • (1:Op N)

def shortfall (σ : Op N) := mean σ (deficit N) + mean σ ((jz N)^2)/N

namespace Density
variable (d : Density σ)
include d

theorem deficit_nonneg (hn : 0 < N) : 0 ≤ mean σ (deficit N) := by
  rw [d.diagonal]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (d.p_nonneg i) (deficit_pos hn _)

theorem axial_nonneg : 0 ≤ mean σ ((jz N)^2) := by
  rw [d.diagonal]
  simp_rw [ChargeTorque.z_square]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (d.p_nonneg i) (sq_nonneg _)

theorem shortfall_nonneg (hn : 0 < N) : 0 ≤ shortfall σ :=
  add_nonneg (d.deficit_nonneg hn) (div_nonneg d.axial_nonneg (Nat.cast_nonneg N))

theorem identity (hn : 0 < N) :
    (N:ℝ)*(N+2)/4 - mean σ (planar N) = N*shortfall σ := by
  unfold shortfall deficit
  rw [mean_sub,mean_scale,mean_one d.trace,mean_scale,
    show casimir N = planar N + (jz N)^2 by rfl,mean_add]
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  field_simp
  ring

theorem mean_square (hn : 0 < N) :
    0 ≤ mean σ ((planeError N)^2) ∧
      mean σ ((planeError N)^2) ≤ (N*shortfall σ + 1)/(4*(N:ℝ)^2) := by
  have hh : (planar N).toLinearMap.IsSymmetric := fun v w => planar_symm v w
  obtain ⟨b,e,he⟩ := eigenbasis (planar N) hh
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  let f := fun i => 1/(N:ℝ)^2 * e i - 1/4
  have hf (i) : planeError N (b i) = (f i:ℂ) • b i := by
    unfold planeError f
    rw [sub_apply,smul_apply,smul_apply,one_apply_eq_self,he,smul_smul,←sub_smul,
      Complex.ofReal_sub,Complex.ofReal_mul]
  have hf₂ (i) : ((planeError N)^2) (b i) = ((f i^2:ℝ):ℂ) • b i := by
    change planeError N (planeError N (b i)) = _
    rw [hf,map_smul,hf,smul_smul,Complex.ofReal_pow,pow_two]
  rw [Density.mean_eigen b hf₂]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg _) (sq_nonneg _)
  rw [←d.identity hn,Density.mean_eigen b he]
  have hi (i) : f i^2 ≤ ((N:ℝ)*(N+2)/4-e i+1)/(4*(N:ℝ)^2) := by
    have hl : 0 ≤ e i := by
      rw [←level_expval (planar N) _ _ (b.norm_eq_one i) (he i),FieldGround.planar_form]
      positivity
    have hu : e i ≤ (N:ℝ)*(N+2)/4 :=
      (level_expval _ _ _ (b.norm_eq_one i) (he i)).symm.trans_le
        (HybridCap.planar_upper _ (b.norm_eq_one i))
    unfold f
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 4*e i+2*N by positivity)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hi i) (d.nonneg (b i))
  apply hs.trans
  simp only [←mul_div_assoc,mul_add,mul_sub,mul_one,←Finset.sum_div,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,d.trace_in,one_mul]
  exact le_rfl

end Density

namespace Control
variable (h : Control H c C u R w)
include h

theorem density_lower (d : Density σ) :
    c*mean σ (deficit N) + u/N*mean σ ((jz N)^2) - R ≤ mean σ H - w := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.lower _ (d.basis.norm_eq_one i)) (d.p_nonneg i)
  simp only [mul_sub,mul_add,mul_left_comm (d.p _) c,mul_left_comm (d.p _) (u/N),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,d.sum_p,one_mul,
    ←Finset.mul_sum,←d.diagonal] at hs
  exact hs

theorem static (d : Density σ) (he : mean σ H ≤ expval H (plusX N)+δ) :
    min c u * shortfall σ ≤ 2*R+u/4+δ := by
  have hx := mul_le_mul_of_nonneg_right (min_le_left c u) (d.deficit_nonneg h.size)
  have hz := mul_le_mul_of_nonneg_right (min_le_right c u)
    (div_nonneg d.axial_nonneg (Nat.cast_nonneg N))
  have hl := h.density_lower d
  rw [div_mul_eq_mul_div, mul_div_assoc] at hl
  unfold shortfall
  linarith only [he,hl,h.polarized,hx,hz]

theorem matched_static (d : Density σ) (he : mean σ H ≤ expval H (plusX N)) :
    mean σ (deficit N) + mean σ ((jz N)^2)/N ≤ (2*R+u/4)/min c u := by
  have hx := h.static d (he.trans_eq (add_zero _).symm)
  rw [add_zero,mul_comm] at hx
  exact (le_div_iff₀ (lt_min h.positive h.axial)).mpr hx

end Control

end Squeezing.GraphEnergy.Thermal
