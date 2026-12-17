import Kpz.ModeExclusion.PulseStack
import Kpz.ModeExclusion.PulseWeighted
import Kpz.Profile.WaveFlat

/-!
# From a mesh of cuts to a consecutive average

The consecutive average over m j translates is a mean of j translates
of the m-point mesh. Its norm is controlled by the same spectral weight.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}

variable {D : ChargeSpectrum Q κ} {z : Hs d}

def meshMean (m j : ℕ) (z : Hs d) := cutMean m (fun i => Sh (-((i*j:ℕ):ℤ)) z)

lemma spread_factor (m j : ℕ) (z : Hs d) :
    spread (m*j) z = spread j (cutMean m (fun i => Sh (i*j:ℕ) z)) := by
  have hd (l : ℕ) :
      ∑ i ∈ range (l*j), Sh i z =
        ∑ i ∈ range l, ∑ a ∈ range j, Sh (↑(i*j:ℕ)+(a:ℤ)) z := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ];simp
  simp only [spread,cutMean,hd,Nat.cast_mul,_root_.mul_inv_rev,map_smul,map_sum,Sh_add,←smul_sum,
    mul_smul]
  rw [sum_comm (s:=range j)]
  simp only [add_comm]

lemma mesh_norm (m j : ℕ) (z : Hs d) :
    ‖spread (m*j) z‖ ≤ ‖meshMean m j z‖ := by
  rw [spread_factor]
  refine (spread_norm _ _).trans_eq ?_
  have he : cutMean m (fun i => Sh (i*j:ℕ) z) =
      Sh ((m-1)*j:ℕ) (meshMean m j z) := by
    rw [meshMean,cutMean,←sum_range_reflect (fun i => Sh (i*j:ℕ) z),cutMean,map_smul,map_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Sh_add,Nat.cast_mul,Nat.cast_sub (by have := mem_range.mp hi;omega)]
    push_cast
    congr 1
    ring
  rw [he,LinearIsometryEquiv.norm_map]

omit [IsMarkovKernel κ] in
lemma mesh_coefficient (hz : z ∈ D.space) (m j : ℕ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, ‖D.coefficient (meshMean m j z) p‖^2 =
      meshWeight m j p.1 * ‖D.coefficient z p‖^2 := by
  let T (i : ℕ) := D.coefficient (Sh (-((i*j:ℕ):ℤ)) z)
  have ht : ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ i : ℕ,
      T i p = Abel.phase p.1 ^ (i*j) * D.coefficient z p :=
    ae_all_iff.mpr fun i => ChargeSpectrum.shift_power_value hz _
  rw [meshMean,cutMean,map_smul,map_sum]
  filter_upwards [ht,Lp.coeFn_finsetSum (range m) T,
    Lp.coeFn_smul (m:ℂ)⁻¹ (∑ i ∈ range m, T i)] with p hp h₁ h₂
  rw [h₂,Pi.smul_apply,h₁,Finset.sum_apply]
  simp_rw [hp]
  rw [←sum_mul,norm_smul,norm_inv,Complex.norm_natCast,norm_mul,meshWeight]
  ring

omit [IsMarkovKernel κ] in
lemma mesh_square (hz : z ∈ D.space) (m j : ℕ) :
    ‖meshMean m j z‖^2 = ∫ p, meshWeight m j p.1 * ‖D.coefficient z p‖^2 ∂brillouin ⊗ₘ κ := by
  have hm : meshMean m j z ∈ D.space := D.space.smul_mem _
    (D.space.sum_mem (fun i _ => ChargeSpectrum.shift_power hz (i*j)))
  rw [← integral_congr_ae (mesh_coefficient hz m j)]
  have h := D.inner_coefficient (meshMean m j z) hm
  rw [L2.inner_def,inner_self_eq_norm_sq_to_K] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,←integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow]
  exact h.symm

end Kpz.ModeExclusion.Quantum
