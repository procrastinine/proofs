import Kpz.Fluctuation.CurrentDensity
import Kpz.Profile.WaveFlat

/-!
# Spatial sums in the charge spectrum

The spectral density of a sum of translates differs from that of
one translate by the squared modulus of a geometric sum. Comparing
with a normalized spin fixes its integral, including the factor of
the number of sites.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

open Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
open Kpz.ZeroMomentum

variable [IsMarkovKernel κ] {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {hS : IsDefiningSU S} {J : JointRows hS q Q κ}
  {C : Cutoff} {ε t : ℝ} {B : ℝ}

open Frequency

variable {x : Hs d}

def spatialSum (m : ℕ) (x : Hs d) := ∑ j ∈ range m, Sh (-(j:ℤ)) x

def spatialFactor (m : ℕ) (k : ℝ) := ∑ j ∈ range m, Abel.phase k ^ j

omit [IsMarkovKernel κ] in
lemma spatial_mem (hx : x ∈ D.space) (m : ℕ) : spatialSum m x ∈ D.space :=
  D.space.sum_mem fun j _ => ChargeSpectrum.shift_power hx j

omit [IsMarkovKernel κ] in
lemma spatial_value (hx : x ∈ D.space) (m : ℕ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (spatialSum m x) p =
      spatialFactor m p.1 * D.coefficient x p := by
  induction m with
  | zero =>
    simp only [spatialSum,spatialFactor,range_zero,Finset.sum_empty,zero_mul,map_zero]
    exact Lp.coeFn_zero _ _ _
  | succ m ih =>
    have h : spatialSum (m+1) x = spatialSum m x + Sh (-(m:ℤ)) x := sum_range_succ _ _
    rw [h,map_add]
    filter_upwards [ih,ChargeSpectrum.shift_power_value hx m,
      Lp.coeFn_add (D.coefficient (spatialSum m x)) (D.coefficient (Sh (-(m:ℤ)) x))]
      with p ha hb he
    rw [he,Pi.add_apply,ha,hb,spatialFactor,spatialFactor,sum_range_succ,add_mul]

lemma spatial_density (hx : x ∈ D.space) (m : ℕ) :
    ∀ᵐ k ∂brillouin, D.density (spatialSum m x) k = ‖spatialFactor m k‖^2 * D.density x k := by
  filter_upwards [Measure.ae_ae_of_ae_compProd (spatial_value hx m)] with k hk
  rw [ChargeSpectrum.density,ChargeSpectrum.density,← integral_const_mul]
  exact integral_congr_ae (hk.mono fun z hz => by simp only [hz,norm_mul,mul_pow])

lemma density_mass (hx : x ∈ D.space) :
    ∫ k, D.density x k ∂brillouin = ‖x‖^2 := by
  rw [coefficient_norm_sq hx,Measure.integral_compProd ((Lp.memLp _).norm.integrable_sq)]
  rfl

lemma charge_flat (D : ChargeSpectrum Q κ) :
    ∀ᵐ k ∂brillouin, D.density (qv Q 0) k = 1 := by
  have he := Measure.ae_ae_of_ae_compProd D.normalized
  filter_upwards [he] with k hk
  rw [ChargeSpectrum.density,D.coefficient_of_mem D.charge]
  have h := integral_congr_ae (μ := κ k)
    (f := fun z => ‖D.transform ⟨_,D.charge⟩ (k,z)‖^2) (g := fun _ => (1:ℝ))
    (hk.mono fun z hz => by simp [hz])
  exact h.trans (by simp)

lemma spatial_spin (q : Mat (Fin d)) (m : ℕ) :
    spatialSum m (qv q 0) = qL q (1-(m:ℤ)) m := by
  simp only [spatialSum,Sh_qv,zero_add,qL]
  rw [← sum_range_reflect]
  exact sum_congr rfl fun i hi => congrArg (qv q) (by have := mem_range.mp hi; omega)

lemma block_norm (hH : qᴴ = q) (ht : trace q = 0) (b : ℤ) (m : ℕ) :
    ‖qL q b m‖^2 = m * chi q := by
  apply Complex.ofReal_injective
  have he : ⟪qL q b m,qL q b m⟫_ℂ = (‖qL q b m‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← he]
  simp only [qL,sum_inner,inner_sum,Kpz.Rows.inner_qv_qv hH ht]
  simp
  rw [← sum_filter,filter_true_of_mem (fun i hi => mem_range.mp hi)]
  simp

lemma spatial_bound (hx : x ∈ D.space) {B : ℝ}
    (hu : ∀ᵐ k ∂brillouin, D.density x k ≤ B)
    (hH : Qᴴ = Q) (ht : trace Q = 0) (m : ℕ) :
    ‖spatialSum m x‖^2 ≤ B * (m * chi Q) := by
  rw [← block_norm hH ht (1-(m:ℤ)) m,← spatial_spin,
      ← density_mass (spatial_mem hx m),← density_mass (spatial_mem D.charge m),
      ← integral_const_mul]
  refine integral_mono_ae (D.density_integrable _) ((D.density_integrable _).const_mul B) ?_
  filter_upwards [spatial_density hx m,spatial_density D.charge m,charge_flat D,hu]
    with k hx' hq h₁ hk
  rw [hx',hq,h₁,mul_one,mul_comm B]
  exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)

end Kpz.Fluctuation
