module

public import Squeezing.GraphEnergyConstrainedVariational
public import Squeezing.GraphSpinAngleRowsModel

@[expose] public section

/-!
# Fixed-charge pressure on a signed interaction graph
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}


open GraphSpin.Angle.Signed (interaction)
open GraphSpin.Sparse (centered Kernels)
open GibbsSymmetry
variable {T U : Mat N} {J Jz δ C η m : ℝ}

def graph (T U : Mat N) : Magnet N :=
  magnet (interaction 0 T U)
    ((zero_symm N).sub (scalar_symmetric (V_symmetric T T U) (1/2)))
    ((Commute.zero_left _).sub_left (commute_scale (V_charge T U).symm _).symm)

theorem axial_shift (T U : Mat N) (Jz : ℝ) :
    (graph T U).H + ((Jz/(2*N):ℝ):ℂ) • (jz N)^2 =
      (graph T (centered U Jz)).H := by
  change interaction 0 T U + _ = interaction 0 T (centered U Jz)
  rw [interaction,interaction,V,V,GraphSpin.Sparse.centered,sub_eq_add_neg U,
    component_add,component_neg,component_scale,component_uniform,←z_halfSpin,
    show Jz/(2*N) = 1/2*Jz*(N:ℝ)⁻¹ by ring]
  push_cast
  module

/-- No stochasticity or positivity of the bonds is required. -/
theorem product_component (ht : ∀ i, T i i = 0) (p r : ℝ) (A : Single)
    (ha : ∀ i j : Fin N, i ≠ j →
      mean (Mixed.state N p 0) (localOp A i * localOp A j) = r) :
    mean (Mixed.state N p 0) (component A T) = (∑ i, ∑ j, T i j)*(r/4) := by
  have hh (i j) : mean (Mixed.state N p 0) ((T i j:ℂ) • (site A i * site A j)) =
      T i j * (r/4) := by
    rw [mean_scale,site,site,scalar_mul,mul_scalar,show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast; rfl,
      mean_scale,mean_scale]
    by_cases he : i=j
    · subst j
      rw [ht,zero_mul,zero_mul]
    rw [ha i j he]
    ring
  simp only [component,mean_sum,hh,←sum_mul]

theorem product_energy (ht : ∀ i, T i i = 0) (hu : ∀ i, U i i = 0)
    (hr : ∀ i, ∑ j, T i j = J) (p : ℝ) :
    mean (Mixed.state N p 0) (graph T U).H = -(N:ℝ)*J*p^2/8 := by
  change mean (Mixed.state N p 0) (interaction 0 T U) = _
  rw [interaction,mean_sub,mean_zero,mean_scale,V,mean_add,mean_add,
    product_component ht p (p^2) X (fun _ _ => product_xx p),
    product_component ht p 0 Y (fun _ _ hij => product_perp p hij (Or.inl rfl)),
    product_component hu p 0 Z (fun _ _ hij => product_perp p hij (Or.inr rfl))]
  simp only [hr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem graph_lower (f : (graph T U).Frame) (ht : ∀ i, T i i = 0) (hu : ∀ i, U i i = 0)
    (hr : ∀ i, ∑ j, T i j = J) (hp : Phase (β*J/2) m) :
    N*Layer.Thermal.pressure (β*J/2) m ≤ pressure f β := by
  have hi : |2*m| < 1 := by
    rw [←hp.fixed]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  have hh := product_lower f rfl β hi
  rw [product_energy ht hu hr,spinEntropy_abs hi] at hh
  rw [←hp.entropy_eq]
  exact le_trans (le_of_eq (by ring)) hh

theorem graph_upper (f : (graph T U).Frame) (β Jz : ℝ) (hn : 0 < N) :
    pressure f β ≤ ProductEnergy.logZ (graph T (centered U Jz)).H β + β*Jz/8 := by
  simpa only [axial_shift] using upper_axial f rfl β Jz hn

theorem graph_bounds (f : (graph T U).Frame) (h : Kernels T U J Jz δ C η)
    (hn : 0 < N) (hp : Phase (β*J/2) m) :
    N*Layer.Thermal.pressure (β*J/2) m ≤ pressure f β ∧
    pressure f β ≤ ProductEnergy.logZ (graph T (centered U Jz)).H β + β*Jz/8 :=
  ⟨graph_lower f h.hollowX h.hollowZ (GraphSpin.Sparse.restore_rows hn h.planar).2 hp,
    graph_upper f β Jz hn⟩

end Squeezing.GraphEnergy.Constrained
