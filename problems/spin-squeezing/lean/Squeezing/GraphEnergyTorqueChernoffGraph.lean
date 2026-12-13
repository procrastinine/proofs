module

public import Squeezing.GraphEnergyTorqueChernoffBonds
public import Squeezing.GraphEnergyConstrainedGraph
public import Squeezing.DiffuseXXZ
public import Squeezing.SpectrumLocalSpin

@[expose] public section

/-!
# Signed spin interactions and removal of the collective axial energy

Although the added charge square connects all sites, its incident
strength is at most one quarter of the absolute axial coefficient.
No restriction on the sign of that coefficient is needed.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G D : Op N} {β x R K L J B M c q : ℝ}
open HybridCasimir SpinTraces OAT RotationSpectrum GraphDynamics
open GraphSpin.Sparse (Kernels centered)
open Constrained (graph)
variable {T U P : Mat N} {A : Single} {Jz C δ η θ : ℝ}


theorem signed_expansion (ht : DiffuseSpin.Bonds T K) (hu : DiffuseSpin.Bonds U L) :
    Expansion (graph T U).H 2 (K+L/2) ((K+L/2)*N) := by
  have hh := (((DiffuseSpin.component_expansion ht x_axis).add
    (DiffuseSpin.component_expansion ht y_axis)).add
      (DiffuseSpin.component_expansion hu z_axis)).smul (-((1/2:ℝ):ℂ))
  change Expansion (0 - ((1/2:ℝ):ℂ) • GraphEnergy.V T T U) _ _ _
  rw [zero_sub,←neg_smul (((1/2:ℝ):ℂ)) (GraphEnergy.V T T U)]
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hh
  exact hh.grow le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

theorem charge_expansion (hn : 0 < N) (θ : ℝ) :
    Expansion (((θ/(2*N):ℝ):ℂ) • (jz N)^2) 2 (|θ|/4) (|θ|/4*N) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h := Spin.pauli z_axis.pauli N
  rw [z_halfSpin,sq]
  have ha := (h.mul h).smul ((θ/(2*N):ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*N)] at ha
  refine ha.grow le_rfl (le_of_eq ?_) ?_
  · field_simp
    ring
  field_simp
  linarith only [mul_nonneg (abs_nonneg θ) hn'.le,sq_nonneg (N:ℝ),
    mul_nonneg (abs_nonneg θ) (sq_nonneg (N:ℝ)),abs_nonneg θ]

theorem shifted_expansion (ht : DiffuseSpin.Bonds T K) (hu : DiffuseSpin.Bonds U L)
    (hn : 0 < N) (θ : ℝ) :
    Expansion (graph T (centered U θ)).H 2 (K+L/2+|θ|/4) ((K+L/2+|θ|/4)*N) := by
  rw [←Constrained.axial_shift,add_mul]
  exact (signed_expansion ht hu).add (charge_expansion hn θ)

theorem signed_bonds (a : Kernels T U J Jz δ C η) (hn : 0 < N) (hc : 0 ≤ C) :
    DiffuseSpin.Bonds T C ∧ DiffuseSpin.Bonds U C := by
  have hm (i : Fin N) : (∑ j, |T i j|)+(∑ j, |U i j|) ≤ C := by
    have hh := a.rows i univ
    have hn' : (N:ℝ) ≠ 0 := by positivity
    rw [←sum_add_distrib]
    apply (sum_le_sum (s:=univ) fun j _ => le_abs_self (|T i j|+|U i j|)).trans
    simpa [GraphSpin.Sparse.total,div_self hn'] using hh
  exact ⟨⟨(GraphSpin.Sparse.restore_rows hn a.planar).1,a.hollowX,hc,
    fun i => (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans (hm i)⟩,
    ⟨(GraphSpin.Sparse.restore_rows hn a.axial).1,a.hollowZ,hc,
      fun i => (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)).trans (hm i)⟩⟩


end Squeezing.GraphEnergy.TorqueChernoff
