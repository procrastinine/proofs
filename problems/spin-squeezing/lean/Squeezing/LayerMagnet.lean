module

public import Squeezing.LayerCrossing
public import Squeezing.LayerEnergy
public import Squeezing.PolarizedCasimir

@[expose] public section

/-!
# The physical two-layer magnet

The measured interaction is the ferromagnetic collective Casimir.
Each hidden computational configuration gives an explicit measured
charge potential. The resulting Hamiltonian realizes the preceding
Gibbs probabilities in the full two-layer spin space.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open ChainOperators Exchange HybridCasimir HybridGibbs GuardHilbert Conjecture
open QuarticThermal.Spectator Filter
open scoped InnerProductSpace Topology

variable {n : ℕ} {κ α β J m : ℝ}

def magnet (n : ℕ) (J : ℝ) : Op (2*n) :=
  ((-J/volume n:ℝ):ℂ) • casimir (2*n)

def basis (n : ℕ) := jointBasis (levels n).B (2*n)

theorem magnet_rotational (n : ℕ) (J : ℝ) : Rotational (magnet n J) :=
  (Rotational.total_spin _).scalar _

theorem magnet_eigen (J : ℝ) (i : Index n) :
    magnet n J ((levels n).B i) =
      ((-J*radial i/volume n:ℝ):ℂ) • (levels n).B i := by
  rw [magnet,smul_apply,(levels n).hE,smul_smul,←Complex.ofReal_mul,radial]
  congr 2
  ring

theorem magnet_initial (hn : 0 < n) (J : ℝ) :
    expval (magnet n J) (plusX (2*n)) = -J*(volume n+2)/4 := by
  apply level_expval _ _ _ (plusX_norm _)
  rw [magnet,smul_apply,casimir_plusX,volume_cast,smul_smul,←Complex.ofReal_mul]
  congr 2
  have := volume_pos hn
  field_simp

theorem measured_expval (A : Op (2*n)) (i : Joint n) :
    expval (Layer.measured (2*n) A) (basis n i) = expval A ((levels n).B i.1) := by
  rw [expval,expval,basis,jointBasis_apply,Layer.measured,block_tensor,tensor_inner,
    EuclideanSpace.inner_single_left]
  simp

theorem hidden_initial (hn : 0 < n) (hκ : 0 ≤ κ) :
    Mixed.average (Mixed.law 0) (Dimer.energy (n:=n) κ) = 0 := by
  have ht := Dimer.energy_mean hn hκ 0
  rw [Dimer.mean_eq] at ht
  simp only [zero_mul,zero_div,Real.tanh_zero,mul_zero,Dimer.E,Dimer.fair] at ht
  simpa only [Mixed.average,Mixed.law_fair] using! ht

namespace Form

variable (F : Form)

def H (n : ℕ) (J κ : ℝ) : Op (2*n + 2*n) :=
  block (fun x : Config (2*n) => sector (magnet n J)
    (F.a/(2*volume n)) (F.b*charge x/volume n)
    (F.d/(2*volume n)*charge x^2+Dimer.energy κ x))

theorem symmetric (n : ℕ) (J κ : ℝ) :
    (F.H n J κ).toLinearMap.IsSymmetric :=
  block_symmetric fun _ => sector_symmetric (magnet_rotational _ _).symmetric _ _ _

theorem scaled (n : ℕ) (t l : ℝ) :
    F.value (step n*t) (step n*l) = F.value t l/volume n := by
  rw [show F.value (step n*t) (step n*l) = step n^2*F.value t l by unfold value; ring,
    step_sq,one_div,inv_mul_eq_div]

theorem eigen (n : ℕ) (J κ : ℝ) (i : Joint n) :
    F.H n J κ (basis n i) = (F.level n J κ i:ℂ) • basis n i := by
  rw [H,basis,jointBasis_apply,block_tensor,sector_eigen (magnet_eigen _ _)
    ((levels n).hm _),tensor_smul,level,q,Dimer.ell,scaled,axial,value]
  congr 2
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem physical (J κ α : ℝ) (A : Op (2*n+2*n)) :
    gibbs (F.H n J κ) A α =
      ∑ i, F.probability n J κ α i * expval A (basis n i) := by
  rw [gibbs_diagonal _ _ α (basis n) _ (F.eigen n J κ)]
  simp only [probability,QuarticThermal.Distance.law,QuarticThermal.Distance.partition,
    QuarticThermal.Distance.boltzmann,div_mul_eq_mul_div,←Finset.sum_div]

theorem measured_gibbs (J κ α : ℝ) (A : Op (2*n)) :
    gibbs (F.H n J κ) (Layer.measured (2*n) A) α =
      ∑ i, F.measured n (α*J) κ α i * expval A ((levels n).B i) := by
  rw [physical]
  simp_rw [measured_expval]
  exact F.sum_measured_test _ _ _ (fun i => expval A ((levels n).B i))

theorem energy_gibbs (n : ℕ) (J κ α : ℝ) :
    gibbs (F.H n J κ) (F.H n J κ) α = F.mean n J κ α := by
  rw [physical,mean_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (F.probability _ _ _ _ i * ·)
    (level_expval _ _ _ ((basis n).norm_eq_one i) (F.eigen n J κ i))

def initial (n : ℕ) (J : ℝ) := -J*(volume n+2)/4 + (F.a+F.d)/8

theorem initial_eq (hn : 0 < n) (J : ℝ) (hκ : 0 ≤ κ) :
    expval (F.H n J κ) (plusX (2*n+2*n)) = F.initial n J := by
  have := volume_pos hn
  rw [H,block_energy]
  simp only [sector_energy,magnet_initial hn,volume_cast]
  rw [Mixed.average_add,Mixed.average_add,Mixed.average_add,Mixed.average_scale,Mixed.average_scale,charge_second,
    Mixed.average_const (Mixed.law_total _ _),Mixed.average_const (Mixed.law_total _ _),
    hidden_initial hn hκ,volume_cast,initial]
  field_simp
  ring

theorem initial_limit (J : ℝ) :
    Tendsto (fun n => F.initial n J/volume n) atTop (𝓝 (-J/4)) := by
  have h := (inv_volume.const_mul ((F.a+F.d)/8-J/2)).const_add (-J/4)
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [volume_large] with n hn
  have := volume_pos hn
  rw [initial]
  field_simp
  ring

def matchedTemperature (n : ℕ) (J κ : ℝ) := F.temperature n J κ (F.initial n J)

theorem matchedTemperature_limit (p : Calibration J κ β m) :
    Tendsto (fun n => F.matchedTemperature n J κ) atTop (𝓝 β) :=
  F.temperature_limit p (F.initial_limit J)

theorem unique_physical (p : Calibration J κ β m) :
    ∀ᶠ n in atTop,
      let t := F.matchedTemperature n J κ
      let H := F.H n J κ
      0 < t ∧ gibbs H H t = expval H (plusX (2*n+2*n)) ∧
        ∀ α, gibbs H H α = expval H (plusX (2*n+2*n)) → α = t := by
  filter_upwards [volume_large,F.bracket p (F.initial_limit J) zero_lt_one] with n hn ht
  dsimp only
  simp_rw [energy_gibbs,initial_eq F hn J p.hidden.le]
  exact ⟨ht.1,ht.2.2⟩

end Form
end Squeezing.Layer.Thermal
