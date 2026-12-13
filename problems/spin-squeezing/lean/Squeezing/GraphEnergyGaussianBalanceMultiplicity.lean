module

public import Squeezing.GraphEnergyGaussianBalanceCommutant
public import Squeezing.GraphEnergyGaussianBalanceReadout

@[expose] public section

/-!
# Decoupling from the exact marginal

Replacing the Gaussian reference by the observed charge distribution
costs at most a factor two in trace norm. This form of the result tests
independence without specifying either marginal.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}

variable {P : Mat N} {J Jz c : ℝ}


def multiplicityDistance (f : w.Frame) (β : ℝ) (i : ℕ) :=
  sSup (Set.range (restricted f β i (mass f β (site N i))))

theorem multiplicity_nonneg (f : w.Frame) (β : ℝ) (i : ℕ) :
    0 ≤ multiplicityDistance f β i :=
  Real.sSup_nonneg (by rintro _ ⟨p,rfl⟩; exact abs_nonneg _)

theorem probe_bound (hf : Lattice f) (β : ℝ) (p : Probe w) :
    |gibbs w.H p.op β| ≤ 1 := by
  obtain ⟨s,hs⟩ := binary_resolution p.symm p.bound p.charge p.raise
  rw [←hs,gibbs_sub]
  have ht := s.sum_weight hf β
  rw [Fintype.sum_bool] at ht
  have hp (l) : 0 ≤ s.weight β l := by rw [s.weight_eq hf]; exact sq_nonneg _
  change |s.weight β true - s.weight β false| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (hp true),abs_of_nonneg (hp false),ht]

theorem marginal_error (hf : Lattice f) (β a : ℝ) (i : ℕ) :
    |mass f β (site N i)-probability N (β*a) i| ≤ commutantDistance f β a i := by
  let p : Probe w := ⟨1,by simp,by simp,Commute.one_right _,Commute.one_right _⟩
  have h₁ : gibbs w.H (slice f (site N i)) β = mass f β (site N i) := by
    simpa [trivial,Resolution.law] using (trivial w).sum_charge f β i
  have h₂ : gibbs w.H 1 β = 1 := by
    simpa [trivial,Resolution.weight] using trivial_weight hf β
  simpa only [discrepancy,restricted,p,one_mul,h₁,h₂] using test_le hf β a i p

theorem multiplicity_le (hf : Lattice f) (β a : ℝ) (i : ℕ) :
    multiplicityDistance f β i ≤ 2*commutantDistance f β a i := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  unfold restricted
  apply le_trans (abs_sub_le _ (gibbs w.H p.op β * probability N (β*a) i) _)
  rw [←mul_sub,abs_mul,abs_sub_comm (probability _ _ _),two_mul]
  exact add_le_add (test_le hf β a i p) ((mul_le_of_le_one_left (abs_nonneg _)
    (probe_bound hf β p)).trans (marginal_error hf β a i))

theorem commutant_graph
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    ∑ i ∈ range (N+1), (1+coordinate N i^2)*commutantDistance f β (J-Jz) i ≤
      variationCost (adaptiveConstant J Jz β c m * (rate P ^ 2 / N))
        (1+momentBound (β*(J-Jz)) 1) :=
  commutant_bound (spin_lattice f rfl) hn (mul_pos hβ (sub_pos.mpr hj))
    fun s => adaptive_graph_distance s f h hg hn hc hβ hz hj hm h₀

theorem multiplicity_graph
    (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    ∑ i ∈ range (N+1), (1+coordinate N i^2)*multiplicityDistance f β i ≤
      2*variationCost (adaptiveConstant J Jz β c m * (rate P ^ 2 / N))
        (1+momentBound (β*(J-Jz)) 1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (commutant_graph f h hg hn hc hβ hz hj hm h₀) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (multiplicity_le (spin_lattice f rfl) β (J-Jz) i) (by positivity)


end Squeezing.GraphEnergy.Gaussian.Balance
