module

public import Squeezing.GraphEnergyGaussianBalanceGradient

@[expose] public section

/-!
# The actual spin-charge lattice

The joint energy basis can be arbitrarily degenerate. Every nonzero
coordinate in the computational basis of a charge eigenvector exhibits
its eigenvalue as the number of up spins minus half the volume. This
identifies the sector sums with the physical Gibbs law.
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


def Lattice (f : w.Frame) : Prop :=
  ∀ i, ∃ j ∈ range (N+1), f.charge i = site N j

theorem spin_site (x : Exchange.Config N) :
    ∃ j ∈ range (N+1), ∑ i, Exchange.z x i = (site N j:ℂ) := by
  let s := univ.filter fun i => x i = true
  have hs : s.card ≤ N := by simpa using card_le_univ s
  refine ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le hs),?_⟩
  have he (i : Fin N) :
      Exchange.z x i = (if x i = true then (1:ℂ) else 0)-1/2 := by
    unfold Exchange.z
    split <;> norm_num
  simp only [he,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_one,site,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast]
  unfold s
  push_cast
  ring

theorem spin_lattice (f : w.Frame) (h : w.Q = jz N) : Lattice f := by
  intro i
  have hx : ∃ x, f.B i x ≠ 0 := by
    by_contra! hh
    have hz : f.B i = 0 := PiLp.ext (fun x => hh x)
    have hn := f.B.norm_eq_one i
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨x,hx⟩ := hx
  obtain ⟨j,hj,he⟩ := spin_site x
  have ht := f.hq i
  rw [h] at ht
  have hv := congrArg (fun v : Space N => v x) ht
  change (∑ k, Exchange.z x k)*f.B i x = (f.charge i:ℂ)*f.B i x at hv
  exact ⟨j,hj,Complex.ofReal_injective ((mul_right_cancel₀ hx hv).symm.trans he)⟩

theorem sector_sum {f : w.Frame} (hf : Lattice f) (β : ℝ) (g : ℝ → ℝ) :
    (∑ j ∈ range (N+1), mass f β (site N j)*g (site N j)) =
      ∑ i, f.prob β i * g (f.charge i) := by
  simp only [mass,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨j,hj,he⟩ := hf i
  rw [sum_eq_single_of_mem j hj,ite_eq_left he,←he]
  intro k _ hk
  have hh : f.charge i ≠ site N k := fun h => hk (site_injective N (h.symm.trans he))
  rw [ite_eq_right hh,zero_mul]

theorem total_mass {f : w.Frame} (hf : Lattice f) (β : ℝ) :
    ∑ j ∈ range (N+1), mass f β (site N j) = 1 := by
  simpa only [mul_one,f.prob_sum] using sector_sum hf β (fun _ => 1)

def rootMass (f : w.Frame) (β : ℝ) (j : ℕ) := Real.sqrt (mass f β (site N j))

theorem rootMass_length {f : w.Frame} (hf : Lattice f) (β : ℝ) :
    length N (rootMass f β) = 1 := by
  simp only [length,rootMass,Real.sq_sqrt (mass_nonneg _ _ _),total_mass hf,Real.sqrt_one]


end Squeezing.GraphEnergy.Gaussian.Balance
