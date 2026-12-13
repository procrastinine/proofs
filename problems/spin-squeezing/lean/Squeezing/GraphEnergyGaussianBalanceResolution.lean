module

public import Squeezing.GraphEnergyGaussianBalanceSlice

@[expose] public section

/-!
# A second measurement preserving the charge and the raising operator

The measurement effects are the squares of a complete family of
self-adjoint operators. They may fail to commute with the Hamiltonian.
Resolving a Hilbert–Schmidt operator on the left or right preserves its
squared norm after summing the outcome probabilities.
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


structure Resolution (w : Magnet N) (ι : Type) [Fintype ι] where
  op : ι → Op N
  self : ∀ l, star (op l) = op l
  complete : ∑ l, op l * op l = 1
  charge : ∀ l, Commute w.Q (op l)
  raise : ∀ l, Commute w.A (op l)

theorem slice_total (hf : Lattice f) (T : Op N) :
    ∑ j ∈ range (N+1), hs (T*slice f (site N j))^2 = hs T^2 := by
  simp only [hs_basis f.B,mul_apply_eq_comp,slice_level]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨j,hj,he⟩ := hf i
  rw [sum_eq_single_of_mem j hj,ite_eq_left he]
  intro k _ hk
  rw [ite_eq_right (fun h => hk (site_injective N (h.symm.trans he)))]
  simp

namespace Resolution

variable (s : Resolution w ι)

theorem left (T : Op N) : ∑ l, hs (s.op l*T)^2 = hs T^2 := by
  simp only [hs_sq,star_mul,s.self,←Complex.re_sum,←Velocity.Pointer.trace_sum]
  have he : ∑ l, star T * s.op l * (s.op l * T) = star T * T := by
    simp only [mul_assoc,←mul_sum]
    simp only [←mul_assoc (s.op _) (s.op _),←sum_mul,s.complete,one_mul]
  rw [he]

theorem right (T : Op N) : ∑ l, hs (T*s.op l)^2 = hs T^2 := by
  have h := s.left (star T)
  simp_rw [hs_star] at h
  refine (sum_congr rfl fun l _ => ?_).trans h
  rw [←hs_star (A:=T*s.op l),star_mul,s.self]

theorem total_left (hf : Lattice f) (T : Op N) :
    ∑ l, ∑ i ∈ range (N+1), hs (s.op l*T*slice f (site N i))^2 = hs T^2 := by
  simp only [slice_total hf,s.left]

theorem total_right (hf : Lattice f) (T : Op N) :
    ∑ l, ∑ i ∈ range (N+1), hs (T*s.op l*slice f (site N i))^2 = hs T^2 := by
  simp only [slice_total hf,s.right]

def block (f : w.Frame) (β : ℝ) (l : ι) (q : ℝ) :=
  s.op l * gibbsRoot w.H β * slice f q

theorem block_star (f : w.Frame) (β : ℝ) (l : ι) (q : ℝ) :
    star (s.block f β l q) = gibbsRoot w.H β * s.op l * slice f q := by
  have hc := root_commutes w.conserved β
  rw [block,star_mul,star_mul,s.self,root_star w.hH,slice_star,
    (slice_commute f q (hc.symm.mul_right (s.charge l))).eq]

theorem measured (f : w.Frame) (β : ℝ) (l : ι) (q : ℝ) :
    hs (s.block f β l q)^2 = gibbs w.H (s.op l*s.op l*slice f q) β := by
  have hc := slice_commute f q (s.charge l)
  have hr := slice_commute f q (root_commutes w.conserved β).symm
  rw [hs_sq,s.block_star,block,←base_mean w.hH,base,mean]
  have he : gibbsRoot w.H β * s.op l * slice f q *
      (s.op l * gibbsRoot w.H β * slice f q) =
      gibbsRoot w.H β * (s.op l * s.op l * slice f q) * gibbsRoot w.H β := by
    simp only [mul_assoc]
    rw [←hr.eq,←mul_assoc (slice f q) (s.op l),hc.eq,mul_assoc (s.op l) (slice f q),
      ←mul_assoc (slice f q) (slice f q),slice_sq]
  rw [he,cyclic (gibbsRoot w.H β * _),←mul_assoc]

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
