module

public import Squeezing.WeakAxisAngularOrder
public import Squeezing.WeakAxisAngularXXZ
public import Squeezing.GraphEnergyTorusCost

@[expose] public section

/-!
# A polarized quench on periodic arrays with summable power laws
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}


namespace Periodic
open _root_.Filter
open scoped Topology
open GraphEnergy.Torus (Point profile profile_hollow profile_rows side_two)
open Angular (lengthScale ratio prefactor pathConstant weak)
open CubicTime (scale size_pos)
variable {n L : ℕ → ℕ} [∀ i, NeZero (L i)] {b : ℕ → ℝ} {D : ℕ} {α : ℝ}


/-- The in-plane matrix has unit row sum. The relative axial exchange
is 1 − b. No spatially uniform term is added to this Hamiltonian. -/
def powerHamiltonian {D L : ℕ} [NeZero L] (e : Fin N ≃ Point D L) (α b : ℝ) :=
  Radius.H (profile e α) (1-b)

def error (D : ℕ) (α : ℝ) (n : ℕ) (g : ℝ) :=
  prefactor (pathConstant D α + 1) * ratio n g

theorem protocol (hn : Tendsto n atTop atTop) (e : ∀ i, Fin (n i+2) ≃ Point D (L i))
    (hd : 0 < D) (ha : (D:ℝ) < α) (hb : weak n b) :
    Minimum.Protocol n (fun i => powerHamiltonian (e i) α (b i)) b
      (fun i => error D α (n i) (b i)) := by
  refine ⟨hn,?_,hb.1,Eventually.of_forall (fun _ => Radius.H_symm _ _),
    Eventually.of_forall (fun _ => Radius.H_charge _ _),
    Eventually.of_forall (fun _ => Radius.H_reflection _ _),?_⟩
  · simpa only [error,mul_zero] using hb.2.const_mul (prefactor (pathConstant D α+1))
  filter_upwards [Angular.scale_conditions hn hb (pathConstant D α+1)] with i hi
  intro t ht T hT
  have hL := side_two (e i)
  have G := Angular.torus_graph (e i) hd hL ha
  exact Angular.normalized_action (profile_hollow (e i) α)
    (profile_rows (e i) hd hL ((Nat.cast_nonneg _).trans ha.le)) G (hi G.constant)
    (Angular.pathConstant_large hd ha) ht hT

theorem power_protocol
    (hn : Tendsto n atTop atTop) (e : ∀ i, Fin (n i+2) ≃ Point D (L i))
    (hd : 0 < D) (ha : (D:ℝ) < α) (hg : 23/12 < a) :
    Minimum.Protocol n (fun i => powerHamiltonian (e i) α (particles (n i)^(-a)))
      (fun i => particles (n i)^(-a))
      (fun i => error D α (n i) (particles (n i)^(-a))) :=
  protocol hn e hd ha (Angular.power_weak hn hg)

/-- L = i+2, with the first two spins separated in the size parameter
to match the definition of the Wineland cost. -/
def square (i : ℕ) := i^2+4*i+2

theorem square_count (i : ℕ) : square i+2 = (i+2)^2 := by
  unfold square
  ring

theorem square_top : Tendsto square atTop atTop :=
  tendsto_atTop_mono (fun i => by unfold square; omega : ∀ i, i ≤ square i) tendsto_id

def sites (i : ℕ) : Fin (square i+2) ≃ Point 2 (i+2) :=
  (finCongr (square_count i)).trans finFunctionFinEquiv.symm

def dipole (i : ℕ) (g : ℝ) := powerHamiltonian (sites i) 3 g

theorem dipole_protocol (hb : weak square b) :
    Minimum.Protocol square (fun i => dipole i (b i)) b
      (fun i => error 2 3 (square i) (b i)) :=
  protocol (L:=fun i => i+2) (α:=3) square_top sites (by decide) (by norm_num) hb

theorem dipole_power (ha : 23/12 < a) :
    Minimum.Protocol square (fun i => dipole i (particles (square i)^(-a)))
      (fun i => particles (square i)^(-a))
      (fun i => error 2 3 (square i) (particles (square i)^(-a))) :=
  dipole_protocol (Angular.power_weak square_top ha)

end Periodic
end Squeezing.WeakAxis
