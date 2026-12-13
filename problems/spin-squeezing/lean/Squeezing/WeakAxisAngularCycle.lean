module

public import Squeezing.WeakAxisAngularProtocol
public import Squeezing.WeakAxisAlgebra

@[expose] public section

/-!
# The nearest-neighbor ring satisfies the graph hypotheses
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


open Radius (separation separation_symm)
variable [NeZero N]

def ringWeights (N : ℕ) [NeZero N] : Mat N :=
  fun i j => (if j=i+1 then 1/2 else 0) + (if j=i-1 then 1/2 else 0)

theorem ring_nonneg (i j : Fin N) : 0 ≤ ringWeights N i j := by
  unfold ringWeights
  split_ifs <;> norm_num

theorem ring_symmetric (N : ℕ) [NeZero N] : (ringWeights N).IsSymm := by
  ext i j
  change ((if i=j+1 then (1:ℝ)/2 else 0) + (if i=j-1 then 1/2 else 0)) =
    (if j=i+1 then 1/2 else 0) + (if j=i-1 then 1/2 else 0)
  rw [add_comm]
  simp only [eq_sub_iff_add_eq,eq_comm (a:=i) (b:=j+1),
    eq_comm (a:=j) (b:=i+1)]

theorem ring_row (i : Fin N) : ∑ j, ringWeights N i j = 1 := by
  simp [ringWeights,sum_add_distrib]
  norm_num

theorem ring_regular (hn : 2 ≤ N) : Regular (ringWeights N) := by
  have hh (i : Fin N) : ∑ j, |ringWeights N i j| = 1 := by
    simp only [abs_of_nonneg (ring_nonneg i _),ring_row]
  refine ⟨fun i => ?_,fun i => (hh i).le,fun j => ?_⟩
  · have ho : (1:Fin N) ≠ 0 := by
      intro hx
      have hi := congrArg Fin.val hx
      rw [show (1:Fin N).val = 1 from Nat.mod_eq_of_lt hn,Fin.val_zero] at hi
      omega
    have h₁ : i ≠ i+1 := fun he => ho (add_left_cancel (he.symm.trans (add_zero i).symm))
    have h₂ : i ≠ i-1 := fun he => h₁ (eq_sub_iff_add_eq.mp he).symm
    simp [ringWeights,h₁,h₂]
  have hx (i : Fin N) : ringWeights N i j = ringWeights N j i := (ring_symmetric N).apply j i
  simpa only [hx] using (show ∑ i, |ringWeights N j i| ≤ 1 from (hh j).le)

theorem ring_defect (N : ℕ) [NeZero N] : rowDefect (ringWeights N) 1 = 0 := by
  simp [rowDefect,imbalance,ring_row]

theorem backward {M : Type*} [AddCommMonoid M] (f : Fin N → Fin N → M)
    (hf : ∀ i j, f i j = f j i) : ∑ i, f i (i-1) = ∑ i, f i (i+1) := by
  rw [←Equiv.sum_comp (Equiv.addRight (1:Fin N)) (fun i => f i (i-1))]
  refine sum_congr rfl fun i _ => ?_
  change f (i+1) (i+1-1) = _
  rw [add_sub_cancel_right,hf]

theorem ring_component (N : ℕ) [NeZero N] :
    component Z (ringWeights N) = axial N := by
  have he (i : Fin N) : ∑ j, (ringWeights N i j:ℂ) • (site Z i * site Z j) =
      (1/2:ℂ) • (site Z i * site Z (i+1)) + (1/2:ℂ) • (site Z i * site Z (i-1)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply,add_apply,smul_apply,ringWeights,Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_zero,add_smul,ite_smul,
      zero_smul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [component,axial]
  simp only [he,sum_add_distrib,←Finset.smul_sum]
  rw [backward (fun i j => site Z i * site Z j) (fun i j => (parallel Z i j).eq)]
  module

theorem ring_energy (v : Space N) :
    absoluteEnergy (ringWeights N) v = expval (kinetic N) v := by
  have he (i : Fin N) : exchangeRow (ringWeights N) v i =
      1/2*separation v i (i+1)^2 + 1/2*separation v i (i-1)^2 := by
    simp only [exchangeRow,abs_of_nonneg (ring_nonneg _ _)]
    simp [ringWeights,add_mul,ite_mul,sum_add_distrib]
  simp only [absoluteEnergy,he,sum_add_distrib,←mul_sum]
  rw [backward (fun i j => separation v i j^2)
    (fun i j => by rw [separation_symm]),kinetic_eval,Clipped.Path.cycleEnergy]
  ring

omit [NeZero N] in
theorem ring_path (v : Space (r+1)) :
    expval (links (Equiv.refl (Fin (r+1)))) v ≤ expval (kinetic (r+1)) v := by
  have hh (e : Fin r) : e.succ = e.castSucc + 1 := by
    apply Fin.ext
    have hr := e.isLt
    have hn : 1 < r+1 := by omega
    have h₁ : (1 : Fin (r+1)).val = 1 := Nat.mod_eq_of_lt hn
    rw [Fin.val_add,Fin.val_succ,Fin.val_castSucc,h₁,Nat.mod_eq_of_lt (by omega)]
  rw [kinetic_eval,Clipped.Path.cycleEnergy,Fin.sum_univ_castSucc,links_eval]
  simp only [Equiv.refl_apply,hh,separation]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [NeZero N] in
theorem ring_graph (n : ℕ) :
    Graph (kinetic (n+2)) (ringWeights (n+2)) 1 2 := by
  refine ⟨kinetic_star _,invariant _,kinetic_plus _,ring_regular (by omega),
    ring_symmetric _,zero_lt_one,le_rfl,by rw [ring_defect]; norm_num,
    n+1,Equiv.refl _,fun v => ?_⟩
  rw [ring_energy,two_mul]
  exact add_le_add (ring_path v) le_rfl


open _root_.Filter
open scoped Topology
variable {n : ℕ → ℕ} {b : ℕ → ℝ}

omit [NeZero N] in
theorem ring_protocol (hn : Tendsto n _root_.Filter.atTop _root_.Filter.atTop)
    (hb : weak n b) :
    Minimum.Protocol n (fun i => WeakAxis.generator (n i+2) (b i)) (fun i => 2*b i)
      (fun i => prefactor 2*ratio (n i) (b i)) := by
  have hh := graph_protocol (d:=2) (γ:=fun _ => 1)
    (A:=fun i => WeakAxis.generator (n i+2) (b i)) hn hb
    (Eventually.of_forall fun i => ⟨_,_,ring_graph (n i),by norm_num,
      by rw [WeakAxis.generator,ring_component]⟩)
  simpa only [mul_one] using hh

omit [NeZero N] in
theorem ring_power (hn : Tendsto n _root_.Filter.atTop _root_.Filter.atTop) (ha : 23/12 < a) :
    Minimum.Protocol n (fun i => WeakAxis.generator (n i+2) (particles (n i)^(-a)))
      (fun i => 2*particles (n i)^(-a))
      (fun i => prefactor 2*ratio (n i) (particles (n i)^(-a))) :=
  ring_protocol hn (power_weak hn ha)

end Angular
end Squeezing.WeakAxis
