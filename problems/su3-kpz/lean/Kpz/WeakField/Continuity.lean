import Kpz.WeakField.JointLower

/-!
# Continuity of the finite-volume slope

There is no differentiation under a thermodynamic limit here.
The derivative of a covariance on a finite ring is an explicit
third centered moment. Its denominator is a positive partition
function.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {ι : Type*} [TopologicalSpace ι] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T X Y Z : ι → Matrix α α ℂ}

lemma mean_continuous (ht : Continuous T) (hh : ∀ i, (T i)ᴴ = T i) (hx : Continuous X) :
    Continuous (fun i => gibbs (T i) 1 (X i)) := by
  have h_exp : Continuous (NormedSpace.exp : Matrix α α ℂ → Matrix α α ℂ) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous
  have hw : Continuous (fun i => weight (T i) 1) :=
    h_exp.comp (ht.neg.const_smul (1:ℝ))
  exact ((hw.mul hx).matrix_trace).div hw.matrix_trace (fun i => partition_ne_zero _ _ (hh i))

lemma center_continuous (ht : Continuous T) (hh : ∀ i, (T i)ᴴ = T i) (hx : Continuous X) :
    Continuous (fun i => centered (T i) 1 (X i)) :=
  hx.sub ((mean_continuous ht hh hx).smul continuous_const)

lemma third_continuous (ht : Continuous T) (hh : ∀ i, (T i)ᴴ = T i) (hx : Continuous X)
    (hy : Continuous Y) (hz : Continuous Z) :
    Continuous (fun i => third (T i) 1 (X i) (Y i) (Z i)) :=
  mean_continuous ht hh (((center_continuous ht hh hx).mul
    (center_continuous ht hh hy)).mul (center_continuous ht hh hz))

variable {d n : ℕ} [NeZero d] [NeZero n] {R : ι → Experiment d}

omit [NeZero d] in
lemma ring_continuous (hn : 4 ≤ n) {W : ι → Two d} (hw : Continuous W) :
    Continuous (fun i => hamiltonian hn (W i)) := by
  unfold hamiltonian
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((Periodic.pair (next_ne hn j).symm).toLinearMap.continuous_of_finiteDimensional).comp hw

structure Family (R : ι → Experiment d) : Prop where
  temp : Continuous (fun i => (R i).β)
  energy : Continuous (fun i => (R i).h)
  spin : Continuous (fun i => (R i).q)
  test : Continuous (fun i => (R i).x)
  flux : Continuous (fun i => (R i).j)

theorem Family.continuous (h : Family R) (hn : 4 ≤ n) (m : ℕ) :
    Continuous (fun i => -deriv ((R i).overlap m n) 0) := by
  simp only [fun i => ((R i).slope hn m 0).deriv,neg_div,neg_neg]
  have ht : Continuous (fun i => tilt (hamiltonian hn (R i).h) (R i).β
      (hamiltonian hn (R i).q) 0) :=
    (h.temp.smul (ring_continuous hn h.energy)).add
      ((ring_continuous hn h.spin).const_smul (0:ℝ))
  have hh := third_continuous ht (fun i => tilt_herm (hamiltonian_star hn (R i).energy)
    (hamiltonian_star hn (R i).spin) _ _) (ring_continuous hn h.spin)
    (ring_continuous hn h.test) (ring_continuous hn h.flux)
  exact (Complex.continuous_re.comp hh).div_const _

theorem Family.bounds [CompactSpace ι] (h : Family R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i, (R i).Bounded K := by
  let f (i : ι) := max |(R i).β| (max ‖(R i).h‖ (max ‖(R i).q‖ (max ‖(R i).x‖ ‖(R i).j‖)))
  have hf : Continuous f := h.temp.abs.max
    (h.energy.norm.max (h.spin.norm.max (h.test.norm.max h.flux.norm)))
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  refine ⟨max 1 K,le_max_left ..,fun i => ?_⟩
  have h₀ : f i ≤ max 1 K := (hK ⟨i,Set.mem_univ _,rfl⟩).trans (le_max_right ..)
  simp only [f,max_le_iff] at h₀
  exact ⟨h₀.1,h₀.2.1,h₀.2.2.1,h₀.2.2.2.1,h₀.2.2.2.2⟩


end Kpz.WeakField
