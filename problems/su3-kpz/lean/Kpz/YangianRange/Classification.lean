import Kpz.YangianRange.Combinations
import Kpz.YangianRange.DensityTop

/-!
# The invariant finite-range commutant of a rational Hamiltonian

On every site with a rational tensor square, the conserved invariant
interactions are exactly the finite real combinations of the local
hierarchy. The coefficients are unique, and no charge of width
greater than the original interaction is required. Every such
interaction passes the ordered-pair criterion in all spin directions.
For an interaction with split row variations the conservation
hypothesis follows from differentiating the row.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}

namespace Density

variable (Q : RationalSquare V)

theorem commutes_of_expansion {c : Flows}
    (he : Ends (fun L => F L - combination (Density Q) L c)) :
    InteriorCommutes F (interval (toCfg Q.h8)) := by
  have ha := (he.interval_commutes (toCfg Q.h8)).add
    (combination_commutes (interior_commutes Q) c)
  simpa only [sub_add_cancel] using ha

theorem commutant (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hh : Aᴴ = A) (ht : ntr A = 0) :
    InteriorCommutes F (interval (toCfg Q.h8)) ↔
    ∃! c : Flows, width c ≤ m+1 ∧
      Ends (fun L => F L - combination (Density Q) L c) := by
  refine ⟨(family Q hv).classify (spin_cfg.mpr Q.invariant) (rigid_rational Q hv) ha hh ht,?_⟩
  rintro ⟨_,⟨_,he⟩,_⟩
  exact commutes_of_expansion Q he

theorem test_of_commutant (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hh : Aᴴ = A) (ht : ntr A = 0) (hc : InteriorCommutes F (interval (toCfg Q.h8)))
    (w : Fin N → ℝ) : PairTest V F w := by
  obtain ⟨_,⟨_,he⟩,_⟩ := (commutant Q hv ha hh ht).mp hc
  exact he.combination_test ha.invariant w

theorem of_variation (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hh : Aᴴ = A) (ht : ntr A = 0) (hs : Row.EndVariation Q F) :
    (∃! c : Flows, width c ≤ m+1 ∧
      Ends (fun L => F L - combination (Density Q) L c)) ∧
    (∀ w, PairTest V F w ∧ Ends (fun L => adM (F L) (ordered V (V.act w) L))) := by
  have hc := Row.interior_hamiltonian Q ha.ends hs
  refine ⟨(commutant Q hv ha hh ht).mp hc,fun w => ?_⟩
  have hw := test_of_commutant Q hv ha hh ht hc w
  exact ⟨hw,(ha.test_ends w).mp hw⟩

theorem finite_commutant (hv : V.act v ≠ 0) {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (Y : ∀ i, Obs d (k i+1)) (hi : ∀ i ∈ s, SpinInvariant V (Y i))
    (hh : ∀ i ∈ s, (Y i)ᴴ = Y i) (ht : ∀ i ∈ s, ntr (Y i) = 0)
    (hw : ∀ i ∈ s, k i ≤ m) :
    InteriorCommutes (fun L => ∑ i ∈ s, interval (Y i) L) (interval (toCfg Q.h8)) ↔
    ∃! c : Flows, width c ≤ m+1 ∧
      Ends (fun L => (∑ i ∈ s, interval (Y i) L) - combination (Density Q) L c) := by
  apply commutant Q hv (Represents.finite_interaction s k Y hi hw)
  · rw [conjTranspose_sum]
    exact sum_congr rfl fun i h => by rw [← Kpz.Experiment.pad_adjoint,hh i h]
  rw [ntr_sum]
  exact sum_eq_zero fun i h => by
    have := hw i h
    rw [ntr_pad (by omega),ht i h]

end Density
end Kpz.Yangian.Range
