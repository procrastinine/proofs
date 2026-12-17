import Kpz.Yangian.Generator

/-!
# The physical gate at zero rapidity

When the two spins are equal, the spin-difference graph has no
diagonal blocks. Normalizing at a symmetric summand makes the gate
at zero the swap. Its derivative is the regular rational bond with
edge constant eight. This recovers the bond on any graph admitting
a consistent phase assignment, including graphs with cycles.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian.TensorSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type*} [Fintype J] (S : TensorSquare V J)

/-- A tensor square is also a pair spectrum. -/
def pair : PairSpectrum V V J where
  P := S.P
  x j := (S.C j - S.shift)/2
  complete := S.complete
  nonzero := S.nonzero
  herm := S.herm
  idem := S.idem
  orth := S.orth
  inv := S.inv
  eig := S.casimir

theorem pair_graph : S.pair.graph = S.graph := by
  ext j k
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.ne,h⟩

lemma pair_gap (j k : J) : S.pair.x j - S.pair.x k = (S.C j - S.C k)/2 := by
  simp only [pair]
  ring

theorem gaps_iff : S.pair.Gaps ↔ ∀ ⦃j k⦄, S.graph.Adj j k → S.C j ≠ S.C k := by
  unfold PairSpectrum.Gaps
  rw [S.pair_graph]
  exact forall_congr' fun j => forall_congr' fun k => forall_congr' fun _ => by
    rw [← sub_ne_zero, S.pair_gap, div_ne_zero_iff]
    simp [sub_eq_zero]

theorem forest_phases [NeZero d] (ha : S.graph.IsAcyclic)
    (hc : ∀ ⦃j k⦄, S.graph.Adj j k → S.C j ≠ S.C k) (root : J) :
    ∃ z : ℝ → J → ℂ, S.pair.Labels root z :=
  S.pair.forest (by rw [S.pair_graph]; exact ha) (S.gaps_iff.mpr hc) root

variable {S} {root : J} {z : ℝ → J → ℂ} (h : S.pair.Labels root z)

include h

theorem signs (hroot : S.ε root = 1) (j : J) : z 0 j = (S.ε j : ℂ) := by
  apply along_graph (p := fun k => z 0 k = (S.ε k : ℂ))
    S.preconnected (root := root) _ _ j
  · rw [h.root_value, hroot, Complex.ofReal_one]
  · intro l k he hk
    rw [h.opposite (by rw [S.pair_graph]; exact he), S.edge_parity he, hk,
      Complex.ofReal_neg]

theorem regular_at_zero (hroot : S.ε root = 1) : S.pair.op (z 0) = swapM := by
  have hh (j : J) : z 0 j • S.P j = swapM * S.P j := by rw [signs h hroot, S.swap]
  change (∑ j, z 0 j • S.P j) = swapM
  simp only [hh, ← Finset.mul_sum, S.complete, mul_one]

variable [NeZero d]

theorem energy_rule : S.Rule (fun j => (PairSpectrum.energy z j).re) 8 := by
  intro j k he
  refine ⟨(S.gaps_iff.mp h.gaps) he, ?_⟩
  rw [h.energy_diff (by rw [S.pair_graph]; exact he), S.pair_gap, div_div_eq_mul_div]
  ring

theorem physical_generator (hroot : S.ε root = 1) :
    Complex.I • ((swapM : Two d) * deriv (fun u => S.pair.op (z u)) 0) =
      S.bond (fun j => (PairSpectrum.energy z j).re) := by
  have hg := h.generator
  rw [regular_at_zero h hroot, swapM_herm] at hg
  exact hg

theorem physical_deriv (hroot : S.ε root = 1) :
    HasDerivAt (fun u => S.pair.op (z u))
      (-Complex.I • (swapM * S.bond (fun j => (PairSpectrum.energy z j).re))) (0 : ℝ) := by
  have he : HasDerivAt (fun u => S.pair.op (z u))
      (deriv (fun u => S.pair.op (z u)) 0) (0 : ℝ) :=
    (h.op_differentiable 0).hasDerivAt
  apply he.congr_deriv
  rw [← physical_generator h hroot, mul_smul_comm, ← mul_assoc, swapM_mul_swapM,
    one_mul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Every regular interaction differs from the normalized logarithmic
derivative by a real scale and scalar shift. -/
theorem physical_affine {η : J → ℝ} {κ : ℝ} (hr : S.Rule η κ) :
    ∃ μ : ℝ, S.bond η = ((κ/8 : ℝ) : ℂ) •
        S.bond (fun j => (PairSpectrum.energy z j).re) + (μ : ℂ) • 1 := by
  let e (j : J) := (PairSpectrum.energy z j).re
  have hs : S.Rule (fun j => κ/8 * e j) κ := by
    intro j k he
    obtain ⟨hgap,hη⟩ := energy_rule h he
    refine ⟨hgap, ?_⟩
    change e j - e k = _ at hη
    rw [← mul_sub, hη]
    ring
  obtain ⟨μ,hμ⟩ := S.unique_labels hr hs
  refine ⟨μ, ?_⟩
  change S.bond η = _ • S.bond e + _
  rw [← S.complete]
  simp only [bond, hμ, Complex.ofReal_add, Complex.ofReal_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

end Kpz.Yangian.TensorSquare
