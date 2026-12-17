import Kpz.Yangian.Differentiated
import Kpz.Yangian.HighRapidity

/-!
# From a forest to the physical scattering identities

These statements collect the consequences of the edge rules for
three arbitrary site representations and for the physical gate.
-/

noncomputable section

open Matrix Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ρ] [DecidableEq ρ] [Nonempty ι] [Nonempty κ] [Nonempty ρ]
  {A : Rep G ι} {B : Rep G κ} {C : Rep G ρ}
  {J K H : Type*} [Fintype J] [Fintype K] [Fintype H]

/-- The three forests give rational spin gates on the whole real axis
which satisfy the Yang--Baxter equation. -/
theorem forest_yang_baxter (S : PairSpectrum A B J) (U : PairSpectrum A C K)
    (W : PairSpectrum B C H)
    (hs : S.graph.IsAcyclic) (hu : U.graph.IsAcyclic) (hw : W.graph.IsAcyclic)
    (gs : S.Gaps) (gu : U.Gaps) (gw : W.Gaps) (j₀ : J) (k₀ : K) (l₀ : H) :
    ∃ (l : ℝ → J → ℂ) (r : ℝ → K → ℂ) (t : ℝ → H → ℂ),
      S.Labels j₀ l ∧ U.Labels k₀ r ∧ W.Labels l₀ t ∧
      (∀ j, RealAxisRational (fun u => l u j)) ∧
      (∀ k, RealAxisRational (fun u => r u k)) ∧
      (∀ i, RealAxisRational (fun u => t u i)) ∧
      ∀ u v w : ℝ, emb12 (S.op (l (u-v))) * emb13 (U.op (r (u-w))) * emb23 (W.op (t (v-w))) =
        emb23 (W.op (t (v-w))) * emb13 (U.op (r (u-w))) * emb12 (S.op (l (u-v))) := by
  obtain ⟨l,hl⟩ := S.forest hs gs j₀
  obtain ⟨r,hr⟩ := U.forest hu gu k₀
  obtain ⟨t,ht⟩ := W.forest hw gw l₀
  exact ⟨l, r, t, hl, hr, ht, hl.rational, hr.rational, ht.rational,
    S.yang_baxter U W hl.continuous hr.continuous ht.continuous hl.ratios hr.ratios ht.ratios⟩

variable [NeZero d]

/-- The physical gate on the tensor square, with the regular bond fixed
by its normalization at the symmetric root. -/
theorem physical_gate {S : TensorSquare V J} {root : J} {z : ℝ → J → ℂ}
    (h : S.pair.Labels root z) (he : S.ε root = 1) :
    let R := fun u => S.pair.op (z u)
    let η := fun j => (PairSpectrum.energy z j).re
    (∀ u, (R u)ᴴ * R u = 1 ∧ R u * (R u)ᴴ = 1 ∧ Invariant V (R u)) ∧
    (∃ C : ℝ, ∀ u : ℝ, u ≠ 0 →
      ‖R u - (1 + (Complex.I/u) • (coupling V - (S.pair.x root : ℂ) • 1))‖ ≤ C / u^2) ∧
    R 0 = swapM ∧ S.Rule η 8 ∧ η root = 0 ∧
    Complex.I • ((swapM : Two d) * deriv R 0) = S.bond η ∧
    (∀ u, Complex.I • adM (emb23 (S.bond η)) (emb13 (R u) * emb12 (R u)) =
      emb13 (deriv R u) * emb12 (R u) - emb13 (R u) * emb12 (deriv R u)) := by
  refine ⟨fun u => ⟨(h.unitary u).1, (h.unitary u).2, fun a => (h.gate u).total a⟩,
    h.high_rapidity, TensorSquare.regular_at_zero h he, TensorSquare.energy_rule h,
    ?_, TensorSquare.physical_generator h he, physical_sutherland h he h⟩
  simp only [h.energy_root, Complex.zero_re]

end Kpz.Yangian
