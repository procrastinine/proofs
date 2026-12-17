import Kpz.Experiment.CountingComplex
import Kpz.Experiment.FiniteChain
import Kpz.ModeExclusion.ProjectorMoments
import Kpz.ModeExclusion.BlockCounts

/-!
# Initial and final block spin measurements in a finite chain

Each block has N² sites and starts at position i N². We use an open
chain with left endpoint b and length L. All identities involving
the location of a block are used once the chain contains the block.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.Experiment Kpz.ModeExclusion.Microscopic.Interval


/-- The block spin is the sum of the on-site charges divided by N,
embedded by identities outside the block. -/
def measuredSpin (q : Matrix (Fin d) (Fin d) ℂ) (N i : ℕ) (b : ℤ) (L : ℕ) :=
  (N:ℂ)⁻¹ • padL d b L ((↑(i*N^2):ℤ)-b).toNat (N^2) (charge q)

lemma measuredSpin_herm (hh : qᴴ = q) (N i : ℕ) (b : ℤ) (L : ℕ) :
    (measuredSpin q N i b L).IsHermitian := by
  rw [Matrix.IsHermitian,measuredSpin,conjTranspose_smul,← pad_adjoint,star_charge hh,
    star_inv₀,star_natCast]

variable {b : ℕ → ℤ} {L : ℕ → ℕ}

lemma measuredSpin_power (q : Matrix (Fin d) (Fin d) ℂ)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N i : ℕ) :
    ∀ᶠ z in atTop, ∀ k : ℕ,
      emb (b z) (L z) ((measuredSpin q N i (b z) (L z)) ^ k) = blockPower q N i k := by
  filter_upwards [hframe (i*N^2+N^2)] with z hz
  intro k
  let o := ((↑(i*N^2):ℤ)-b z).toNat
  have he : b z + (o:ℤ) = ↑(i*N^2) := by unfold o; omega
  have ho : o + N^2 ≤ L z := by omega
  rw [measuredSpin,← padStar_apply ho,smul_pow,← map_pow,padStar_apply,emb_smul,emb_padL ho,
    he,blockPower]

lemma measuredSpin_moment (q : Matrix (Fin d) (Fin d) ℂ)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N i : ℕ) :
    ∀ᶠ z in atTop, ∀ k : ℕ,
      ntr ((measuredSpin q N i (b z) (L z)) ^ k) = blockMoment q N k := by
  filter_upwards [measuredSpin_power q hframe N i] with z hz
  intro k
  rw [← block_mean q N i k,← hz k,one_eq_emb (b z) (L z),inner_emb,conjTranspose_one,
    one_mul,ntr,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]

/-- Joint law of the projective measurements on block j at time 0 and
on block i at time N³ t, with the normalized trace as initial state. -/
def spinOutcomes (hh : qᴴ = q) (N t i j : ℕ) (b : ℤ) (L : ℕ) : Measure (ℝ × ℝ) :=
  outcomeLaw (measuredSpin_herm hh N j b L) (measuredSpin_herm hh N i b L)
    (spinUnitary d L (-((N:ℝ)^3 * t)))

lemma spinOutcomes_prob (hh : qᴴ = q) (N t i j : ℕ) (b : ℤ) (L : ℕ) :
    IsProbabilityMeasure (spinOutcomes hh N t i j b L) := by
  apply outcomeLaw_prob
  rw [spinUnitary_adjoint,← spinUnitary_add,neg_add_cancel,spinUnitary_zero]

lemma spinOutcomes_integrable (hh : qᴴ = q) (N t i j : ℕ) (b : ℤ) (L : ℕ)
    (f : ℝ × ℝ → ℝ) : Integrable f (spinOutcomes hh N t i j b L) :=
  outcomeLaw_integrable _ _ _ _

lemma spinOutcomes_marginals (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) :
    ∀ᶠ z in atTop, ∀ k : ℕ,
      raw (spinOutcomes hh N t i j (b z) (L z)) Prod.fst k = (blockMoment q N k).re ∧
      raw (spinOutcomes hh N t i j (b z) (L z)) Prod.snd k = (blockMoment q N k).re := by
  filter_upwards [measuredSpin_moment q hframe N i,measuredSpin_moment q hframe N j] with z hi hj
  intro k
  unfold spinOutcomes
  rw [outcomeLaw_fst,outcomeLaw_snd,hi k,hj k]
  · exact ⟨rfl,rfl⟩
  · rw [spinUnitary_adjoint,← spinUnitary_add,add_neg_cancel,spinUnitary_zero]
  · rw [spinUnitary_adjoint,← spinUnitary_add,neg_add_cancel,spinUnitary_zero]

end Kpz.ModeExclusion.Microscopic
