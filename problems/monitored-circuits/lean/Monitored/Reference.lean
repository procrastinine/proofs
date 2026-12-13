module

public import Monitored.Trajectory

/-!
# Exact rank of the encoded reference

Use an isometry from the reference basis into the input, followed by
one extra Haar unitary. A rectangular minor of the trajectory supplies
a square minor after encoding. This also treats a reference larger
than the dimension left by the cut.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Monitored

variable {I O K : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- Select specified columns of M by choosing an ambient matrix W
before testing the polynomial in the encoder. -/
theorem select_columns {J : Type*} (B : Matrix I K ℂ) (hB : B.conjTranspose * B = 1)
    (c : J ↪ K) (f : J → I) :
    ∃ W : Matrix I I ℂ, ∀ (M : Matrix O I ℂ) (i : O) (j : J),
      (M * W * B) i (c j) = M i (f j) := by
  let C : Matrix I K ℂ := Matrix.of fun i k =>
    Function.extend c (fun j => if i = f j then 1 else 0) (fun _ => 0) k
  have hc : ∀ i j, C i (c j) = if i = f j then 1 else 0 :=
    fun i j => c.injective.extend_apply (fun j => if i = f j then 1 else 0) (fun _ => 0) j
  refine ⟨C * B.conjTranspose, fun M i j => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one, Matrix.mul_apply]
  simp [hc, mul_ite]

theorem rank_scale {c : ℂ} (hc : c ≠ 0) (M : Matrix O K ℂ) :
    (c • M).rank = M.rank := by
  have h (a : ℂ) (N : Matrix O K ℂ) : (a • N).rank ≤ N.rank := by
    simpa using Matrix.rank_mul_le_left N (a • (1 : Matrix K K ℂ))
  apply le_antisymm (h c M)
  simpa [smul_smul, hc] using h c⁻¹ (c • M)

variable [Fintype O]

/-- Normalized reduced density matrix on the reference when M is the
coefficient matrix with reference columns. -/
def reference (M : Matrix O K ℂ) : Matrix K K ℂ :=
  (M.conjTranspose * M).trace⁻¹ • (M.conjTranspose * M).transpose

theorem rank_reference (M : Matrix O K ℂ) : (reference M).rank = M.rank := by
  by_cases hm : M = 0
  · simp [hm, reference]
  rw [reference, rank_scale (inv_ne_zero (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hm)),
    Matrix.rank_transpose, Matrix.rank_conjTranspose_mul_self]

namespace Wiring.Record

variable {V E D : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq D] [Fintype D] [DecidableEq O]
  {G : Wiring V E} {ι : G.Site → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
  (r : G.Record D I O ι)

def encoded (B : Matrix I K ℂ) (x : WithEncoder I ι) : Matrix O K ℂ :=
  r.kraus x.1 * x.2 * B

omit [Fintype O] [Fintype K] [DecidableEq K] in
theorem encoded_entire (B : Matrix I K ℂ) : EntireMatrix (r.encoded B) := by
  have hg : EntireMatrix (fun x : WithEncoder I ι => r.kraus x.1) :=
    r.entire Prod.fst fun j =>
      EntireMatrix.linear ((LinearMap.proj j : AlgebraOf ι →ₗ[ℂ] Matrix (ι j) (ι j) ℂ).comp
        (LinearMap.fst ℂ (AlgebraOf ι) (Matrix I I ℂ)))
  have hw : EntireMatrix (fun x : WithEncoder I ι => x.2) :=
    EntireMatrix.linear (LinearMap.snd ℂ (AlgebraOf ι) (Matrix I I ℂ))
  exact (hg.mul hw).mul (EntireMatrix.const B)

omit [Fintype O] in
theorem encoded_rank_ae (d : D) (B : Matrix I K ℂ) (hB : B.conjTranspose * B = 1) :
    ∀ᵐ g ∂haarEncoded I ι,
      (r.encoded B (encodedEntries I ι g)).rank = min (Fintype.card K) (Fintype.card D ^ G.width) := by
  let n := min (Fintype.card K) (Fintype.card D ^ G.width)
  obtain ⟨c⟩ : Nonempty (Fin n ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by simp [n])
  obtain ⟨u⟩ : Nonempty (Fin n ↪ (Fin G.width → D)) :=
    Function.Embedding.nonempty_of_card_le (by simp [n])
  let q := G.routing_exists.some
  let row := fun i => r.out (q.label d G.output (u i))
  let col := fun i => r.inp (q.label d G.input (u i))
  obtain ⟨W, hw⟩ := select_columns (O := O) B hB c col
  let f (x : WithEncoder I ι) := ((r.encoded B x).submatrix row c).det
  have hf : AnalyticOnNhd ℂ f univ := ((r.encoded_entire B).submatrix row c).det
  have h : f (r.realize (q.witness d), W) ≠ 0 := by
    have heq (i j : Fin n) :
        ((r.encoded B (r.realize (q.witness d), W)).submatrix row c) i j =
          q.minor d (q.witness d) (u i) (u j) := by
      rw [Matrix.submatrix_apply, encoded]
      dsimp only
      rw [hw]
      simp [row, col, kraus, realize_witness, Routing.minor]
    exact det_diagonal_block _ (fun i => heq i i ▸ q.diagonal_ne d (u i))
      (fun i j hij => (heq i j).trans (q.off_diagonal d _ _ (u.injective.ne hij)))
  filter_upwards [encoded_ae_ne_zero I ι hf h] with g hg
  apply le_antisymm
  · exact le_min (Matrix.rank_le_card_width _)
      ((Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (r.rank_le _)))
  · change n ≤ _
    rw [← Fintype.card_fin n]
    exact card_le_of_minor _ (r := row) (c := c) hg

/-- Joint almost-sure rank formula for every consistent record under
any gate and encoder law absolutely continuous relative to product Haar. -/
theorem reference_all_ae (d : D) (B : Matrix I K ℂ) (hB : B.conjTranspose * B = 1)
    {μ : Measure (Gates ι × Gate I)} (hμ : μ ≪ haarEncoded I ι) :
    ∀ᵐ g ∂μ, ∀ a : G.Record D I O ι,
      (reference (a.encoded B (encodedEntries I ι g))).rank =
        min (Fintype.card K) (Fintype.card D ^ G.width) := by
  apply hμ.ae_le
  apply ae_all_iff.mpr
  intro a
  filter_upwards [a.encoded_rank_ae d B hB] with g hg
  rw [rank_reference, hg]

theorem qubit_all_ae (d : D) (hd : 2 ≤ Fintype.card D)
    (B : Matrix I (Fin 2) ℂ) (hB : B.conjTranspose * B = 1)
    {μ : Measure (Gates ι × Gate I)} (hμ : μ ≪ haarEncoded I ι) :
    ∀ᵐ g ∂μ, ∀ a : G.Record D I O ι,
      let M := a.encoded B (encodedEntries I ι g)
      (M.conjTranspose * M).trace ≠ 0 ∧
        (reference M).rank = if G.width = 0 then 1 else 2 := by
  filter_upwards [reference_all_ae (O := O) d B hB hμ] with g hg a
  have he := hg a
  rw [Fintype.card_fin] at he
  have hr : min 2 (Fintype.card D ^ G.width) = if G.width = 0 then 1 else 2 := by
    split
    · rename_i h
      simp [h]
    · rename_i h
      apply min_eq_left
      exact hd.trans (Nat.le_self_pow h _)
  rw [hr] at he
  refine ⟨?_, he⟩
  intro h
  have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h
  rw [rank_reference, hz, Matrix.rank_zero] at he
  split at he <;> contradiction

end Wiring.Record
end Monitored
