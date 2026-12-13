import Kpz.Profile.ScatterSimilarity

/-!
# Conjugate rapidities and the unitary paired row

At conjugate rapidities inside the open strip, the holomorphic product
test equals a matrix element of the unitary gate on the doubled
register. This last gate is also defined at either endpoint.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped MatrixOrder ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s r : ℕ} [NeZero d]

lemma upper_mem_strip {t : ℝ} (ht : |t| < 1) (u : ℝ) : upperPoint u t ∈ strip := by
  change |(upperPoint u t).im| < 1 / 2
  have h : 0 < (2:ℝ) := by norm_num
  simp [upperPoint, Complex.mul_im, abs_div]
  linarith

lemma lower_mem_strip {t : ℝ} (ht : |t| < 1) (u : ℝ) : conj (upperPoint u t) ∈ strip := by
  change |(conj (upperPoint u t)).im| < 1 / 2
  rw [Complex.conj_im, abs_neg]
  exact upper_mem_strip ht u

lemma lift_factor (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ)
    (A : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (w : ℂ) :
    spectralFactor (f.mapMatrix A) w 0 = f.mapMatrix (spectralFactor A w 0) := by
  rw [spectralFactor, spectralFactor, map_add, map_smul, map_smul, map_one]

namespace RectangleModule

variable (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

def pairedAsGate (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u t : ℝ) (ht : |t| ≤ 1) :
    Gate (ι × ι) d where
  R := R.pairedGate u t
  unit_left := R.pairedGate_unitary ha₀ ha hs ht u
  unit_right := mul_eq_one_comm.mp (R.pairedGate_unitary ha₀ ha hs ht u)

lemma doubleRow_merged (u v : ℂ) (r : ℕ) :
    R.doubleRow u v r =
      UgOf (flatten (spectralFactor R.pairA u 0) * flatten (spectralFactor R.pairB v 0)) := by
  let A := spectralFactor R.pairA u 0
  let B := spectralFactor R.pairB v 0
  have hc (i j : Fin r) (h : i ≠ j) :
      Commute (thA i (flatten A)) (thA j (flatten B)) := by
    apply thA_commuting _ h
    dsimp only [A, B, pairA, pairB]
    rw [lift_factor, lift_factor]
    exact fun _ _ _ _ => aux_site_comm _ _
  rw [doubleRow, polynomialRow, polynomialRow, UgOf, UgOf, UgOf,
    zip_words _ _ hc (lI_nodup r)]
  simp only [map_mul]
  rfl

lemma doubleRow_pair (u t : ℝ) (r : ℕ) :
    let c := (pairDen (halfWidth a s) u t : ℂ)⁻¹
    UgOf (r := r) (R.pairProduct u t) =
      c ^ (lI r).length • R.doubleRow (upperPoint u t) (conj (upperPoint u t)) r := by
  dsimp only [pairProduct, orderedGate]
  rw [scaled_UgOf, doubleRow_merged]
  simp only [spectralFactor, zero_add, map_add, map_smul, map_one]

set_option maxHeartbeats 600000 in
lemma doubleRow_similarity (u t : ℝ) (ht : |t| < 1) (r : ℕ) :
    let D := auxHom (ι × ι) (Cfg d r)
      (CFC.sqrt (R.exchangeMatrix ha₀ ha (t := t) (by simpa using ht)))
    let c := (pairDen (halfWidth a s) u t : ℂ)⁻¹
    D * (c ^ (lI r).length • R.doubleRow (upperPoint u t) (conj (upperPoint u t)) r) =
      (R.pairedAsGate ha₀ ha hs u t ht.le).Ug * D := by
  dsimp only
  rw [← R.doubleRow_pair]
  exact UgOf_intertwine (G := R.pairedAsGate ha₀ ha hs u t ht.le)
    (R.pairedGate_similarity ha₀ ha (t := t) (by simpa using ht) u) r

set_option maxHeartbeats 600000 in
theorem productKernel_pair (p : ℤ) (A B : Matrix (Cfg d r) (Cfg d r) ℂ)
    (u t : ℝ) (ht : |t| < 1) :
    R.productKernel A B (upperPoint u t) (conj (upperPoint u t)) =
      ⟪emb p r A, (R.pairedAsGate ha₀ ha hs u t ht.le).Trow (emb p r B)⟫_ℂ := by
  rw [productKernel, ← intervalTest_real]
  exact intervalTest_similarity _ _ _
    (sqrt_unit (R.exchange_posDef ha₀ ha (x := t) (by simpa using ht)))
    (R.doubleRow_unit ha₀ ha hs (upper_mem_strip ht u) (lower_mem_strip ht u) r)
    (R.doubleRow_similarity ha₀ ha hs u t ht r)

end RectangleModule

end Kpz.Profile.Scatter
