module

public import Mbl.Sun.Soft

/-!
# One step in the construction of a conserved spin

The estimate is a normalized Hilbert–Schmidt bound. The random upper
bound depends on the old levels and the coupling to the new spin.
It works simultaneously for all old spin values obeying the within-copy
Lipschitz condition. No minimum spacing of the old spectrum is assumed.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The observable with eigenvalues b in the basis of columns of U. -/
def dress (U : Matrix ι ι ℂ) (b : ι → ℝ) := U * realDiag b * star U

/-- A column as a vector, in the convention for matrix multiplication. -/
def column (U : Matrix ι ι ℂ) (i : ι) : ι → ℂ := fun j => U j i

variable {U H W S : Matrix ι ι ℂ} {E b : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma column_apply (U : Matrix ι ι ℂ) (i j : ι) : column U i j = U j i := rfl

omit [DecidableEq ι] in
lemma column_mul (A U : Matrix ι ι ℂ) (i : ι) :
    column (A * U) i = A *ᵥ column U i := rfl

private lemma normSq_left (z : ℂ) :
    starRingEnd ℂ z * z = (normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]

theorem unitary_column (hU : U ∈ unitary (Matrix ι ι ℂ)) (i : ι) :
    ∑ j, normSq (U j i) = 1 := by
  have he : (star U * U) i i = 1 := by rw [(Unitary.mem_iff.mp hU).1]; simp
  simpa only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.star_def,
    normSq_left, Complex.re_sum, ofReal_re, one_re] using congrArg Complex.re he

theorem column_mean (hU : U ∈ unitary (Matrix ι ι ℂ)) (W : Matrix ι ι ℂ) :
    (∑ i, (star (W *ᵥ column U i) ⬝ᵥ W *ᵥ column U i).re) / (Fintype.card ι : ℝ) =
      hsSq W := by
  rw [← hsSq_mul_unitary hU W, hsSq_eq_sum, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun i j => normSq ((W * U) i j))]
  simp only [← column_mul, dotProduct, Pi.star_apply, column_apply, Complex.star_def,
    normSq_left, Complex.re_sum, ofReal_re]

theorem dress_coords (hU : U ∈ unitary (Matrix ι ι ℂ)) (b : ι → ℝ) :
    coords U (dress U b) = realDiag b := by
  rw [dress, coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hU).1,
    one_mul, Matrix.mul_assoc, (Unitary.mem_iff.mp hU).1, mul_one]

theorem dress_commutes (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (b : ι → ℝ) : Commute H (dress U b) := by
  show H * dress U b = dress U b * H
  apply coords_injective hU
  rw [coords_mul hU, coords_mul hU, hE, dress_coords hU]
  ext i j
  by_cases he : i = j <;> simp [realDiag, mul_diagonal, he, mul_comm]

/-- The old basis diagonalizes the uncoupled Hamiltonian and the new
spin simultaneously. W reverses that spin. H includes W. -/
structure Step (ι : Type*) [Fintype ι] [DecidableEq ι] where
  H : Matrix ι ι ℂ
  W : Matrix ι ι ℂ
  S : Matrix ι ι ℂ
  U : Matrix ι ι ℂ
  d : ι → ℝ
  σ : ι → ℝ
  herm : H.IsHermitian
  sign : S.IsHermitian
  square : S * S = 1
  basis : U ∈ unitary (Matrix ι ι ℂ)
  slopes : ∀ i, σ i = 1 ∨ σ i = -1
  spin : ∀ i, S *ᵥ column U i = (σ i : ℂ) • column U i
  source : ∀ i, H *ᵥ column U i = (d i : ℂ) • column U i + W *ᵥ column U i
  flip : ∀ i, S *ᵥ W *ᵥ column U i = -(σ i : ℂ) • (W *ᵥ column U i)

namespace Step

variable (P : Step ι)

def total (h : ℝ) : Matrix ι ι ℂ := P.H + (h : ℂ) • P.S

theorem total_hermitian (h : ℝ) : (P.total h).IsHermitian :=
  P.herm.add (P.sign.smul (show IsSelfAdjoint (h : ℂ) by simp [IsSelfAdjoint]))

def basisAt (h : ℝ) : Matrix ι ι ℂ :=
  (P.total_hermitian h).eigenvectorUnitary

def energyAt (h : ℝ) : ι → ℝ := (P.total_hermitian h).eigenvalues

theorem basisAt_mem (h : ℝ) : P.basisAt h ∈ unitary (Matrix ι ι ℂ) :=
  (P.total_hermitian h).eigenvectorUnitary.property

theorem energyAt_eq (h : ℝ) :
    coords (P.basisAt h) (P.total h) = realDiag (P.energyAt h) :=
  coords_spectral (P.total_hermitian h)

/-- Loss for an old basis vector. -/
def displaced (w : ℝ) (i : ι) (h : ℝ) : ℝ :=
  transfer w (P.d i) (P.σ i) (column P.U i) P.basisAt P.energyAt h

/-- A common upper bound for changing any one of the old spin labels. -/
def charge (w : ℝ) (i : ι) (h : ℝ) : ℝ :=
  8 * P.displaced w i h + 4 * collisions w P.d P.σ i h

def error (w : ℝ) (h : ℝ) : ℝ :=
  (∑ i, P.charge w i h) / (Fintype.card ι : ℝ)

theorem charge_nonneg (w : ℝ) (i : ι) (h : ℝ) : 0 ≤ P.charge w i h :=
  add_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (cost_nonneg _ _) (normSq_nonneg _)))
    (mul_nonneg (by norm_num) (collisions_nonneg _ _ _ _ _))

theorem error_nonneg (w : ℝ) (h : ℝ) : 0 ≤ P.error w h :=
  div_nonneg (Finset.sum_nonneg fun i _ => P.charge_nonneg w i h) (by positivity)


variable {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ w : ℝ}

theorem charge_average (hμ : BoundedDensity μ ρ) (hw : 0 < w) (i : ι) :
    Integrable (P.charge w i) μ ∧
      (∫ h, P.charge w i h ∂μ) ≤
        (4 * Real.pi * ρ / w) * (star (P.W *ᵥ column P.U i) ⬝ᵥ P.W *ᵥ column P.U i).re +
        4 * Fintype.card ι * (ρ * w) := by
  obtain ⟨_, hi, ht⟩ := field_average hμ hw P.herm P.sign P.square (P.slopes i)
    (P.spin i) (P.source i) (P.flip i) P.basisAt_mem P.energyAt_eq
  obtain ⟨hj, hc⟩ := collisions_average hμ hw P.d P.σ i
  refine ⟨(hi.const_mul 8).add (hj.const_mul 4), ?_⟩
  unfold charge displaced
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))).trans_eq ?_
  ring

variable [Nonempty ι]

/-- The expected loss is bounded by the sum of the cost of displacing
spectral weight and that of a collision between opposite slopes. -/
theorem error_average (hμ : BoundedDensity μ ρ) (hw : 0 < w) :
    Integrable (P.error w) μ ∧
      (∫ h, P.error w h ∂μ) ≤
        4 * Real.pi * ρ / w * hsSq P.W + 4 * Fintype.card ι * (ρ * w) := by
  have hi (i : ι) := (P.charge_average hμ hw i).1
  have hj := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine ⟨hj.div_const _, ?_⟩
  unfold error
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun i _ => (P.charge_average hμ hw i).2)) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← column_mean P.basis P.W]
  field_simp


/-- The same function of energy works for every level, including ties. -/
def next (w : ℝ) (b : ι → ℝ) (h : ℝ) : ℝ → ℝ :=
  envelope w (bare P.d P.σ h) b

theorem next_regular (hw : 0 < w) (hb : ∀ i, |b i| ≤ 1) (h : ℝ) :
    Regular w (P.next w b h) :=
  envelope_regular hw hb _

theorem change_column (hw : 0 < w) (hb : ∀ i, |b i| ≤ 1)
    (hl : ∀ i j, P.σ i = P.σ j → |b i - b j| ≤ 2 / w * |P.d i - P.d j|)
    (i : ι) (h : ℝ) :
    (∑ j, (P.next w b h (P.energyAt h j) - b i)^2 *
        normSq ((star (P.basisAt h) * P.U) j i)) ≤ P.charge w i h := by
  let V := star (P.basisAt h) * P.U
  have hu : V ∈ unitary (Matrix ι ι ℂ) :=
    mul_mem (Unitary.star_mem (P.basisAt_mem h)) P.basis
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (envelope_cost_bound hw P.slopes hb hl i h (P.energyAt h j))
    (normSq_nonneg (V j i))).trans_eq ?_
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, unitary_column hu, mul_one]
  rfl

/-- A pathwise estimate with an integrable majorant. Both the choice of
the old spin values and the field at the current step are arbitrary. -/
theorem change (hw : 0 < w) (hb : ∀ i, |b i| ≤ 1)
    (hl : ∀ i j, P.σ i = P.σ j → |b i - b j| ≤ 2 / w * |P.d i - P.d j|)
    (h : ℝ) :
    hsSq (dress (P.basisAt h) (P.next w b h ∘ P.energyAt h) - dress P.U b) ≤
      P.error w h := by
  unfold dress realDiag error
  rw [hsSq_dressed_sub (P.basisAt_mem h) P.basis, Finset.sum_comm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    P.change_column hw hb hl i h) (by positivity)

end Step

end Mbl.Sun
