import Kpz.Experiment.ChargeLawExp
import Kpz.Experiment.MeasurementVariance
import Kpz.Setting.GaugeDynamics

/-!
# The two-measurement law in a colour basis

The proof of thm:transfer-moments starts by measuring the colours of all sites at both times
.  Here:

* `chargeLaw_eq_twoLaw`: the two-measurement law of a Hermitian charge `A` under the evolution `V`
  may be computed in any orthonormal basis in which `A` is diagonal;
* `finiteTransferLaw_colour`: after the global rotation that makes `q` real diagonal with entries
  `μ`, the finite-volume transfer has the law of `Q(σ) - Q(ρ)`, `Q(σ) = Σ_{x ≤ 0} μ(σ_x)`, where
  `(σ, ρ)` has the law `d^{-2N} |⟨ρ| e^{-itH} |σ⟩|²` (proof of thm:transfer-moments);
* `twoLaw_spin_second`: for site weights `a`, `E (F(σ) - F(ρ))² = ‖F - τ_t(F)‖²` with
  `F = Σ_i a_i q_i` (proof of thm:transfer-moments with `f = g`).
-/
noncomputable section
open Matrix Finset MeasureTheory NormedSpace
open scoped Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

instance twoLaw_finite (V : Matrix ι ι ℂ) (Q : ι → ℝ) : IsFiniteMeasure (twoLaw V Q) := by
  constructor
  simp only [twoLaw, Measure.finsetSum_apply, MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun p _ => ENNReal.ofReal_lt_top

lemma conj_exp_eq_diagonal {A W : Matrix ι ι ℂ} (hW : W * Wᴴ = 1) {Q : ι → ℝ}
    (hQ : W * A * Wᴴ = diagonal fun x => (Q x : ℂ)) (z : ℂ) :
    W * exp (z • A) * Wᴴ = diagonal fun x => Complex.exp (z * Q x) := by
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv hW
  have hu : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).2 (Matrix.isUnit_det_of_right_inverse hW)
  rw [← hinv, ← Matrix.exp_conj _ _ hu, hinv, Matrix.mul_smul, Matrix.smul_mul, hQ,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg diagonal
  funext x
  rw [Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- The two-measurement law of a Hermitian charge `A` can be computed in any orthonormal basis in
which `A` is diagonal: it is the law of `Q(x) - Q(y)` under the weights `|⟨y|V|x⟩|²/dim`. -/
theorem chargeLaw_eq_twoLaw {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (V : Matrix ι ι ℂ)
    {W : Matrix ι ι ℂ} (hW : W * Wᴴ = 1) (Q : ι → ℝ)
    (hQ : W * A * Wᴴ = diagonal fun x => (Q x : ℂ)) :
    chargeLaw hA V = twoLaw (W * V * Wᴴ) Q := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have hfin : IsFiniteMeasure (chargeLaw hA V) := twoLaw_finite _ _
  apply Measure.ext_of_charFun
  funext u
  have hz : ∀ j : ℝ, Complex.exp ((u : ℂ) * j * Complex.I) =
      Complex.exp (((u : ℂ) * Complex.I) * j) := fun j => by congr 1; ring
  rw [chargeLaw_charFun, charFun_apply_real]
  simp_rw [hz]
  rw [twoLaw_cexp]
  apply congrArg (fun v : ℂ => v / (Fintype.card ι : ℂ))
  have hm : (diagonal fun x => Complex.exp (-(((u : ℂ) * Complex.I) * Q x))) =
      W * exp ((-((u : ℂ) * Complex.I)) • A) * Wᴴ := by
    rw [conj_exp_eq_diagonal hW hQ]
    congr 1; funext x; congr 1; ring
  have hc : ∀ X Y : Matrix ι ι ℂ, (W * X * Wᴴ) * (W * Y * Wᴴ) = W * (X * Y) * Wᴴ := by
    intro X Y
    calc (W * X * Wᴴ) * (W * Y * Wᴴ) = W * X * (Wᴴ * W) * Y * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hV : (W * V * Wᴴ)ᴴ = W * Vᴴ * Wᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hm, ← conj_exp_eq_diagonal hW hQ, hV, hc, hc, hc, Matrix.trace_mul_cycle W, hW',
    Matrix.one_mul]

/-- The second moment of the two-measurement law of a diagonal charge `D` under a unitary `V`
is the normalized Hilbert--Schmidt norm of `D - V^* D V`. -/
theorem twoLaw_second_heisenberg {V : Matrix ι ι ℂ} (hl : Vᴴ * V = 1) (hr : V * Vᴴ = 1)
    (Q : ι → ℝ) :
    let D := diagonal fun x => (Q x : ℂ)
    let B := D - Vᴴ * D * V
    ∫ j, j ^ 2 ∂twoLaw V Q = (trace (Bᴴ * B)).re / Fintype.card ι := by
  intro D B
  have hB : V * D - D * V = V * B := by simp [B, Matrix.mul_sub, ← Matrix.mul_assoc, hr]
  have hnorm : (V * B)ᴴ * (V * B) = Bᴴ * B := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hl, Matrix.one_mul]
  have h := twoLaw_second V Q
  dsimp only at h
  rw [h, hB, hnorm]

end general

variable {d : ℕ} [NeZero d]

/-- The weighted colour sum `Σ_i a_i μ(σ_i)` of a configuration. -/
def colSum {r : ℕ} (μ : Fin d → ℝ) (a : Fin r → ℝ) (σ : Cfg d r) : ℝ := ∑ i, a i * μ (σ i)

/-- The weighted sum `Σ_i a_i q_i` of one-site charges. -/
def wCharge {r : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) (a : Fin r → ℝ) :
    Matrix (Cfg d r) (Cfg d r) ℂ := ∑ i, (a i : ℂ) • loc i q

/-- A one-site diagonal matrix is diagonal in the colour basis. -/
lemma loc_diagonal_colour {r : ℕ} (j : Fin r) (f : Fin d → ℂ) :
    loc j (diagonal f) = diagonal fun w : Cfg d r => f (w j) := by
  ext w w'
  rw [loc_apply, diagonal_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h₁ h₂
    · exfalso; apply h; rw [h₁, ← h₂]; simp
    · rfl
    · rfl

lemma wCharge_diagonal {r : ℕ} (μ : Fin d → ℝ) (a : Fin r → ℝ) :
    wCharge (diagonal fun c => (μ c : ℂ)) a = diagonal fun σ => ((colSum μ a σ : ℝ) : ℂ) := by
  unfold wCharge colSum
  simp_rw [loc_diagonal_colour]
  ext σ σ'
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : σ = σ'
  · subst h; simp
  · simp [h]

lemma conj_tp_wCharge {r : ℕ} {G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1)
    (q : Matrix (Fin d) (Fin d) ℂ) (a : Fin r → ℝ) :
    tp G * wCharge q a * tp Gᴴ = wCharge (G * q * Gᴴ) a := by
  unfold wCharge
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_tp_loc hG]

/-- The indicator of the left half `[-N+1, 0]` of the interval `[-N+1, N]`. -/
def leftW (N : ℕ) : Fin (2 * N) → ℝ := fun i => if (i : ℕ) < N then 1 else 0

lemma leftCharge_eq_wCharge (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    leftCharge q N = wCharge q (leftW N) := by
  unfold leftCharge prefixCharge wCharge leftW
  rw [Finset.sum_fin_eq_sum_range]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_subset (Finset.range_subset_range.2 (by omega : N ≤ 2 * N)) fun i hi hi' => ?_)
  · have h1 : i < N := Finset.mem_range.1 hi
    have h2 : i < 2 * N := by omega
    rw [dif_pos h2, dif_pos h2]; simp [h1]
  · have h2 := Finset.mem_range.1 hi
    have h1 : ¬ i < N := fun h => hi' (Finset.mem_range.2 h)
    rw [dif_pos h2]; simp [h1]

/-- The open-chain evolution commutes with the global rotation `g^{⊗Λ}`. -/
lemma conj_tp_spinUnitary {G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1) (L : ℕ) (t : ℝ) :
    (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * spinUnitary d L t * tp Gᴴ = spinUnitary d L t := by
  have hAB : (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * tp Gᴴ = 1 := by rw [tp_mul, hG, tp_one]
  have hinv : (tp G : Matrix (Cfg d L) (Cfg d L) ℂ)⁻¹ = tp Gᴴ := Matrix.inv_eq_right_inv hAB
  have hu : IsUnit (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hAB)
  unfold spinUnitary
  rw [← hinv, ← Matrix.exp_conj _ _ hu, hinv]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, conj_tp_HI hG]

/-- **Colour-basis form of the finite-volume transfer** (proof of thm:transfer-moments): if `g q g^*` is real
diagonal with entries `μ`, the transfer `J_Λ(t)` on `Λ = [-N+1, N]` has the law of
`Σ_{x ≤ 0} (μ(σ_x) - μ(ρ_x))`, where the pair of colour configurations `(σ, ρ)` has the law
`d^{-2N} |⟨ρ| e^{-itH_Λ} |σ⟩|²`. -/
theorem finiteTransferLaw_colour {q G : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q)
    (hG : G * Gᴴ = 1) {μ : Fin d → ℝ} (hμ : G * q * Gᴴ = diagonal fun c => (μ c : ℂ))
    (N : ℕ) (t : ℝ) :
    finiteTransferLaw hH N t = twoLaw (spinUnitary d (2 * N) (-t)) (colSum μ (leftW N)) := by
  have hAB : (tp G : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ) * (tp G)ᴴ = 1 := by
    rw [tp_conjTranspose, tp_mul, hG, tp_one]
  have h := chargeLaw_eq_twoLaw (leftCharge_hermitian hH N) (spinUnitary d (2 * N) (-t)) hAB
    (colSum μ (leftW N))
    (by rw [tp_conjTranspose, leftCharge_eq_wCharge, conj_tp_wCharge hG, hμ, wCharge_diagonal])
  rw [tp_conjTranspose, conj_tp_spinUnitary hG] at h
  exact h

/-- `E (F(σ) - F(ρ))² = ‖F - τ_t(F)‖²` for the weighted colour sum `F = Σ_i a_i q_i` of a real
diagonal `q` (proof of thm:transfer-moments). -/
theorem twoLaw_spin_second {L : ℕ} (b : ℤ) (μ : Fin d → ℝ) (a : Fin L → ℝ) (t : ℝ) :
    ∫ j, j ^ 2 ∂twoLaw (spinUnitary d L (-t)) (colSum μ a) =
      ‖emb b L (wCharge (diagonal fun c => (μ c : ℂ)) a -
        heisenberg t (wCharge (diagonal fun c => (μ c : ℂ)) a))‖ ^ 2 := by
  have h := twoLaw_second_heisenberg
    (Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary (d := d) (L := L) (-t)))
    (Unitary.mul_star_self_of_mem (spinUnitary_mem_unitary (d := d) (L := L) (-t))) (colSum μ a)
  dsimp only at h
  rw [h, norm_emb, ← wCharge_diagonal, spinUnitary_adjoint, neg_neg, card_Cfg]
  unfold nrmA heisenberg
  rw [Real.sq_sqrt]
  refine div_nonneg ?_ (by positivity)
  rw [trace_adjoint_mul_re]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _

end Kpz.Experiment
