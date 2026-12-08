import Kpz.Mixture.PrincipalSpin
import Kpz.Mixture.Window
import Kpz.Experiment.TransferMoments

/-!
# cor:small-transfer: small transfers on the infinite chain

Setting of cor:small-transfer: the permutation chain, the charge
`q = diag(q_1, …, q_d)`, `q_i = (d+1)/2 - i` (`prinCharge`), and the transfer `J(t)` on the infinite
chain (`principalTransferLaw`, the weak limit of the finite-volume two-measurement laws).

* `small_transfer`: for all `t ≥ 0`, `m ≥ 0`,
  `P(|J(t)| ≤ m + R_d) ≥ (2/3) min(1, m / √(3 (E J(t)² + v_d)))`,
  `R_d = Σ_{i<j} (j-i)/2`, `v_d = Σ_{i<j} (j-i)²/12` (cor:small-transfer).
* `small_transfer_sharp`: the same with `1/2 ≤ R_d` and `1/12 ≤ v_d` in place of `R_d`, `v_d`.
* `small_transfer_scaling`: the consequences (cor:small-transfer), with constants depending on `d`.

Proof.  The manuscript derives the inequality from the identity in law of thm:mixture.  Here it is
derived from the principal `SU(2)` structure (`Kpz.Mixture.ladderLaw_principal`): the finite-volume
transfer is a mixture of uniform laws on `{-j, …, j}`, which gives the inequality with `1/2`, `1/12`
in finite volume (`Kpz.Mixture.LadderLaw.window`); the inequality passes to the weak limit because
`{|x| ≤ m + 1/2}` is closed and the second moments converge.  The same route gives
`P(J(t) = 0) ≥ C⁻¹ t^{-1/3} e^{-CΦ}` for every `d ≥ 2`, which the manuscript states for `d = 2`.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Topology
namespace Kpz.Experiment

open Kpz.CurrentBound
open Kpz.Lax Kpz.Mixture

variable {d : ℕ} [NeZero d]

/-! ### The principal charge -/

/-- `q = diag(q_1, …, q_d)`, `q_i = (d+1)/2 - i` (cor:small-transfer). -/
def prinCharge (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := diagonal fun a => ((prinSpin d a : ℝ) : ℂ)

lemma prinCharge_hermitian : (prinCharge d)ᴴ = prinCharge d := by
  unfold prinCharge
  rw [diagonal_conjTranspose]
  congr 1

lemma prinCharge_trace : trace (prinCharge d) = 0 := by
  unfold prinCharge
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum]
  have e : ∑ a : Fin d, prinSpin d (Fin.revPerm a) = ∑ a : Fin d, prinSpin d a :=
    Equiv.sum_comp Fin.revPerm _
  simp only [Fin.revPerm_apply, prinSpin_rev, Finset.sum_neg_distrib] at e
  have h : ∑ a : Fin d, prinSpin d a = 0 := by linarith
  rw [h, Complex.ofReal_zero]

lemma prinCharge_ne_zero (hd : 2 ≤ d) : prinCharge d ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  rw [prinCharge, diagonal_apply_eq, Matrix.zero_apply] at h1
  have h2 : prinSpin d 0 = 0 := by exact_mod_cast h1
  unfold prinSpin at h2
  have h3 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp at h2
  linarith

/-- The transfer `J(t)` of the principal charge on the infinite chain. -/
def principalTransferLaw (hd : 2 ≤ d) (t : ℝ) (ht : 0 ≤ t) : ProbabilityMeasure ℝ :=
  transferLaw (prinCharge_hermitian (d := d)) (prinCharge_ne_zero hd) prinCharge_trace t ht

/-! ### Finite volume -/

/-- The left half `[-N+1, 0]` of the interval `[-N+1, N]`. -/
def leftHalf (N : ℕ) : Finset (Fin (2 * N)) := Finset.univ.filter fun i => i.val < N

lemma colSum_prin (N : ℕ) : colSum (prinSpin d) (leftW N) = prinZ (leftHalf N) := by
  funext σ
  unfold colSum prinZ leftHalf leftW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The open-chain evolution is `SU(d)`-invariant. -/
lemma suInvariant_spinUnitary (L : ℕ) (s : ℝ) : SUInvariant (spinUnitary d L s) := by
  intro g hg _
  have h := conj_tp_spinUnitary hg L s
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  have h2 : (tp gᴴ : Matrix (Cfg d L) (Cfg d L) ℂ) * tp g = 1 := by rw [tp_mul, hg', tp_one]
  calc tp g * spinUnitary d L s = tp g * spinUnitary d L s * (tp gᴴ * tp g) := by
        rw [h2, mul_one]
    _ = tp g * spinUnitary d L s * tp gᴴ * tp g := by simp only [Matrix.mul_assoc]
    _ = spinUnitary d L s * tp g := by rw [h]

lemma spinUnitary_isometry (L : ℕ) (s : ℝ) :
    (spinUnitary d L s)ᴴ * spinUnitary d L s = 1 :=
  Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary s)

/-- The finite-volume transfer of the principal charge in the colour basis. -/
theorem finiteTransferLaw_prin (N : ℕ) (t : ℝ) :
    finiteTransferLaw (prinCharge_hermitian (d := d)) N t =
      twoLaw (spinUnitary d (2 * N) (-t)) (prinZ (leftHalf N)) := by
  rw [finiteTransferLaw_colour (G := 1) prinCharge_hermitian
    (by rw [conjTranspose_one, mul_one]) (μ := prinSpin d)
    (by rw [conjTranspose_one, mul_one, one_mul]; rfl), colSum_prin]

/-- The finite-volume transfer `J_Λ(t)` of the principal charge, `Λ = [-N+1, N]`, has the ladder
property: its law is a mixture of uniform laws on `{-j, …, j}`. -/
theorem finiteTransfer_ladder (N : ℕ) (t : ℝ) :
    LadderLaw (spinUnitary d (2 * N) (-t)) (prinZ (leftHalf N)) ((d - 1) * (leftHalf N).card) :=
  ladderLaw_principal (suInvariant_spinUnitary _ _) _

/-- cor:small-transfer in finite volume. -/
theorem finite_small_transfer (N : ℕ) (t : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    2 / 3 * min 1 (m / Real.sqrt (3 *
        (∫ x, x ^ 2 ∂finiteTransferLaw (prinCharge_hermitian (d := d)) N t + 1 / 12))) ≤
      (finiteTransferLaw (prinCharge_hermitian (d := d)) N t).real {x : ℝ | |x| ≤ m + 1 / 2} := by
  rw [finiteTransferLaw_prin]
  exact (finiteTransfer_ladder N t).window (spinUnitary_isometry _ _) hm

theorem finite_zero_transfer (N : ℕ) (t : ℝ) :
    2 / 9 * min 1 (1 / Real.sqrt (3 *
        (∫ x, x ^ 2 ∂finiteTransferLaw (prinCharge_hermitian (d := d)) N t + 1 / 12))) ≤
      (finiteTransferLaw (prinCharge_hermitian (d := d)) N t).real {0} := by
  rw [finiteTransferLaw_prin]
  exact (finiteTransfer_ladder N t).zero (spinUnitary_isometry _ _)

/-! ### The infinite chain -/

/-- Lower bounds for the probabilities of a closed set pass to weak limits. -/
lemma closed_limit {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs atTop (𝓝 μ)) {F : Set ℝ} (hF : IsClosed F) {b : ℕ → ℝ} {b₀ : ℝ}
    (hb : Tendsto b atTop (𝓝 b₀)) (hle : ∀ N, b N ≤ (μs N : Measure ℝ).real F) :
    b₀ ≤ (μ : Measure ℝ).real F := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  have h2 : Tendsto (fun N => ENNReal.ofReal (b N)) atTop (𝓝 (ENNReal.ofReal b₀)) :=
    (ENNReal.continuous_ofReal.tendsto b₀).comp hb
  have h3 : limsup (fun N => ENNReal.ofReal (b N)) atTop ≤
      limsup (fun N => (μs N : Measure ℝ) F) atTop :=
    limsup_le_limsup (Eventually.of_forall fun N => ENNReal.ofReal_le_of_le_toReal (hle N))
  rw [h2.limsup_eq] at h3
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h3.trans h1)

lemma tendsto_bound {M : ℕ → ℝ} {M₀ : ℝ} (hM : Tendsto M atTop (𝓝 M₀)) (hM₀ : 0 ≤ M₀)
    (c m : ℝ) :
    Tendsto (fun N => c * min 1 (m / Real.sqrt (3 * (M N + 1 / 12)))) atTop
      (𝓝 (c * min 1 (m / Real.sqrt (3 * (M₀ + 1 / 12))))) := by
  have hne : Real.sqrt (3 * (M₀ + 1 / 12)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  exact ((tendsto_const_nhds (x := (1 : ℝ))).min ((tendsto_const_nhds (x := m)).div
    (((hM.add_const (1 / 12)).const_mul 3).sqrt) hne)).const_mul c

lemma principal_second_tendsto (hd : 2 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => ∫ x, x ^ 2 ∂finiteTransferLaw (prinCharge_hermitian (d := d)) N t) atTop
      (𝓝 (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ))) := by
  obtain ⟨-, hl⟩ := transferLaw_second (prinCharge_hermitian (d := d)) (prinCharge_ne_zero hd)
    prinCharge_trace t ht
  unfold principalTransferLaw
  rw [hl]
  exact finiteTransferLaw_second_limit (prinCharge_hermitian (d := d)) (prinCharge_ne_zero hd)
    prinCharge_trace t

/-- **cor:small-transfer, sharp form.**  For all `t ≥ 0` and `m ≥ 0`,
`P(|J(t)| ≤ m + 1/2) ≥ (2/3) min(1, m / √(3 (E J(t)² + 1/12)))`. -/
theorem small_transfer_sharp (hd : 2 ≤ d) (t : ℝ) (ht : 0 ≤ t) {m : ℝ} (hm : 0 ≤ m) :
    2 / 3 * min 1 (m / Real.sqrt (3 *
        (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) + 1 / 12))) ≤
      (principalTransferLaw hd t ht : Measure ℝ).real {x : ℝ | |x| ≤ m + 1 / 2} :=
  closed_limit (finiteTransfer_tendsto (prinCharge_hermitian (d := d)) (prinCharge_ne_zero hd)
      prinCharge_trace t ht) (isClosed_le continuous_abs continuous_const)
    (tendsto_bound (principal_second_tendsto hd t ht) (integral_nonneg fun x => sq_nonneg x) _ m)
    (fun N => finite_small_transfer N t hm)

/-- For all `t ≥ 0`, `P(J(t) = 0) ≥ (2/9) min(1, 1 / √(3 (E J(t)² + 1/12)))`. -/
theorem zero_transfer_sharp (hd : 2 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    2 / 9 * min 1 (1 / Real.sqrt (3 *
        (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) + 1 / 12))) ≤
      (principalTransferLaw hd t ht : Measure ℝ).real {0} :=
  closed_limit (finiteTransfer_tendsto (prinCharge_hermitian (d := d)) (prinCharge_ne_zero hd)
      prinCharge_trace t ht) isClosed_singleton
    (tendsto_bound (principal_second_tendsto hd t ht) (integral_nonneg fun x => sq_nonneg x) _ 1)
    (fun N => finite_zero_transfer N t)

/-! ### The constants `R_d`, `v_d` -/

/-- `R_d = Σ_{i<j} (j-i)/2` (cor:small-transfer). -/
def Rd (d : ℕ) : ℝ := ∑ i : Fin d, ∑ j : Fin d, if i < j then ((j.val : ℝ) - i.val) / 2 else 0

/-- `v_d = Σ_{i<j} (j-i)²/12` (cor:small-transfer). -/
def vd (d : ℕ) : ℝ := ∑ i : Fin d, ∑ j : Fin d, if i < j then ((j.val : ℝ) - i.val) ^ 2 / 12 else 0

omit [NeZero d] in
lemma le_pair_sum {f : Fin d → Fin d → ℝ} (hf : ∀ i j, 0 ≤ f i j) (a b : Fin d) :
    f a b ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (f := fun j => f a j) (fun j _ => hf a j) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ a))

omit [NeZero d] in
lemma half_le_Rd (hd : 2 ≤ d) : 1 / 2 ≤ Rd d := by
  have h := le_pair_sum (d := d)
    (f := fun i j => if i < j then ((j.val : ℝ) - i.val) / 2 else 0) (fun i j => by
      split_ifs with h
      · have : (i.val : ℝ) ≤ j.val := by exact_mod_cast (Fin.lt_def.1 h).le
        linarith
      · exact le_rfl) ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [if_pos (by rw [Fin.lt_def]; exact Nat.zero_lt_one)] at h
  refine le_trans (le_of_eq ?_) h
  norm_num

omit [NeZero d] in
lemma twelfth_le_vd (hd : 2 ≤ d) : 1 / 12 ≤ vd d := by
  have h := le_pair_sum (d := d)
    (f := fun i j => if i < j then ((j.val : ℝ) - i.val) ^ 2 / 12 else 0) (fun i j => by
      split_ifs with h
      · positivity
      · exact le_rfl) ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [if_pos (by rw [Fin.lt_def]; exact Nat.zero_lt_one)] at h
  refine le_trans (le_of_eq ?_) h
  norm_num

/-- **cor:small-transfer**.  For the permutation chain, `q = diag(q_1, …, q_d)`
with `q_i = (d+1)/2 - i`, and the transfer `J(t)` on the infinite chain: for all `t ≥ 0` and
`m ≥ 0`, `P(|J(t)| ≤ m + R_d) ≥ (2/3) min(1, m / √(3 (E J(t)² + v_d)))`. -/
theorem small_transfer (hd : 2 ≤ d) (t : ℝ) (ht : 0 ≤ t) {m : ℝ} (hm : 0 ≤ m) :
    2 / 3 * min 1 (m / Real.sqrt (3 *
        (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) + vd d))) ≤
      (principalTransferLaw hd t ht : Measure ℝ).real {x : ℝ | |x| ≤ m + Rd d} := by
  have hM : 0 ≤ ∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) :=
    integral_nonneg fun x => sq_nonneg x
  have hR := half_le_Rd hd
  have hv := twelfth_le_vd hd
  have h1 : Real.sqrt (3 * (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) + 1 / 12)) ≤
      Real.sqrt (3 * (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) + vd d)) :=
    Real.sqrt_le_sqrt (by linarith)
  have h0 : 0 < Real.sqrt (3 * (∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) + 1 / 12)) :=
    Real.sqrt_pos.2 (by linarith)
  have h2 : (principalTransferLaw hd t ht : Measure ℝ).real {x : ℝ | |x| ≤ m + 1 / 2} ≤
      (principalTransferLaw hd t ht : Measure ℝ).real {x : ℝ | |x| ≤ m + Rd d} :=
    measureReal_mono fun x hx => by
      rw [Set.mem_setOf_eq] at hx ⊢
      linarith
  refine le_trans ?_ ((small_transfer_sharp hd t ht hm).trans h2)
  exact mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (div_le_div_of_nonneg_left hm h0 h1)) (by norm_num)

/-! ### Consequences -/

/-- **cor:small-transfer, consequences**.  There are `C, t₀`, depending on `d`,
such that for `t ≥ t₀`: `P(|J(t)| ≤ K t^{1/3}) ≥ C⁻¹ min(1, K e^{-CΦ(log t)})` for all `K ≥ 1`,
`P(|J(t)| ≤ R_d + 1) ≥ C⁻¹ t^{-1/3} e^{-CΦ(log t)}` and
`P(J(t) = 0) ≥ C⁻¹ t^{-1/3} e^{-CΦ(log t)}`.  The last bound is stated in the manuscript for
`d = 2`; it holds for every `d ≥ 2`. -/
theorem small_transfer_scaling (hd : 2 ≤ d) :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 ≤ t), t₀ ≤ t →
      (∀ K : ℝ, 1 ≤ K → 1 / C * min 1 (K * Real.exp (-C * Phi (Real.log t))) ≤
        (principalTransferLaw hd t ht : Measure ℝ).real {x : ℝ | |x| ≤ K * t ^ ((1 : ℝ) / 3)}) ∧
      1 / C * t ^ (-(1 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤
        (principalTransferLaw hd t ht : Measure ℝ).real {x : ℝ | |x| ≤ Rd d + 1} ∧
      1 / C * t ^ (-(1 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤
        (principalTransferLaw hd t ht : Measure ℝ).real {0} := by
  obtain ⟨C, c, t₀, hC, -, hmain, -⟩ := transfer_moments (prinCharge_hermitian (d := d))
    (prinCharge_ne_zero hd) prinCharge_trace
  set D := Real.sqrt (3 * C + 1) with hD
  have hD2 : D ^ 2 = 3 * C + 1 := Real.sq_sqrt (by linarith)
  have hD1 : 1 ≤ D := by
    rw [hD, Real.one_le_sqrt]
    linarith
  have hD0 : 0 < D := by linarith
  refine ⟨max C (5 * D), max t₀ 1, lt_of_lt_of_le hC (le_max_left _ _), fun t ht htt => ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans htt
  have ht0 : 0 < t := by linarith
  set C' := max C (5 * D) with hC'
  have hC'C : C ≤ C' := le_max_left _ _
  have hC'D : 5 * D ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  obtain ⟨-, hp⟩ := hmain t ht ((le_max_left _ _).trans htt)
  obtain ⟨-, hup⟩ := hp 2 (by norm_num) (by norm_num)
  simp only [abs_rpow_two] at hup
  change ∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) ≤ _ at hup
  set M := ∫ x, x ^ 2 ∂(principalTransferLaw hd t ht : Measure ℝ) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun x => sq_nonneg x
  set s := t ^ ((1 : ℝ) / 3) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow ht1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs2 : t ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hΦ : 0 ≤ Phi (Real.log t) := Phi_nonneg _
  set E := Real.exp (C * Phi (Real.log t)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hC.le hΦ)
  have hE0 : 0 < E := by linarith
  have hexp : Real.exp (-C' * Phi (Real.log t)) ≤ 1 / E := by
    rw [hE, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [hs2] at hup
  set x₀ := Real.sqrt (3 * (M + 1 / 12)) with hx₀
  have hx₀0 : 0 < x₀ := Real.sqrt_pos.2 (by linarith)
  have hx₀le : x₀ ≤ D * s * E := by
    have hE2 : E ≤ E ^ 2 := by nlinarith
    have h1 : s ^ 2 * E ≤ s ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_left hE2 (sq_nonneg s)
    have h2 : 1 ≤ s ^ 2 * E ^ 2 := by nlinarith [one_le_pow₀ hs1 (n := 2), one_le_pow₀ hE1 (n := 2)]
    have h3 : 3 * (M + 1 / 12) ≤ (D * s * E) ^ 2 := by
      rw [mul_pow, mul_pow, hD2]
      nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]
    rw [hx₀, ← Real.sqrt_sq (by positivity : 0 ≤ D * s * E)]
    exact Real.sqrt_le_sqrt h3
  have hinv : 1 / C' ≤ 1 / (5 * D) := one_div_le_one_div_of_le (by positivity) hC'D
  have hzero : 1 / C' * t ^ (-(1 : ℝ) / 3) * Real.exp (-C' * Phi (Real.log t)) ≤
      (principalTransferLaw hd t ht : Measure ℝ).real {0} := by
    refine le_trans ?_ (zero_transfer_sharp hd t ht)
    have h1 : 1 / (D * s * E) ≤ min 1 (1 / x₀) := by
      refine le_min ?_ (one_div_le_one_div_of_le hx₀0 hx₀le)
      rw [div_le_one (by positivity)]
      nlinarith [mul_le_mul hD1 hs1 zero_le_one hD0.le]
    have h2 : t ^ (-(1 : ℝ) / 3) = 1 / s := by
      rw [hs, neg_div, Real.rpow_neg ht0.le, ← one_div]
    rw [h2]
    calc 1 / C' * (1 / s) * Real.exp (-C' * Phi (Real.log t))
        ≤ 1 / (5 * D) * (1 / s) * (1 / E) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv (by positivity)) hexp (Real.exp_pos _).le
            (by positivity)
      _ ≤ 2 / 9 * (1 / (D * s * E)) := by
          rw [show 1 / (5 * D) * (1 / s) * (1 / E) = 1 / 5 * (1 / (D * s * E)) by field_simp]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 2 / 9 * min 1 (1 / x₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
  refine ⟨fun K hK => ?_, ?_, hzero⟩
  · have hKs : 1 ≤ K * s := by nlinarith
    have hm : 0 ≤ K * s - 1 / 2 := by linarith
    have hsharp := small_transfer_sharp hd t ht hm
    rw [show K * s - 1 / 2 + 1 / 2 = K * s by ring] at hsharp
    refine le_trans ?_ hsharp
    change _ ≤ 2 / 3 * min 1 ((K * s - 1 / 2) / x₀)
    have hK0 : 0 < K := by linarith
    have h1 : K / E / (2 * D) ≤ (K * s - 1 / 2) / x₀ := by
      rw [show K / E / (2 * D) = K * s / 2 / (D * s * E) by field_simp]
      exact div_le_div₀ hm (by linarith) hx₀0 hx₀le
    have h2 : min 1 (K / E) / (2 * D) ≤ min 1 ((K * s - 1 / 2) / x₀) := by
      refine le_min ?_ ((div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans h1)
      rw [div_le_one (by positivity)]
      exact (min_le_left _ _).trans (by linarith)
    have h3 : min 1 (K * Real.exp (-C' * Phi (Real.log t))) ≤ min 1 (K / E) := by
      refine min_le_min le_rfl ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hexp hK0.le
    have h4 : 0 ≤ min 1 (K / E) := le_min zero_le_one (by positivity)
    calc 1 / C' * min 1 (K * Real.exp (-C' * Phi (Real.log t)))
        ≤ 1 / (5 * D) * min 1 (K / E) :=
          mul_le_mul hinv h3 (le_min zero_le_one (by positivity)) (by positivity)
      _ ≤ 2 / 3 * (min 1 (K / E) / (2 * D)) := by
          rw [show 2 / 3 * (min 1 (K / E) / (2 * D)) = 1 / (3 * D) * min 1 (K / E) by field_simp]
          exact mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by positivity) (by linarith)) h4
      _ ≤ 2 / 3 * min 1 ((K * s - 1 / 2) / x₀) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  · refine hzero.trans (measureReal_mono fun x hx => ?_)
    rw [Set.mem_singleton_iff] at hx
    rw [Set.mem_setOf_eq, hx, abs_zero]
    linarith [half_le_Rd hd]

end Kpz.Experiment
