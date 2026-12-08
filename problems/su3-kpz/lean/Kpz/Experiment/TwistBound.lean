import Kpz.Experiment.CountingMoments
import Kpz.Experiment.ChargeLawExp
import Mathlib.Analysis.ODE.Gronwall

/-!
# Complex counting fields and exponential moments of the finite transfer

lem:twomeas-limit (i) for the permutation chain, for complex `λ`.  In the notation of
this file `z = iλ`, so `|Im λ| = |Re z|`.

* `chargeLaw_cexp` (in `Kpz/Experiment/ChargeLawExp.lean`): `E e^{zJ} = τ(e^{zQ} V^* e^{-zQ} V)`
  for every `z ∈ ℂ`;
* `prefix_twistC`: `e^{zQ_L} H e^{-zQ_L} = H + Δ`, with `Δ` supported on the cut bond;
* `norm_twistC_sub_le`: `‖Δ‖ ≤ 2|z|‖q‖ e^{2|Re z|‖q‖}`;
* `norm_exp_perturb`: `‖e^{t(A₀+B)}‖ ≤ e^{t‖B‖}` when `A₀` generates a unitary group (Grönwall);
* `finiteTransferLaw_cexp_le`, `finiteTransferLaw_exp_le`: the resulting bounds on
  `E e^{zJ_Λ(t)}`, uniform in the volume.
-/
noncomputable section
open Matrix Finset NormedSpace MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e^{zQ}` for a complex parameter. -/
def rotC (Q : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ := exp (z • Q)

lemma rotC_add (Q : Matrix ι ι ℂ) (z w : ℂ) : rotC Q (z + w) = rotC Q z * rotC Q w := by
  unfold rotC; rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

lemma rotC_zero (Q : Matrix ι ι ℂ) : rotC Q 0 = 1 := by
  unfold rotC; rw [zero_smul, NormedSpace.exp_zero]

lemma rotC_inv (Q : Matrix ι ι ℂ) (z : ℂ) : rotC Q z * rotC Q (-z) = 1 := by
  rw [← rotC_add, add_neg_cancel, rotC_zero]

lemma rotC_inv' (Q : Matrix ι ι ℂ) (z : ℂ) : rotC Q (-z) * rotC Q z = 1 := by
  rw [← rotC_add, neg_add_cancel, rotC_zero]

lemma rotC_sum {B Q : Matrix ι ι ℂ} (hc : Commute B Q) (z : ℂ) :
    rotC (B + Q) z = rotC B z * rotC Q z := by
  unfold rotC; rw [smul_add]; exact Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)

lemma rotC_commute {Q A : Matrix ι ι ℂ} (h : Commute Q A) (z : ℂ) : Commute (rotC Q z) A :=
  (h.smul_left _).exp_left

/-- Conjugation by `e^{zQ}`. -/
def twistC (Q : Matrix ι ι ℂ) (z : ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  rotC Q z * A * rotC Q (-z)

lemma twistC_fixed {Q A : Matrix ι ι ℂ} (h : Commute Q A) (z : ℂ) : twistC Q z A = A := by
  rw [twistC, (rotC_commute h z).eq, Matrix.mul_assoc, rotC_inv, Matrix.mul_one]

lemma twistC_add (Q : Matrix ι ι ℂ) (z : ℂ) (A B : Matrix ι ι ℂ) :
    twistC Q z (A + B) = twistC Q z A + twistC Q z B := by
  simp [twistC, Matrix.mul_add, Matrix.add_mul]

lemma twistC_smul (Q : Matrix ι ι ℂ) (z c : ℂ) (A : Matrix ι ι ℂ) :
    twistC Q z (c • A) = c • twistC Q z A := by
  simp [twistC]

lemma twistC_addCharge {B Q : Matrix ι ι ℂ} (hc : Commute B Q) (z : ℂ) (P : Matrix ι ι ℂ) :
    twistC (B + Q) z P = twistC Q z (twistC B z P) := by
  unfold twistC
  rw [rotC_sum hc (-z), show rotC (B + Q) z = rotC Q z * rotC B z by
    rw [add_comm B Q, rotC_sum hc.symm]]
  simp only [Matrix.mul_assoc]

lemma twistC_exp (Q A : Matrix ι ι ℂ) (z : ℂ) : twistC Q z (exp A) = exp (twistC Q z A) := by
  let g : (Matrix ι ι ℂ)ˣ := ⟨rotC Q z, rotC Q (-z), rotC_inv Q z, rotC_inv' Q z⟩
  exact (Matrix.exp_units_conj g A).symm

/-- A bounded perturbation of the generator of a unitary group changes the norm of the group by
at most `e^{t‖B‖}` (Grönwall). -/
theorem norm_exp_perturb [Nonempty ι] {A₀ B : Matrix ι ι ℂ}
    (hU : ∀ s : ℝ, exp (s • A₀) ∈ unitary (Matrix ι ι ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • (A₀ + B))‖ ≤ Real.exp (t * ‖B‖) := by
  let E := fun s : ℝ => exp (s • (A₀ + B))
  let V := fun s : ℝ => exp (s • A₀)
  let W := fun s : ℝ => E s * V (-s)
  have hE (s : ℝ) : HasDerivAt E (E s * (A₀ + B)) s := hasDerivAt_exp_smul_const _ s
  have hV (s : ℝ) : HasDerivAt (fun u => V (-u)) (-(A₀ * V (-s))) s := by
    have h : HasDerivAt V (A₀ * V (-s)) (-s) := hasDerivAt_exp_smul_const' _ (-s)
    apply (h.scomp s (hasDerivAt_neg' s)).congr_deriv; exact neg_one_smul ℝ _
  have hW (s : ℝ) : HasDerivAt W (E s * B * V (-s)) s := by
    apply ((hE s).mul (hV s)).congr_deriv
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hVV (s : ℝ) : V (-s) * V s = 1 := by
    change exp ((-s) • A₀) * exp (s • A₀) = 1
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A₀).smul_left _).smul_right _), ← add_smul,
      neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hnorm (s : ℝ) : ‖E s‖ = ‖W s‖ := by
    change _ = ‖E s * V (-s)‖
    rw [CStarRing.norm_mul_mem_unitary _ (hU (-s))]
  have hbound (s : ℝ) : ‖E s * B * V (-s)‖ ≤ ‖B‖ * ‖W s‖ + 0 := by
    rw [CStarRing.norm_mul_mem_unitary _ (hU (-s)), add_zero, ← hnorm, mul_comm]
    exact norm_mul_le _ _
  have h0 : ‖W 0‖ ≤ 1 := by
    simp only [W, E, V, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
    exact CStarRing.norm_one.le
  have hcont : ContinuousOn W (Icc 0 t) := fun s _ => (hW s).continuousAt.continuousWithinAt
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s _ => (hW s).hasDerivWithinAt) h0 (fun s _ => hbound s) t (right_mem_Icc.mpr ht)
  rw [gronwallBound_ε0, one_mul, sub_zero, mul_comm] at hg
  exact (hnorm t).le.trans hg

/-- `‖e^{sX}‖ ≤ e^{s‖X‖}` for `s ≥ 0`. -/
theorem norm_exp_smul_le [Nonempty ι] (X : Matrix ι ι ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • X)‖ ≤ Real.exp (s * ‖X‖) := by
  have h := norm_exp_perturb (A₀ := (0 : Matrix ι ι ℂ)) (B := X)
    (fun s => by simp [NormedSpace.exp_zero]) hs
  rwa [zero_add] at h

lemma norm_exp_le [Nonempty ι] (X : Matrix ι ι ℂ) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  have h := norm_exp_smul_le X (s := (1 : ℝ)) zero_le_one
  rwa [one_smul, one_mul] at h

/-- For a Hermitian `G`, `‖e^{zG}‖ ≤ e^{|Re z|‖G‖}`. -/
theorem norm_rotC_le [Nonempty ι] {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (z : ℂ) :
    ‖rotC G z‖ ≤ Real.exp (|z.re| * ‖G‖) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hu : rotC G ((z.im : ℂ) * Complex.I) ∈ unitary (Matrix ι ι ℂ) := by
    change chargeRotation G z.im ∈ _
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, rotation_adjoint hG, rotation_inverse]
    exact ⟨by simpa using rotation_inverse G (-z.im), rfl⟩
  have hr : ‖rotC G (z.re : ℂ)‖ ≤ Real.exp (|z.re| * ‖G‖) := by
    unfold rotC
    apply (norm_exp_le _).trans
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  conv_lhs => rw [hz]
  rw [rotC_add, CStarRing.norm_mul_mem_unitary _ hu]
  exact hr

/-- **lem:twomeas-limit (i), bound on `Δ_λ`**: for Hermitian `G` and `‖P‖ ≤ 1`,
`‖e^{zG} P e^{-zG} - P‖ ≤ 2|z|‖G‖ e^{2|Re z|‖G‖}`. -/
theorem norm_twistC_sub_le [Nonempty ι] {G P : Matrix ι ι ℂ} (hG : G.IsHermitian) (hP : ‖P‖ ≤ 1)
    (z : ℂ) : ‖twistC G z P - P‖ ≤ 2 * ‖z‖ * ‖G‖ * Real.exp (2 * |z.re| * ‖G‖) := by
  let A := z • G
  let F := fun s : ℝ => exp (s • A) * P * exp ((-s) • A)
  have hE (s : ℝ) : HasDerivAt (fun u : ℝ => exp (u • A)) (exp (s • A) * A) s :=
    hasDerivAt_exp_smul_const _ s
  have hV (s : ℝ) : HasDerivAt (fun u : ℝ => exp ((-u) • A)) (-(A * exp ((-s) • A))) s := by
    have h : HasDerivAt (fun u : ℝ => exp (u • A)) (A * exp ((-s) • A)) (-s) :=
      hasDerivAt_exp_smul_const' _ (-s)
    apply (h.scomp s (hasDerivAt_neg' s)).congr_deriv; exact neg_one_smul ℝ _
  have hF (s : ℝ) : HasDerivAt F (exp (s • A) * (A * P - P * A) * exp ((-s) • A)) s := by
    apply (((hE s).mul_const P).mul (hV s)).congr_deriv
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hrot (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (σ : ℝ) (hσ : σ = s ∨ σ = -s) :
      ‖exp (σ • A)‖ ≤ Real.exp (|z.re| * ‖G‖) := by
    have he : exp (σ • A) = rotC G ((σ : ℂ) * z) := by
      unfold rotC; rw [mul_smul, Complex.coe_smul]
    rw [he]
    apply (norm_rotC_le hG _).trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hσ1 : |σ| ≤ 1 := by
      rcases hσ with rfl | rfl
      · exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      · rw [abs_neg]; exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ1
  have hcomm : ‖A * P - P * A‖ ≤ 2 * ‖z‖ * ‖G‖ := by
    have hA : ‖A‖ = ‖z‖ * ‖G‖ := norm_smul _ _
    have h₁ : ‖A * P‖ ≤ ‖z‖ * ‖G‖ := by
      calc ‖A * P‖ ≤ ‖A‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ = _ := by rw [mul_one, hA]
    have h₂ : ‖P * A‖ ≤ ‖z‖ * ‖G‖ := by
      calc ‖P * A‖ ≤ ‖P‖ * ‖A‖ := norm_mul_le _ _
        _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
        _ = _ := by rw [one_mul, hA]
    linarith [norm_sub_le (A * P) (P * A)]
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖exp (s • A) * (A * P - P * A) * exp ((-s) • A)‖ ≤
        2 * ‖z‖ * ‖G‖ * Real.exp (2 * |z.re| * ‖G‖) := by
    have e₁ := hrot s hs s (Or.inl rfl)
    have e₂ := hrot s hs (-s) (Or.inr rfl)
    have hexp : Real.exp (2 * |z.re| * ‖G‖) = Real.exp (|z.re| * ‖G‖) * Real.exp (|z.re| * ‖G‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖exp (s • A) * (A * P - P * A) * exp ((-s) • A)‖
        ≤ ‖exp (s • A)‖ * ‖A * P - P * A‖ * ‖exp ((-s) • A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (|z.re| * ‖G‖) * (2 * ‖z‖ * ‖G‖) * Real.exp (|z.re| * ‖G‖) := by
          gcongr
      _ = _ := by rw [hexp]; ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hF s).hasDerivWithinAt) hder (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hF1 : F 1 = twistC G z P := by simp [F, twistC, rotC, A]
  have hF0 : F 0 = P := by simp [F, NormedSpace.exp_zero]
  rw [hF1, hF0] at hmv
  simpa using hmv

lemma abs_entry_le_norm (M : Matrix ι ι ℂ) (x : ι) : ‖M x x‖ ≤ ‖M‖ := by
  let e := EuclideanSpace.single x (1 : ℂ)
  let v := (EuclideanSpace.equiv ι ℂ).symm (M *ᵥ e)
  have h := M.l2_opNorm_mulVec e
  have hn : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  rw [hn, mul_one] at h
  have hv : v x = M x x := by
    change (M *ᵥ Pi.single x 1) x = _; simp
  rw [← hv]
  exact (PiLp.norm_apply_le v x).trans h

/-- The normalized trace is bounded by the operator norm. -/
lemma norm_trace_div_card_le [Nonempty ι] (M : Matrix ι ι ℂ) :
    ‖trace M / (Fintype.card ι : ℂ)‖ ≤ ‖M‖ := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hc, Matrix.trace]
  calc ‖∑ x, M.diag x‖ ≤ ∑ x : ι, ‖M x x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ι, ‖M‖ := Finset.sum_le_sum fun x _ => abs_entry_le_norm M x
    _ = ‖M‖ * Fintype.card ι := by simp [mul_comm]

end General

variable {d : ℕ} [NeZero d]

/-- **lem:twomeas-limit (i)**: the complex counting field changes the open-chain
Hamiltonian only on the cut bond.  The cut is after the first `i+1` sites. -/
theorem prefix_twistC {L i : ℕ} (hi : i + 1 < L) (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    twistC (prefixCharge q L (i + 1)) z (HI d L) - HI d L =
      twistC (loc (⟨i, by omega⟩ : Fin L) q) z (Psw (⟨i, by omega⟩ : Fin L) ⟨i + 1, hi⟩) -
        Psw (⟨i, by omega⟩ : Fin L) ⟨i + 1, hi⟩ := by
  let Q := loc (⟨i, by omega⟩ : Fin L) q
  let P := Psw (d := d) (⟨i, by omega⟩ : Fin L) ⟨i + 1, hi⟩
  let B := prefixCharge q L i
  let A := prefixCharge q L (i + 1)
  have e : A = B + Q := by simp [A, B, Q, prefixCharge, sum_range_succ, show i < L by omega]
  have hBP : Commute B P := prefix_commutes_swap hi q
  have hBQ : Commute B Q := prefix_commutes_loc (by omega) q
  have hcomm : HI d L * A - A * HI d L = P * Q - Q * P := by
    have h := prefix_continuity q i hi
    have he : P * Q = loc (⟨i + 1, hi⟩ : Fin L) q * P :=
      (loc'_mul_Psw (fin_ne_succ' hi) q).symm
    apply (smul_right_injective _ Complex.I_ne_zero)
    rw [he]
    change Complex.I • (_ * prefixCharge q L (i + 1) - _ * _) = _
    rw [h, jcur, Matrix.sub_mul, ← smul_neg]
    congr 1; abel
  have hrest : Commute A (HI d L - P) := by
    show A * _ = _ * A
    have hb := hBP.eq
    rw [e, Matrix.add_mul, Matrix.mul_add] at hcomm ⊢
    simp only [Matrix.mul_sub, Matrix.sub_mul] at *
    linear_combination (norm := abel) -hcomm - hb
  have hs : twistC A z (HI d L) = (HI d L - P) + twistC Q z P := by
    conv_lhs => rw [show HI d L = (HI d L - P) + P by abel]
    rw [twistC_add, twistC_fixed hrest, e, twistC_addCharge hBQ, twistC_fixed hBP]
  change twistC A z (HI d L) - HI d L = twistC Q z P - P
  rw [hs]; abel

omit [NeZero d] in
lemma loc_isHermitian {L : ℕ} (j : Fin L) {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) :
    (loc j q).IsHermitian := by
  unfold Matrix.IsHermitian; rw [conjTranspose_loc, hH]

/-- **lem:twomeas-limit (i)** for the open permutation chain on `2N` sites with the
cut in the middle: `‖e^{zQ_L} e^{itH} e^{-zQ_L}‖ ≤ exp(|t| · 2|z|‖q‖ e^{2|Re z|‖q‖})`. -/
theorem norm_twisted_propagator_le {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (N : ℕ) (z : ℂ) (t : ℝ) :
    ‖exp (z • leftCharge q N) * spinUnitary d (2 * N) t * exp ((-z) • leftCharge q N)‖ ≤
      Real.exp (|t| * (2 * ‖z‖ * ‖q‖ * Real.exp (2 * |z.re| * ‖q‖))) := by
  set K := 2 * ‖z‖ * ‖q‖ * Real.exp (2 * |z.re| * ‖q‖) with hK
  let A := leftCharge q N
  let H := HI d (2 * N)
  let D := twistC A z H - H
  have hD : ‖D‖ ≤ K := by
    cases N with
    | zero =>
      have hA : A = 0 := by simp [A, leftCharge, prefixCharge]
      have : D = 0 := by simp [D, hA, twistC, rotC, NormedSpace.exp_zero]
      rw [this, norm_zero, hK]; positivity
    | succ i =>
      have hi : i + 1 < 2 * (i + 1) := by omega
      have hpre := prefix_twistC hi q z
      change D = _ at hpre
      rw [hpre]
      let G := loc (⟨i, by omega⟩ : Fin (2 * (i + 1))) q
      let P := Psw (d := d) (⟨i, by omega⟩ : Fin (2 * (i + 1))) ⟨i + 1, hi⟩
      have hu : P ∈ unitary _ := by
        rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Psw_conjTranspose (fin_ne_succ' hi),
          show P * P = 1 from swap_mul_swap (siteMU_commutes (fin_ne_succ' hi))]
        exact ⟨rfl, rfl⟩
      have hP : ‖P‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hu).le
      have hg : ‖G‖ ≤ ‖q‖ := norm_loc_op_le _ _
      apply (norm_twistC_sub_le (loc_isHermitian _ hH) hP z).trans
      rw [hK]
      gcongr
  have hconj : exp (z • A) * spinUnitary d (2 * N) t * exp ((-z) • A) =
      exp (t • (Complex.I • (H + D))) := by
    change twistC A z (exp (t • (Complex.I • H))) = _
    rw [twistC_exp]
    congr 1
    have : twistC A z H = H + D := by simp [D]
    calc twistC A z (t • (Complex.I • H)) = twistC A z ((t : ℂ) • (Complex.I • H)) := by
          rw [Complex.coe_smul]
      _ = (t : ℂ) • (Complex.I • twistC A z H) := by rw [twistC_smul, twistC_smul]
      _ = t • (Complex.I • (H + D)) := by rw [Complex.coe_smul, this]
  rw [hconj]
  rcases le_total 0 t with ht | ht
  · have h := norm_exp_perturb (A₀ := Complex.I • H) (B := Complex.I • D)
      (fun s => spinUnitary_mem_unitary (d := d) (L := 2 * N) s) ht
    rw [← smul_add, norm_smul, Complex.norm_I, one_mul] at h
    rw [abs_of_nonneg ht]
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD ht))
  · have hneg : t • (Complex.I • (H + D)) = (-t) • ((-Complex.I) • H + (-Complex.I) • D) := by
      rw [← smul_add]; simp only [neg_smul, smul_neg, neg_neg]
    have hu (s : ℝ) : exp (s • ((-Complex.I) • H)) ∈ unitary (Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ) := by
      have := spinUnitary_mem_unitary (d := d) (L := 2 * N) (-s)
      unfold spinUnitary at this
      simpa only [neg_smul, smul_neg] using this
    have h := norm_exp_perturb (A₀ := (-Complex.I) • H) (B := (-Complex.I) • D) hu (neg_nonneg.mpr ht)
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul] at h
    rw [hneg, abs_of_nonpos ht]
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD (neg_nonneg.mpr ht)))

/-- **lem:twomeas-limit (i)** for the permutation chain on `[1-N,N]`: for every complex
`z = iλ`, `|E e^{zJ_Λ(t)}| ≤ exp(|t| · 2|z|‖q‖ e^{2|Re z|‖q‖})`, uniformly in `N`.  Here `‖q‖` is
the operator norm of the one-site charge and `‖h‖ = ‖P‖ = 1`. -/
theorem finiteTransferLaw_cexp_le {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (N : ℕ) (z : ℂ) (t : ℝ) :
    ‖∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t‖ ≤
      Real.exp (|t| * (2 * ‖z‖ * ‖q‖ * Real.exp (2 * |z.re| * ‖q‖))) := by
  rw [finiteTransferLaw, chargeLaw_cexp, spinUnitary_adjoint, neg_neg]
  apply (norm_trace_div_card_le _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (spinUnitary_mem_unitary (-t))]
  exact norm_twisted_propagator_le hH N z t

/-- Real exponential moments of the finite transfer, uniformly in the volume. -/
theorem finiteTransferLaw_exp_le {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (N : ℕ) (s t : ℝ) :
    ∫ j : ℝ, Real.exp (s * j) ∂finiteTransferLaw hH N t ≤
      Real.exp (|t| * (2 * |s| * ‖q‖ * Real.exp (2 * |s| * ‖q‖))) := by
  have h := finiteTransferLaw_cexp_le hH N (s : ℂ) t
  have he : (∫ j : ℝ, Complex.exp ((s : ℂ) * j) ∂finiteTransferLaw hH N t) =
      ((∫ j : ℝ, Real.exp (s * j) ∂finiteTransferLaw hH N t : ℝ) : ℂ) := by
    rw [show (fun j : ℝ => Complex.exp ((s : ℂ) * j)) = fun j : ℝ => ((Real.exp (s * j) : ℝ) : ℂ) from
      funext fun j => by push_cast; rfl]
    exact integral_ofReal
  rw [he, Complex.norm_real, Complex.norm_real, Complex.ofReal_re] at h
  exact (le_abs_self _).trans h

end Kpz.Experiment
