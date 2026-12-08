import Kpz.Setting.Charge
import Kpz.Singlet.Evolve

/-!
# Open chains and the charge transferred through one bond

For a Hermitian bond `η` conserving a one-site charge `q`, this file compares the open chain on
the interval `Λ_n = [1 - n, n]` (`2n` sites, middle bond `{0, 1}`) with the infinite chain.

* `Bond.emb_evo`: on the frame `[b, b + L)`, the finite-volume dynamics of `ℋ` is the Heisenberg
  evolution `e^{itH} A e^{-itH}` of the open-chain Hamiltonian `H = η.HZ b L`
  (`Kpz.Singlet.evo`).
* `Bond.KΛ_qL`: the charge `Q = Σ_{b ≤ x < b + m} q_x` of the left part of the frame satisfies
  `K_Λ Q = i j_{b+m-1}` (continuity equation; the left end of an open chain is closed).
* `Bond.qL_sub_UΛ`: `Q - τ^Λ_t(Q) = ∫_0^t τ^Λ_u(j_{b+m-1}) du`.
* `Bond.tendsto_UΛ_open`: `τ^{Λ_n}_t → τ_t` strongly as `n → ∞` (lem:U-tau for the boxes
  `Λ_n = [1 - n, n]`, which exhaust `ℤ` by `bond_exhaustion`).
* `Bond.Nt`, `Bond.frameTransfer`: the time-integrated currents `N_t = ∫_0^t τ_u(j_0) du` and
  `A_Λ(t) = ∫_0^t τ^Λ_u(j_0) du`; `Bond.frameTransfer_eq`: `A_n = Q_L - τ^{Λ_n}_t(Q_L)` on
  `Λ_n = [1 - n, n]`; `Bond.tendsto_frameTransfer`: `A_n → N_t`.
* `Bond.tendsto_transfer`: **the transferred charge of the open chains converges**:
  `‖Q_n - τ^{Λ_n}_t(Q_n)‖² → V(t) = ‖N_t‖²` (`V(t)` as in thm:singlet-bond).
* `Bond.frame_total_fixed`: `τ^Λ_t` fixes the total charge of the frame.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Finset Filter Topology MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-- `emb b L` as a continuous linear map on the (finite-dimensional) matrix algebra. -/
def embCLM (b : ℤ) (L : ℕ) : Matrix (Cfg d L) (Cfg d L) ℂ →L[ℂ] Hs d :=
  LinearMap.toContinuousLinearMap
    { toFun := emb b L
      map_add' := fun M N => emb_add b M N
      map_smul' := fun c M => emb_smul b c M }

lemma embCLM_apply (b : ℤ) (L : ℕ) (M : Matrix (Cfg d L) (Cfg d L) ℂ) :
    embCLM b L M = emb b L M := rfl

/-- The charge `Σ_{b ≤ x < b + m} q_x`. -/
def qL (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (m : ℕ) : Hs d :=
  ∑ i ∈ Finset.range m, qv q (b + i)

lemma qL_mem_Loc (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (m : ℕ) : qL q b m ∈ Loc d :=
  Submodule.sum_mem _ fun i _ => mem_Loc_of_mem (qv_mem (q := q) (b + i))

/-- The charge on the site `i` of the frame `[b, b+L)` is the charge density `q_{b+i}`. -/
lemma emb_loc (b : ℤ) {L : ℕ} (i : Fin L) (X : Matrix (Fin d) (Fin d) ℂ) :
    emb b L (loc i X) = qv X (b + ((i : ℕ) : ℤ)) := by
  have hi := i.isLt
  rw [← padL_loc (r := 1) (o := i) (by omega) b 0 i (by simp) X, emb_padL (by omega)]
  rfl

/-- The total charge of the frame `[b, b+L)` is `Σ_{b ≤ x < b+L} q_x`. -/
lemma emb_total (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) :
    emb b L (∑ i : Fin L, loc i q) = qL q b L := by
  rw [emb_sum]
  simp_rw [emb_loc]
  rw [Fin.sum_univ_eq_sum_range (fun i => qv q (b + (i : ℤ))) L]
  rfl

/-- The total charge of `Λ_n = [1 - n, n]` is `Q_L + Q_R`. -/
lemma qL_total (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    qL q (1 - n) (2 * n) = qL q (1 - n) n + qL q 1 n := by
  unfold qL
  rw [two_mul, Finset.sum_range_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [show (1 - (n : ℤ)) + ((n + i : ℕ) : ℤ) = 1 + (i : ℤ) by push_cast; ring]

/-- The boxes `Λ_n = [1 - n, n]` exhaust `ℤ`: eventually they contain `[-M, M + 1]`. -/
theorem bond_exhaustion (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 - (n : ℤ) ≤ -(M : ℤ) ∧ (M : ℤ) + 1 ≤ (1 - (n : ℤ)) + ((2 * n : ℕ) : ℤ) := by
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  push_cast
  omega

namespace Bond

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### The finite-volume dynamics is the Heisenberg evolution -/

/-- **`τ^Λ_t(A) = e^{itH_Λ} A e^{-itH_Λ}`** for operators `A` on the frame `Λ = [b, b+L)`. -/
theorem emb_evo (b : ℤ) (L : ℕ) (A : Matrix (Cfg d L) (Cfg d L) ℂ) (t : ℝ) :
    emb b L (Kpz.Singlet.evo (η.HZ b L) t A) = η.UΛ b L t (emb b L A) := by
  set H := η.HZ b L
  set D : ℝ → Hs d := fun s => emb b L (Kpz.Singlet.evo H s A) - η.UΛ b L s (emb b L A)
    with hD
  have hA0 : emb b L A ∈ Loc d := emb_mem_Loc b L A
  have hder : ∀ s, HasDerivAt D (Complex.I • η.KΛ b L (D s)) s := by
    intro s
    have hf := ((embCLM (d := d) b L).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (Kpz.Singlet.hasDerivAt_evo H A s)
    have hg := η.hasDerivAt_UΛ b L hA0 1 s
    simp only [one_mul, Complex.ofReal_one] at hg
    have hf2 : HasDerivAt (fun s => emb b L (Kpz.Singlet.evo H s A))
        (Complex.I • η.KΛ b L (emb b L (Kpz.Singlet.evo H s A))) s := by
      refine hf.congr_deriv ?_
      show emb b L (Kpz.Singlet.evo H s (Complex.I • (H * A - A * H))) = _
      rw [Kpz.Singlet.evo_commutator, η.KΛ_emb, emb_smul]
    have h2 := hf2.sub hg
    rw [← smul_sub, ← map_sub] at h2
    exact h2
  have hzero : ∀ s, HasDerivAt (fun s => ‖D s‖ ^ 2) 0 s := by
    intro s
    have h := hasDerivAt_norm_sq_complex (hder s)
    have hre : (⟪D s, Complex.I • η.KΛ b L (D s)⟫_ℂ).re = 0 := by
      have hr : conj ⟪D s, η.KΛ b L (D s)⟫_ℂ = ⟪D s, η.KΛ b L (D s)⟫_ℂ := by
        rw [inner_conj_symm, η.KΛ_symm]
      have him : (⟪D s, η.KΛ b L (D s)⟫_ℂ).im = 0 := by
        have := congrArg Complex.im hr
        rw [Complex.conj_im] at this; linarith
      rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, him]; ring
    rw [hre, mul_zero] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) t 0
  have h0 : D 0 = 0 := by
    simp only [hD, Kpz.Singlet.evo, Kpz.Singlet.expI_zero, neg_zero, Matrix.one_mul,
      Matrix.mul_one, η.UΛ_zero, sub_self]
  rw [h0, norm_zero] at hc
  have h3 : ‖D t‖ = 0 := by
    have : ‖D t‖ ^ 2 = 0 := by rw [hc]; norm_num
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-! ### The charge of the left part of an open chain -/

/-- At the left end of an open chain only the bond to the right acts: `K_Λ q_b = i j_b`. -/
lemma KΛ_qv_left (hc : η.Conserves q) (b : ℤ) {L : ℕ} (hL : 2 ≤ L) :
    η.KΛ b L (qv q b) = Complex.I • η.jv q b := by
  have hv1 : qv q b ∈ HL (Iv b 1) := qv_mem b
  have hv2 : qv q b ∈ HL (Iv b 2) := HL_mono (fun x hx => by
    simp only [Iv, Set.mem_setOf_eq] at hx ⊢; push_cast at hx ⊢; omega) hv1
  rw [KΛ_apply, Finset.sum_eq_single b]
  · rw [η.Kb_frame hv2 le_rfl (by push_cast; omega) (by constructor <;> omega)]
    unfold Kb bondF
    rw [dif_pos (by constructor <;> omega), sub_self, Int.toNat_zero, padL_apply, Nat.cast_zero,
      add_zero,
      toMat_emb, toMat_qv (le_refl b) (by push_cast; omega)]
    have e0 : (⟨(b - b).toNat, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
    rw [e0]
    have hcomm : η.h * loc 0 q - loc 0 q * η.h = -(η.h * loc 1 q - loc 1 q * η.h) := by
      have := hc; unfold Conserves at this
      rw [Matrix.mul_add, Matrix.add_mul] at this
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (loc 1 q * η.h)]
      exact this
    unfold jv jcur2
    rw [← emb_smul, smul_smul, Complex.I_mul_I, neg_one_smul, hcomm]
  · intro X _ hX
    refine η.Kb_eq_zero hv1 b L ?_ ?_
    · simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
    · simp only [Iv, Set.mem_setOf_eq]; push_cast
      simp only [Finset.mem_Ico] at *
      omega
  · intro h; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) h

/-- In the bulk of the frame, `K_Λ q_x = K q_x = i (j_x - j_{x-1})`. -/
lemma KΛ_qv_bulk (hc : η.Conserves q) {b x : ℤ} {L : ℕ} (h1 : b + 1 ≤ x) (h2 : x + 2 ≤ b + L) :
    η.KΛ b L (qv q x) = Complex.I • (η.jv q x - η.jv q (x - 1)) := by
  rw [← η.Kfun_eq (qv_mem x) (by omega) (by push_cast; omega), η.Kfun_qv hc]

/-- **The continuity equation of the open chain**: `K_Λ Σ_{b ≤ x < b+m} q_x = i j_{b+m-1}`. -/
theorem KΛ_qL (hc : η.Conserves q) (b : ℤ) {L : ℕ} :
    ∀ m : ℕ, 1 ≤ m → m + 1 ≤ L → η.KΛ b L (qL q b m) = Complex.I • η.jv q (b + m - 1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hmL
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [qL, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
      rw [η.KΛ_qv_left hc b (by omega)]
      congr 2; omega
    · have e : qL q b (m + 1) = qL q b m + qv q (b + m) := by
        unfold qL; rw [Finset.sum_range_succ]
      rw [e, map_add, ih hpos (by omega), η.KΛ_qv_bulk hc (by omega) (by omega),
        ← smul_add]
      congr 1
      rw [show b + ((m + 1 : ℕ) : ℤ) - 1 = b + m by omega]
      abel

/-- **`Q - τ^Λ_t(Q) = ∫_0^t τ^Λ_u(j_{b+m-1}) du`** for the charge `Q` of the left part of the
frame (`1 ≤ m < L`). -/
theorem qL_sub_UΛ (hc : η.Conserves q) (b : ℤ) {L m : ℕ} (hm : 1 ≤ m) (hmL : m + 1 ≤ L)
    (t : ℝ) :
    qL q b m - η.UΛ b L t (qL q b m)
      = ∫ u in (0 : ℝ)..t, η.UΛ b L u (η.jv q (b + m - 1)) := by
  have hder : ∀ s, HasDerivAt (fun s => η.UΛ b L s (qL q b m))
      (-(η.UΛ b L s (η.jv q (b + m - 1)))) s := by
    intro s
    have h := η.hasDerivAt_UΛ b L (qL_mem_Loc q b m) 1 s
    simp only [one_mul, Complex.ofReal_one] at h
    rw [η.UΛ_KΛ, η.KΛ_qL hc b m hm hmL, map_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul] at h
    exact h
  have hint : IntervalIntegrable (fun s => -(η.UΛ b L s (η.jv q (b + m - 1)))) volume 0 t :=
    ((η.analytic_KΛloc b L).continuous_U _).neg.intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) hint
  rw [intervalIntegral.integral_neg, η.UΛ_zero] at hftc
  rw [← neg_sub, ← hftc, neg_neg]

/-! ### The boxes `[1 - n, n]` -/

/-- **lem:U-tau for the boxes `Λ_n = [1 - n, n]`**: the dynamics of the open chains converge
strongly to `U_t`. -/
theorem tendsto_UΛ_open (t : ℝ) (v : Hs d) :
    Tendsto (fun n : ℕ => η.UΛ (1 - (n : ℤ)) (2 * n) t v) atTop (𝓝 (η.U t v)) :=
  η.tendsto_UΛ_of_frames bond_exhaustion t v

variable (q) in
/-- `N_t = ∫_0^t τ_u(j_0) du`, the current through the bond `{0, 1}` integrated over time. -/
def Nt (t : ℝ) : Hs d := ∫ u in (0 : ℝ)..t, η.U u (η.jv q 0)

variable (q) in
/-- `V(t) = ‖∫_0^t τ_u(j_0) du‖²`, the variance of the charge transferred through one bond
(defined before thm:singlet-bond). -/
def Vt (t : ℝ) : ℝ := ‖∫ u in (0 : ℝ)..t, η.U u (η.jv q 0)‖ ^ 2

lemma Vt_eq_norm_Nt (t : ℝ) : η.Vt q t = ‖η.Nt q t‖ ^ 2 := rfl

variable (q) in
/-- `A_Λ(t) = ∫_0^t τ^Λ_u(j_0) du`, the current through the bond `{0, 1}` integrated over time
with the dynamics of the frame `Λ = [b, b + L)`. -/
def frameTransfer (b : ℤ) (L : ℕ) (t : ℝ) : Hs d :=
  ∫ u in (0 : ℝ)..t, η.UΛ b L u (η.jv q 0)

/-- `A_n = Q_L - τ^{Λ_n}_t(Q_L)` for `Λ_n = [1 - n, n]` and `Q_L = Σ_{1-n ≤ x ≤ 0} q_x`. -/
theorem frameTransfer_eq (hc : η.Conserves q) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    η.frameTransfer q (1 - n) (2 * n) t
      = qL q (1 - n) n - η.UΛ (1 - n) (2 * n) t (qL q (1 - n) n) := by
  rw [η.qL_sub_UΛ hc (1 - (n : ℤ)) (L := 2 * n) (m := n) hn (by omega) t]
  unfold frameTransfer
  rw [show (1 - (n : ℤ)) + (n : ℤ) - 1 = 0 by ring]

/-- `N_t` is the limit of the time-integrated currents `A_n` of the boxes `Λ_n = [1 - n, n]`. -/
theorem tendsto_frameTransfer (t : ℝ) :
    Tendsto (fun n : ℕ => η.frameTransfer q (1 - n) (2 * n) t) atTop (𝓝 (η.Nt q t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖η.jv q 0‖) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun n =>
      ((η.analytic_KΛloc _ _).continuous_U _).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun u _ => by
      rw [η.norm_UΛ]
  · exact Eventually.of_forall fun u _ => η.tendsto_UΛ_open u _

/-- **The transferred charge of the open chains converges** to that of the infinite chain:
for `Q_n = Σ_{1-n ≤ x ≤ 0} q_x`, `‖Q_n - τ^{Λ_n}_t(Q_n)‖² → V(t)` (`V(t)` as in thm:singlet-bond). -/
theorem tendsto_transfer (hc : η.Conserves q) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖qL q (1 - (n : ℤ)) n
        - η.UΛ (1 - (n : ℤ)) (2 * n) t (qL q (1 - (n : ℤ)) n)‖ ^ 2) atTop
      (𝓝 (η.Vt q t)) := by
  refine ((η.tendsto_frameTransfer t).norm.pow 2).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [η.frameTransfer_eq hc hn t]

/-! ### The total charge of a frame -/

/-- Every bond of the frame commutes with the total charge `Σ_i q_i` of the frame. -/
lemma bondF_comm_total (hc : η.Conserves q) (b : ℤ) (L : ℕ) (X : ℤ) :
    Commute (η.bondF b L X) (∑ i : Fin L, loc i q) := by
  by_cases hX : b ≤ X ∧ X + 1 < b + L
  · have hoL : (X - b).toNat + 2 ≤ L := by omega
    set o := (X - b).toNat with ho
    set i0 : Fin L := ⟨o, by omega⟩ with hi0
    set i1 : Fin L := ⟨o + 1, by omega⟩ with hi1
    have hB : η.bondF b L X = padL d b L o 2 η.h := by unfold Bond.bondF; rw [dite_eq_left hX]
    have h0 : loc i0 q = padL d b L o 2 (loc (0 : Fin 2) q) :=
      (padL_loc hoL b 0 i0 (by simp [i0]) q).symm
    have h1 : loc i1 q = padL d b L o 2 (loc (1 : Fin 2) q) :=
      (padL_loc hoL b 1 i1 (by simp [i1]) q).symm
    have hpair : padL d b L o 2 η.h * (loc i0 q + loc i1 q)
        = (loc i0 q + loc i1 q) * padL d b L o 2 η.h := by
      rw [h0, h1, ← map_add, ← padL_mul hoL, ← padL_mul hoL]
      exact congrArg (padL d b L o 2) hc
    have hother : ∀ i : Fin L, i ≠ i0 → i ≠ i1 →
        padL d b L o 2 η.h * loc i q - loc i q * padL d b L o 2 η.h = 0 := by
      intro i hne0 hne1
      rw [sub_eq_zero]
      exact comm_loc_iff i (comm_padL hoL b η.h i (fun h => hne0 (Fin.ext h))
        (fun h => hne1 (Fin.ext h))) q
    rw [hB]
    show padL d b L o 2 η.h * ∑ i, loc i q = (∑ i, loc i q) * padL d b L o 2 η.h
    rw [Finset.mul_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _)
        (by simp [i0, i1, Fin.ext_iff]) (fun c _ hc => hother c hc.1 hc.2),
      sub_add_sub_comm, ← Matrix.mul_add, ← Matrix.add_mul, hpair, sub_self]
  · unfold Bond.bondF; rw [dite_eq_right hX]; exact Commute.zero_left _

lemma HZ_comm_total (hc : η.Conserves q) (b : ℤ) (L : ℕ) :
    Commute (η.HZ b L) (∑ i : Fin L, loc i q) :=
  Commute.sum_left _ _ _ fun X _ => η.bondF_comm_total hc b L X

/-- **The finite-volume dynamics fixes the total charge of the frame**: `τ^Λ_t(Q_Λ) = Q_Λ` with
`Q_Λ = Σ_{b ≤ x < b+L} q_x`. -/
theorem frame_total_fixed (hc : η.Conserves q) (b : ℤ) (L : ℕ) (t : ℝ) :
    η.UΛ b L t (qL q b L) = qL q b L := by
  rw [← emb_total, ← η.emb_evo, Kpz.Singlet.evo_of_commute (η.HZ_comm_total hc b L) t]

end Bond

end Kpz.Setting
