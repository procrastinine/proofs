import Kpz.Singlet.HiddenTransfer
import Kpz.Singlet.Gauss.TwistLocal
import Kpz.Setting.FrameRate

/-!
# The depth on the open chain and the hidden charge

On the open chain of `2n` sites, placed on `[1 - n, n]`, let `D_n` be the diagonal operator
`w ↦ |x_n(w)|`, the distance of the walk from the root at the middle bond. Two statements connect it to
the hidden charge of the infinite chain.

* `norm_depthV_sub_le`: `D_n - v n` is within a bounded distance of `Σ_{-n < m ≤ 0} 𝖲^m a`, where
  `a = σ_0 - v` is the hidden density.
* `norm_depth_transfer_le`: the change `τ^Λ_t(D_n) - D_n` equals `-∫_0^t τ_u(j^σ_0) du` up to an error
  that is exponentially small in `n` for `n` larger than a constant times `t`
  (`exists_transfer_error`).
-/

noncomputable section

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d] {L : ℕ}

/-- A real diagonal operator. -/
def dg (f : Config d L → ℝ) : Op d L := Matrix.diagonal fun w => (f w : ℂ)

omit [NeZero d] in
lemma dg_sub (f g : Config d L → ℝ) : dg (fun w => f w - g w) = dg f - dg g := by
  unfold dg
  rw [Matrix.diagonal_sub]
  congr 1; funext w; push_cast; rfl

omit [NeZero d] in
lemma dg_sum {ι : Type*} (s : Finset ι) (f : ι → Config d L → ℝ) :
    dg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, dg (f i) := by
  ext w w'
  rw [Matrix.sum_apply]
  unfold dg
  by_cases h : w = w'
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

omit [NeZero d] in
lemma dg_conjTranspose (f : Config d L → ℝ) : (dg f)ᴴ = dg f := by
  unfold dg
  rw [Matrix.diagonal_conjTranspose]
  exact congrArg _ (funext fun w => Complex.conj_ofReal _)

lemma setting_emb_neg (b : ℤ) (A : Op d L) : Setting.emb b L (-A) = -Setting.emb b L A :=
  (embCLM (d := d) b L).map_neg A

lemma norm_emb_eq_n2 (b : ℤ) (A : Op d L) : ‖Setting.emb b L A‖ = TraceState.n2 A := norm_emb b A

/-- The local approximant of the step, as a vector. -/
lemma emb_sigN {r l : ℕ} (hl : r + 1 ≤ l) (hL : l ≤ L) (b : ℤ) :
    Setting.emb b L (dg (sigN r l)) = sigmaR (d := d) r (b + l - 1) := by
  rw [sigmaR, dvec_frame (sigLoc_depOn r (b + l - 1)) (a' := b) (r' := L) (by omega) (by push_cast; omega)]
  unfold dvec dg
  refine congrArg _ (congrArg _ (funext fun w => ?_))
  have h1 : ex b L w (b + l - 1) = w ⟨l - 1, by omega⟩ := by
    have := ex_apply b L w ⟨l - 1, by omega⟩
    rw [← this]; congr 1; push_cast; omega
  have h2 : pastW r (b + l - 1) (ex b L w) = segW r l w := by
    rw [segW_eq_ofFn (by omega) (by omega)]
    unfold pastW
    congr 1; funext i
    have := ex_apply b L w ⟨l - 1 - r + i, by omega⟩
    rw [← this]; congr 1; push_cast; omega
  have h3 : (List.ofFn w)[l - 1]? = some (w ⟨l - 1, by omega⟩) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
  unfold sigN sigLoc segRed
  rw [h1, h2, h3]
  simp only [Option.some.injEq]

/-- The constant of the approximation of the steps of the depth. -/
def stepK : ℝ := 11 + 3 * hidRate / (1 - hidRate)

lemma stepK_pos : 0 < stepK := by
  have := hidRate_lt_one; have := hidRate_nonneg
  unfold stepK
  have : 0 ≤ 3 * hidRate / (1 - hidRate) := div_nonneg (by linarith) (by linarith)
  linarith

lemma norm_emb_stepS_sub_sigmaR_le (hd : 3 ≤ d) {r l : ℕ} (hl : r + 2 ≤ l) (hL : l ≤ L) (b : ℤ) :
    ‖Setting.emb b L (dg (stepS l)) - sigmaR (d := d) r (b + l - 1)‖ ≤ 11 * hidRate ^ r := by
  rw [← emb_sigN (by omega) hL b, ← Setting.emb_sub, ← dg_sub, norm_emb_eq_n2]
  have h := n2_stepS_sub_sigN_sq (d := d) hd hl hL
  have h0 := hidRate_nonneg
  refine (pow_le_pow_iff_left₀ (TraceState.n2_nonneg _) (by positivity) two_ne_zero).1 (h.trans ?_)
  rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, hidRate_sq, twErr]
  have : (0 : ℝ) ≤ (17 / 18) ^ r := by positivity
  linarith

/-- The step of the depth is close to the hidden density at its site. -/
lemma norm_emb_stepS_sub_sigma_le (hd : 3 ≤ d) {r l : ℕ} (hl : r + 2 ≤ l) (hL : l ≤ L) (b : ℤ) :
    ‖Setting.emb b L (dg (stepS l)) - sigma (d := d) (b + l - 1)‖ ≤ stepK * hidRate ^ r := by
  have h1 := norm_emb_stepS_sub_sigmaR_le (d := d) hd hl hL b
  have h2 := norm_sigmaR_sub_sigma_le (d := d) hd r (b + l - 1)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (Setting.emb b L (dg (stepS l)))
    (sigmaR (d := d) r (b + l - 1)) (sigma (b + l - 1))
  have e : stepK * hidRate ^ r = 11 * hidRate ^ r + 3 * hidRate * hidRate ^ r / (1 - hidRate) := by
    unfold stepK; ring
  rw [e]; linarith

lemma norm_emb_stepS {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (b : ℤ) :
    ‖Setting.emb b L (dg (stepS (d := d) l))‖ = 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) ^ L := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) L
  rw [norm_emb_eq_n2, TraceState.n2, dg, hs_diagonal_real]
  have h : ∀ w : Config d L, stepS l w ^ 2 = 1 := fun w => by
    rw [stepS_eq hl hL]; split_ifs <;> norm_num
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rw [div_self hd0.ne', Real.sqrt_one]

omit [NeZero d] in
/-- The depth is the sum of its steps. -/
lemma dep_eq_sum (w : Config d L) (n : ℕ) : (dep w n : ℝ) = ∑ i ∈ Finset.range n, stepS (i + 1) w := by
  induction n with
  | zero => simp [dep]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, stepS]; simp

/-- The depth at the cut `n`, as an operator. -/
def depO (n : ℕ) : Op d L := dg fun w => (dep w n : ℝ)

omit [NeZero d] in
lemma depO_eq (n : ℕ) : (depO n : Op d L) = ∑ i ∈ Finset.range n, dg (stepS (i + 1)) := by
  rw [← dg_sum]; unfold depO; congr 1; funext w; exact dep_eq_sum w n

/-- The bound of `norm_depthV_sub_le`. -/
def depthK : ℝ := 2 + stepK + stepK / (1 - hidRate)

/-- **The depth is the hidden charge of the left half, up to a bounded error.** -/
theorem norm_depthV_sub_le (hd : 3 ≤ d) {n : ℕ} (hn : n ≤ L) :
    ‖Setting.emb (1 - (n : ℤ)) L (depO (d := d) n) - ((vel d * n : ℝ) : ℂ) • (Setting.one : Hs d) -
      ∑ m ∈ Finset.Ioc (-(n : ℤ)) 0, Sh m (aHid (d := d))‖ ≤ depthK := by
  have hq1 := hidRate_lt_one
  have hq0 := hidRate_nonneg
  have e1 : ∑ m ∈ Finset.Ioc (-(n : ℤ)) 0, Sh m (aHid (d := d)) =
      ∑ i ∈ Finset.range n, (sigma (1 - (n : ℤ) + ((i + 1 : ℕ) : ℤ) - 1) - (vel d : ℂ) • (Setting.one : Hs d)) := by
    refine (Finset.sum_bij (fun (i : ℕ) _ => 1 - (n : ℤ) + ((i + 1 : ℕ) : ℤ) - 1) ?_ ?_ ?_ ?_).symm
    · intro i hi; have := Finset.mem_range.1 hi; rw [Finset.mem_Ioc]; push_cast; omega
    · intro i _ j _ h; push_cast at h; omega
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      exact ⟨(m + n - 1).toNat, Finset.mem_range.2 (by omega), by push_cast; omega⟩
    · intro i _
      rw [show aHid (d := d) = aDen 0 from rfl, Sh_aDen hd, zero_add]; rfl
  rw [e1, depO_eq, Setting.emb_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have e2 : ((vel d * n : ℝ) : ℂ) = (n : ℂ) * (vel d : ℂ) := by push_cast; ring
  rw [e2, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range n, ‖Setting.emb (1 - (n : ℤ)) L (dg (stepS (d := d) (i + 1))) -
      sigma (1 - (n : ℤ) + ((i + 1 : ℕ) : ℤ) - 1)‖ ≤ (if i = 0 then 2 else 0) + stepK * hidRate ^ (i - 1) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h0 : 0 ≤ stepK * hidRate ^ (i - 1) := mul_nonneg stepK_pos.le (pow_nonneg hq0 _)
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [ite_eq_left rfl]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_emb_stepS (by omega) (by omega), norm_sigma hd]
      linarith
    · rw [ite_eq_right (by omega), zero_add]
      exact norm_emb_stepS_sub_sigma_le hd (by omega) (by omega) _
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range n, (if i = 0 then (2 : ℝ) else 0) ≤ 2 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have h2 : ∑ i ∈ Finset.range n, stepK * hidRate ^ (i - 1) ≤ stepK + stepK / (1 - hidRate) := by
    have h3 : ∀ m : ℕ, ∑ i ∈ Finset.range m, hidRate ^ i ≤ (1 - hidRate)⁻¹ := fun m => by
      rw [← tsum_geometric_of_lt_one hq0 hq1]
      exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun i _ => pow_nonneg hq0 i
    rw [← Finset.mul_sum, div_eq_mul_inv, ← mul_one_add]
    refine mul_le_mul_of_nonneg_left ?_ stepK_pos.le
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : 0 < (1 - hidRate)⁻¹ := inv_pos.2 (by linarith)
      simp; linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.zero_sub, pow_zero]
      linarith [h3 m]
  unfold depthK
  linarith

/-! ### The change of the depth in time -/

/-- The open chain of the Temperley–Lieb bond on any frame. -/
lemma HZ_tlB (b : ℤ) (L : ℕ) : (tlB d).HZ b L = tlH d L := by
  rw [HZ_sBond, hamiltonian_one_eq]

/-- The bond commutator inside a frame. -/
lemma adB_tlB_emb {a x : ℤ} (hx : a ≤ x ∧ x + 1 < a + L) (Y : Op d L) :
    adB (tlB d) x (Setting.emb a L Y) =
      Setting.emb a L (tl (⟨(x - a).toNat, by omega⟩ : Fin L) ⟨(x - a).toNat + 1, by omega⟩ * Y -
        Y * tl (⟨(x - a).toNat, by omega⟩ : Fin L) ⟨(x - a).toNat + 1, by omega⟩) := by
  rw [adB_eq_Kb _ (emb_mem a Y) hx]
  unfold Bond.Kb
  rw [toMat_emb, bondF_tlB hx]

omit [NeZero d] in
/-- Only the bond at the cut changes the depth, and it moves the next step in the opposite
direction. -/
lemma tlH_comm_depO {n : ℕ} (hn : 1 ≤ n) (hL : n + 1 ≤ L) :
    tlH d L * depO n - depO n * tlH d L =
      -((bond (n - 1) : Op d L) * dg (stepS (n + 1)) - dg (stepS (n + 1)) * bond (n - 1)) := by
  ext w w'
  have e : ∀ (B : Op d L) (f : Config d L → ℝ), (B * dg f - dg f * B) w w' = B w w' * ((f w' : ℂ) - f w) := by
    intro B f
    unfold dg
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  rw [Matrix.neg_apply, depO, e, e, tlH, Matrix.sum_apply, Finset.sum_mul,
    Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_range.2 (by omega))]
  · by_cases h : (bond (n - 1) : Op d L) w w' = 0
    · rw [h]; ring
    · have h1 := dep_eq_of_bond_ne_zero (m := n + 1) (by omega) h
      unfold stepS
      rw [Nat.add_sub_cancel, h1]; push_cast; ring
  · intro l _ hl
    by_cases h : (bond l : Op d L) w w' = 0
    · rw [h, zero_mul]
    · rw [dep_eq_of_bond_ne_zero (m := n) (by omega) h, sub_self, mul_zero]

/-- The generator of the open chain on the depth. -/
lemma KΛ_depV {n : ℕ} (hn : 1 ≤ n) :
    (tlB d).KΛ (1 - (n : ℤ)) (2 * n) (Setting.emb (1 - (n : ℤ)) (2 * n) (depO (d := d) n)) =
      -adB (tlB d) 0 (Setting.emb (1 - (n : ℤ)) (2 * n) (dg (stepS (n + 1)))) := by
  rw [(tlB d).KΛ_emb, HZ_tlB, tlH_comm_depO hn (by omega), adB_tlB_emb (by constructor <;> push_cast <;> omega),
    setting_emb_neg, bond_of_lt (show n - 1 + 1 < 2 * n by omega)]
  have h1 : (⟨((0 : ℤ) - (1 - (n : ℤ))).toNat, by omega⟩ : Fin (2 * n)) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by simp only; omega)
  have h2 : (⟨((0 : ℤ) - (1 - (n : ℤ))).toNat + 1, by omega⟩ : Fin (2 * n)) = ⟨n - 1 + 1, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [h1, h2]

/-- The change of the depth up to time `t`, as an integrated current. -/
lemma emb_evo_depO_sub {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Setting.emb (1 - (n : ℤ)) (2 * n) (evo (tlH d (2 * n)) t (depO n) - depO n) =
      -∫ u in (0 : ℝ)..t, (tlB d).UΛ (1 - (n : ℤ)) (2 * n) u
        (Complex.I • adB (tlB d) 0 (Setting.emb (1 - (n : ℤ)) (2 * n) (dg (stepS (n + 1))))) := by
  obtain ⟨v, hv⟩ : ∃ v, v = Setting.emb (1 - (n : ℤ)) (2 * n) (depO (d := d) n) := ⟨_, rfl⟩
  have hder : ∀ s, HasDerivAt (fun s => (tlB d).UΛ (1 - (n : ℤ)) (2 * n) s v)
      (-((tlB d).UΛ (1 - (n : ℤ)) (2 * n) s
        (Complex.I • adB (tlB d) 0 (Setting.emb (1 - (n : ℤ)) (2 * n) (dg (stepS (n + 1))))))) s := by
    intro s
    have h := (tlB d).hasDerivAt_UΛ (1 - (n : ℤ)) (2 * n) (by rw [hv]; exact emb_mem_Loc _ _ _ : v ∈ Loc d) 1 s
    simp only [one_mul, Complex.ofReal_one] at h
    rw [(tlB d).UΛ_KΛ, hv, KΛ_depV hn, map_neg, smul_neg, ← map_smul] at h
    rw [hv]; exact h
  have hc : Continuous fun s => (tlB d).UΛ (1 - (n : ℤ)) (2 * n) s
      (Complex.I • adB (tlB d) 0 (Setting.emb (1 - (n : ℤ)) (2 * n) (dg (stepS (d := d) (n + 1))))) :=
    ((tlB d).analytic_KΛloc _ _).continuous_U _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hc.neg.intervalIntegrable (μ := volume) 0 t)
  rw [intervalIntegral.integral_neg, (tlB d).UΛ_zero] at hftc
  rw [hftc, Setting.emb_sub, ← HZ_tlB (1 - (n : ℤ)) (2 * n), (tlB d).emb_evo, hv]

/-- **The change of the depth and the transferred hidden charge.** For `1 ≤ r < n` and `t ≥ 0`, the
change of the depth on the open chain of `2n` sites is `-∫_0^t τ_u(j^σ_0) du`, up to the tail of the
hidden density beyond `r` sites and the Lieb–Robinson error at distance `n - r`. -/
theorem norm_depth_transfer_le (hd : 3 ≤ d) {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) {t : ℝ} (ht : 0 ≤ t) :
    ‖Setting.emb (1 - (n : ℤ)) (2 * n) (evo (tlH d (2 * n)) t (depO n) - depO n) + hidN t‖ ≤
      (2 * (tlB d).M * (2 * stepK * hidRate ^ r) +
        8 * ((2 * n : ℕ) + 1 : ℝ) * (tlB d).M * (2 * (tlB d).M *
          Real.exp (32 * (tlB d).M * t - (n - r : ℕ))) * t) * t := by
  have hM := (tlB d).M_pos
  obtain ⟨S, hS⟩ : ∃ S, S = Setting.emb (1 - (n : ℤ)) (2 * n) (dg (stepS (d := d) (n + 1))) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Hs d, x = Complex.I • adB (tlB d) 0 (sigmaR r 1) := ⟨_, rfl⟩
  have had : ∀ v : Hs d, ‖Complex.I • adB (tlB d) 0 v‖ ≤ 2 * (tlB d).M * ‖v‖ := fun v => by
    rw [norm_smul, Complex.norm_I, one_mul]; exact norm_adB_le _ _ _
  have h1 : ‖Complex.I • adB (tlB d) 0 S - x‖ ≤ 2 * (tlB d).M * (11 * hidRate ^ r) := by
    rw [hx, ← smul_sub, ← map_sub]
    refine (had _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := norm_emb_stepS_sub_sigmaR_le (d := d) hd (L := 2 * n) (r := r) (l := n + 1) (by omega) (by omega)
      (1 - (n : ℤ))
    rw [show 1 - (n : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = 1 by push_cast; ring] at h
    rw [hS]; exact h
  have h2 : ‖x - jHid 0‖ ≤ 2 * (tlB d).M * (3 * hidRate * hidRate ^ r / (1 - hidRate)) := by
    rw [hx, jHid, zero_add, ← smul_sub, ← map_sub]
    exact (had _).trans (mul_le_mul_of_nonneg_left (norm_sigmaR_sub_sigma_le hd r 1) (by positivity))
  have h12 : ‖Complex.I • adB (tlB d) 0 S - x‖ + ‖x - jHid 0‖ ≤ 2 * (tlB d).M * (2 * stepK * hidRate ^ r) := by
    have h0 : 0 ≤ hidRate ^ r := pow_nonneg hidRate_nonneg r
    have e : 2 * (tlB d).M * (stepK * hidRate ^ r) = 2 * (tlB d).M * (11 * hidRate ^ r) +
        2 * (tlB d).M * (3 * hidRate * hidRate ^ r / (1 - hidRate)) := by unfold stepK; ring
    have h5 : 0 ≤ 2 * (tlB d).M * (stepK * hidRate ^ r) :=
      mul_nonneg (by positivity) (mul_nonneg stepK_pos.le h0)
    linarith
  have hxm : x ∈ HL (Iv (1 - (r : ℤ)) (r + 1)) := by
    rw [hx]
    refine Submodule.smul_mem _ _ (HL_mono (fun y hy => ?_) (adB_mem _ (sigmaR_mem r 1) 0))
    simp only [Set.mem_union, Iv, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    push_cast at hy ⊢; omega
  have hxn : ‖x‖ ≤ 2 * (tlB d).M := by
    rw [hx]; refine (had _).trans ?_; rw [norm_sigmaR, mul_one]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) t, ‖(tlB d).U u (jHid 0) - (tlB d).UΛ (1 - (n : ℤ)) (2 * n) u
      (Complex.I • adB (tlB d) 0 S)‖ ≤ 2 * (tlB d).M * (2 * stepK * hidRate ^ r) +
        8 * ((2 * n : ℕ) + 1 : ℝ) * (tlB d).M * (2 * (tlB d).M *
          Real.exp (32 * (tlB d).M * t - (n - r : ℕ))) * t := by
    intro u hu
    rw [Set.uIoc_of_le ht] at hu
    have h3 := (tlB d).norm_UΛ_sub_U_le hxm (b := 1 - (n : ℤ)) (L := 2 * n) (n := n - r) (by omega)
      (by omega) (by push_cast; omega) hu.1.le
    have h4 : 8 * ((2 * n : ℕ) + 1 : ℝ) * (tlB d).M * (‖x‖ * Real.exp (32 * (tlB d).M * u - (n - r : ℕ))) * u ≤
        8 * ((2 * n : ℕ) + 1 : ℝ) * (tlB d).M * (2 * (tlB d).M *
          Real.exp (32 * (tlB d).M * t - (n - r : ℕ))) * t := by
      have hu0 := hu.1.le
      have hut := hu.2
      gcongr
    have e : (tlB d).U u (jHid 0) - (tlB d).UΛ (1 - (n : ℤ)) (2 * n) u (Complex.I • adB (tlB d) 0 S) =
        -(tlB d).U u (x - jHid 0) - ((tlB d).UΛ (1 - (n : ℤ)) (2 * n) u x - (tlB d).U u x) -
          (tlB d).UΛ (1 - (n : ℤ)) (2 * n) u (Complex.I • adB (tlB d) 0 S - x) := by
      rw [map_sub, map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_neg, (tlB d).norm_U, (tlB d).norm_UΛ]
    linarith
  have hc1 : Continuous fun u => (tlB d).U u (jHid (d := d) 0) := (tlB d).continuous_U _
  have hc2 : Continuous fun u => (tlB d).UΛ (1 - (n : ℤ)) (2 * n) u (Complex.I • adB (tlB d) 0 S) :=
    ((tlB d).analytic_KΛloc _ _).continuous_U _
  rw [emb_evo_depO_sub (by omega), ← hS, hidN, neg_add_eq_sub,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) _ _)
      (hc2.intervalIntegrable (μ := volume) _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_nonneg ht]

/-- The number of sites on each side of the cut, per unit of time, beyond which the ends of the chain do
not matter. -/
def depthSpeed (d : ℕ) [NeZero d] : ℝ := 64 * (tlB d).M + 4

/-- **On the open chains with `n ≥ depthSpeed d · t`, the error of the transfer tends to zero**, uniformly in
the time. -/
theorem exists_transfer_error (hd : 3 ≤ d) : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ (n : ℕ) (t : ℝ), 2 ≤ n → 0 ≤ t → depthSpeed d * t ≤ n →
      ‖Setting.emb (1 - (n : ℤ)) (2 * n) (evo (tlH d (2 * n)) t (depO n) - depO n) + hidN t‖ ≤ δ n := by
  have hM := (tlB d).M_pos
  obtain ⟨M, hMd⟩ : ∃ M, M = (tlB d).M := ⟨_, rfl⟩
  rw [← hMd] at hM
  obtain ⟨q, hq⟩ : ∃ q, q = √hidRate := ⟨_, rfl⟩
  have hh0 : 0 < hidRate := Real.sqrt_pos.2 (by norm_num)
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 hh0
  have hq1 : q < 1 := by rw [hq, Real.sqrt_lt' one_pos, one_pow]; exact hidRate_lt_one
  have hq2 : q ^ 2 = hidRate := by rw [hq]; exact Real.sq_sqrt hh0.le
  obtain ⟨p, hp⟩ : ∃ p, p = Real.exp (-(1 / (32 * M + 2))) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.exp_pos _
  have hp1 : p < 1 := by
    rw [hp, Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  refine ⟨fun n => 4 * M * stepK / q * ((n : ℝ) ^ 1 * q ^ n) +
    16 * M ^ 2 * (2 * ((n : ℝ) ^ 3 * p ^ n) + (n : ℝ) ^ 2 * p ^ n), ?_, ?_⟩
  · have a1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0.le hq1
    have a2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hp0.le hp1
    have a3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 hp0.le hp1
    have := (a1.const_mul (4 * M * stepK / q)).add (((a3.const_mul 2).add a2).const_mul (16 * M ^ 2))
    simpa using this
  · intro n t hn ht hnt
    rw [depthSpeed, ← hMd] at hnt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have htn : t ≤ n := by nlinarith
    refine (norm_depth_transfer_le hd (r := n / 2) (by omega) (by omega) ht).trans ?_
    rw [← hMd]
    have b1 : hidRate ^ (n / 2) ≤ q ^ n / q := by
      rw [← hq2, ← pow_mul, le_div_iff₀ hq0, ← pow_succ]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have b2 : Real.exp (32 * M * t - (n - n / 2 : ℕ)) ≤ p ^ n := by
      rw [hp, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have c1 : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ two_pos]
        exact_mod_cast (by omega : n ≤ (n - n / 2) * 2)
      have c2 : 32 * M * t ≤ 32 * M * (n / (64 * M + 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ (by positivity)]; linarith
      have c3 : 32 * M * (n / (64 * M + 4)) - n / 2 = n * -(1 / (32 * M + 2)) := by
        field_simp; ring
      linarith
    have b3 : 0 < stepK := stepK_pos
    calc (2 * M * (2 * stepK * hidRate ^ (n / 2)) + 8 * ((2 * n : ℕ) + 1 : ℝ) * M * (2 * M *
          Real.exp (32 * M * t - (n - n / 2 : ℕ))) * t) * t
        ≤ (2 * M * (2 * stepK * (q ^ n / q)) + 8 * ((2 * n : ℕ) + 1 : ℝ) * M * (2 * M * p ^ n) * n) * n := by
          gcongr
      _ = _ := by push_cast; ring

end Kpz.Singlet
