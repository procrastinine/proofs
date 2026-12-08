import Kpz.Singlet.Diagonal
import Kpz.Singlet.HiddenWords

/-!
# The hidden density (lem:hidden (i), (ii))

The hidden density `σ_m` of sec:hidden is `-1` if the step `m` of the walk points towards the
end of the past. Its local approximant `σ^{(r)}_m` (lem:hidden(ii)) is `-1` iff the letter `ω_m`
is the last letter of the reduced word of `ω_{m-r} ⋯ ω_{m-1}` (the letter `0` if that word is
empty). We represent `σ_m` as a vector of `ℋ`: the limit of the diagonal vectors of the
approximants, which exists because two consecutive approximants differ only if the walk of the
past is within distance two of the root, an event of probability at most `(9/4)(17/18)^{r+1}`.
This replaces the definition through the end of the backward walk and the Busemann function:
both give the same diagonal operator, and only the approximants enter the proofs.

* `sigLoc r m ω`: the approximant as a function of the configuration; `sigmaR r m`: its diagonal
  vector, an element of `𝔄_{[m-r, m]}` with values `±1`.
* `tau_sigmaR`, `EL_sigmaR`: `τ(σ^{(r)}_m) = v` and `E_{(-∞,m-1]} σ^{(r)}_m = v`.
* `norm_sigmaR_succ_sub_sq_le`, `tendsto_sigmaR`: the approximants converge; `sigma m` is the
  limit, `sigma_sub_sq_le`: `‖σ^{(r)}_m - σ_m‖² ≤ C (17/18)^r`, i.e. the probability that the
  approximant differs from `σ_m` is exponentially small (lem:hidden(ii)).
* `aHid = σ_0 - v`, with `tau_aHid`, `norm_aHid_sq` (`‖a‖² = 1 - v² = 4(d-1)/d²`), `EL_aDen`
  (`E_{(-∞,j-1]} a_j = 0`) and `aHid_mem_Kf` (lem:hidden(i)).
* `avg_evtLoc`: for every `r`, the approximants `σ^{(r)}_j, …, σ^{(r)}_{j+n-1}` are independent
  with `P(σ^{(r)} = -1) = 1/d` (lem:hidden(i), for the approximants; by (ii) the law passes to
  the limit).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-! ### The approximants as functions of the configuration -/

/-- The letters `ω_{m-r}, …, ω_{m-1}`. -/
def pastW (r : ℕ) (m : ℤ) (ω : ICfg d) : List (Fin d) :=
  List.ofFn fun i : Fin r => ω (m - r + i)

lemma pastW_congr {r : ℕ} {m : ℤ} {ω ω' : ICfg d} (h : ∀ x, m - r ≤ x → x < m → ω x = ω' x) :
    pastW r m ω = pastW r m ω' := by
  unfold pastW; congr 1; funext i; exact h _ (by omega) (by omega)

lemma pastW_succ_cons (r : ℕ) (m : ℤ) (ω : ICfg d) :
    pastW (r + 1) m ω = ω (m - r - 1) :: pastW r m ω := by
  unfold pastW
  rw [List.ofFn_succ]
  congr 1
  · congr 1; simp only [Fin.val_zero]; push_cast; ring
  · congr 1; funext i; congr 1; simp only [Fin.val_succ]; push_cast; ring

lemma pastW_succ_concat (r : ℕ) (m : ℤ) (ω : ICfg d) :
    pastW (r + 1) m ω = pastW r (m - 1) ω ++ [ω (m - 1)] := by
  unfold pastW
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 2
  · funext i; congr 1; simp only [Fin.coe_castSucc]; push_cast; ring
  · simp only [Fin.val_last]; congr 1; push_cast; ring

/-- The approximant `σ^{(r)}_m` of lem:hidden(ii) as a function of the configuration. -/
def sigLoc (r : ℕ) (m : ℤ) (ω : ICfg d) : ℝ :=
  if ω m = tgt (red (pastW r m ω)) then -1 else 1

lemma sigLoc_cases (r : ℕ) (m : ℤ) (ω : ICfg d) : sigLoc r m ω = -1 ∨ sigLoc r m ω = 1 := by
  unfold sigLoc; split_ifs <;> simp

lemma sigLoc_sq (r : ℕ) (m : ℤ) (ω : ICfg d) : sigLoc r m ω ^ 2 = 1 := by
  rcases sigLoc_cases r m ω with h | h <;> rw [h] <;> norm_num

lemma abs_sigLoc (r : ℕ) (m : ℤ) (ω : ICfg d) : |sigLoc r m ω| = 1 := by
  rcases sigLoc_cases r m ω with h | h <;> rw [h] <;> norm_num

lemma sigLoc_depOn (r : ℕ) (m : ℤ) : DepOn (sigLoc (d := d) r m) (m - r) (r + 1) := by
  intro ω ω' h
  have h' : ∀ x, m - r ≤ x → x ≤ m → ω x = ω' x := by
    intro x h1 h2
    have := h ⟨(x - (m - r)).toNat, by omega⟩
    simp only at this
    rwa [show m - r + ((x - (m - r)).toNat : ℤ) = x by omega] at this
  unfold sigLoc
  rw [pastW_congr fun x h1 h2 => h' x h1 h2.le, h' m (by omega) le_rfl]

lemma sigLoc_shift (r : ℕ) (m n : ℤ) (ω : ICfg d) :
    sigLoc r m (fun x => ω (x + n)) = sigLoc r (m + n) ω := by
  have : pastW r m (fun x => ω (x + n)) = pastW r (m + n) ω := by
    unfold pastW; congr 1; funext i; ring_nf
  simp only [sigLoc, this]

lemma sigLoc_update (r : ℕ) (m : ℤ) (ω : ICfg d) (c : Fin d) :
    sigLoc r m (Function.update ω m c) = if c = tgt (red (pastW r m ω)) then -1 else 1 := by
  have : pastW r m (Function.update ω m c) = pastW r m ω :=
    pastW_congr fun x _ hx => Function.update_of_ne (ne_of_lt hx) c ω
  unfold sigLoc; rw [this, Function.update_self]

lemma sum_ite_letter (t : Fin d) (A B : ℝ) :
    ∑ c : Fin d, (if c = t then A else B) = A + ((d : ℝ) - 1) * B := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), if_pos rfl,
    Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)), Nat.cast_one]

lemma sum_sigLoc_update (r : ℕ) (m : ℤ) (ω : ICfg d) :
    ∑ c : Fin d, sigLoc r m (Function.update ω m c) = (d : ℝ) - 2 := by
  simp_rw [sigLoc_update]; rw [sum_ite_letter]; ring

lemma sum_sigLoc_sub_vel (r : ℕ) (m : ℤ) (ω : ICfg d) :
    ∑ c : Fin d, (sigLoc r m (Function.update ω m c) - vel d) = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [Finset.sum_sub_distrib, sum_sigLoc_update, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, vel]
  field_simp; ring

/-- One more letter of the past does not change the approximant if the reduced word has length
at least two. -/
lemma sigLoc_succ_of_two_le {r : ℕ} {m : ℤ} {ω : ICfg d} (h : 2 ≤ (red (pastW r m ω)).length) :
    sigLoc (r + 1) m ω = sigLoc r m ω := by
  unfold sigLoc; rw [pastW_succ_cons, tgt_red_cons _ h]

lemma length_red_pastW_succ_le (r : ℕ) (m : ℤ) (ω : ICfg d) :
    (red (pastW (r + 1) m ω)).length ≤ (red (pastW r m ω)).length + 1 := by
  rw [pastW_succ_cons]; exact length_red_cons_le _ _

/-! ### Frames -/

lemma ex_update {a : ℤ} {L : ℕ} (u : Config d L) (p : Fin L) (c : Fin d) :
    ex a L (Function.update u p c) = Function.update (ex a L u) (a + p) c := by
  funext y
  by_cases hy : y = a + p
  · subst hy; rw [Function.update_self, ex_apply, Function.update_self]
  · rw [Function.update_of_ne hy]
    unfold ex
    split_ifs with h
    · rw [Function.update_of_ne]
      intro hc; apply hy; have := congrArg Fin.val hc; simp at this; omega
    · rfl

lemma ex_congr {a : ℤ} {L : ℕ} {u u' : Config d L} {x : ℤ}
    (h : ∀ k : Fin L, a + k = x → u k = u' k) : ex a L u x = ex a L u' x := by
  unfold ex
  split_ifs with hx
  · exact h _ (by simp; omega)
  · rfl

lemma pastW_ex {a : ℤ} {L o r : ℕ} {m : ℤ} (hm : m = a + o + r) (hL : o + r ≤ L)
    (u : Config d L) : pastW r m (ex a L u) = ((List.ofFn u).drop o).take r := by
  refine List.ext_getElem (by simp [pastW]; omega) fun i h1 h2 => ?_
  simp only [pastW, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  have := ex_apply a L u ⟨o + i, by simp at h2; omega⟩
  simp only at this
  rw [show m - r + ((i : ℕ) : ℤ) = a + ((o + i : ℕ) : ℤ) by push_cast; omega, this]

lemma red_pastW_ex {m : ℤ} {r L : ℕ} (hL : r ≤ L) (u : Config d L) :
    red (pastW r m (ex (m - r) L u)) = stk u r := by
  rw [pastW_ex (o := 0) (by ring) (by omega)]; simp [stk]

lemma ex_at {m : ℤ} {r L : ℕ} (hL : r < L) (u : Config d L) : ex (m - r) L u m = u ⟨r, hL⟩ := by
  have := ex_apply (m - r) L u ⟨r, hL⟩
  simp only at this; rwa [sub_add_cancel] at this

lemma sigLoc_ex {m : ℤ} {r L : ℕ} (hL : r < L) (u : Config d L) :
    sigLoc r m (ex (m - r) L u) = if u ⟨r, hL⟩ = tgt (stk u r) then -1 else 1 := by
  unfold sigLoc; rw [red_pastW_ex hL.le, ex_at hL]

/-! ### The approximants as vectors -/

/-- The local approximant `σ^{(r)}_m ∈ 𝔄_{[m-r, m]}` of lem:hidden(ii), a diagonal operator with
values `±1`, as a vector of `ℋ`. -/
def sigmaR (r : ℕ) (m : ℤ) : Hs d := dvec (sigLoc r m) (m - r) (r + 1)

lemma sigmaR_mem (r : ℕ) (m : ℤ) : sigmaR (d := d) r m ∈ HL (Iv (m - r) (r + 1)) :=
  dvec_mem _ _ _

lemma sigmaR_mem_Iic (r : ℕ) (m : ℤ) : sigmaR (d := d) r m ∈ HL (Set.Iic m) :=
  HL_mono (fun x hx => by simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢; push_cast at hx; omega)
    (sigmaR_mem r m)

lemma sigmaR_mem_Loc (r : ℕ) (m : ℤ) : sigmaR (d := d) r m ∈ Loc d := dvec_mem_Loc _ _ _

lemma Sh_sigmaR (r : ℕ) (m n : ℤ) : Sh n (sigmaR (d := d) r m) = sigmaR r (m + n) := by
  unfold sigmaR; rw [Sh_dvec]
  have : (fun ω : ICfg d => sigLoc r m fun x => ω (x + n)) = sigLoc r (m + n) :=
    funext fun ω => sigLoc_shift r m n ω
  rw [this, show m - r + n = m + n - r by ring]

theorem norm_sigmaR (r : ℕ) (m : ℤ) : ‖sigmaR (d := d) r m‖ = 1 := by
  have h := norm_dvec_sq (sigLoc (d := d) r m) (m - r) (r + 1)
  simp_rw [sigLoc_sq] at h
  rw [avg_const (Nat.pos_of_ne_zero (NeZero.ne d))] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma sum_sigLoc_ex_update {m : ℤ} {r L : ℕ} (hL : r < L) (u : Config d L) :
    ∑ c : Fin d, sigLoc r m (ex (m - r) L (Function.update u ⟨r, hL⟩ c)) = (d : ℝ) - 2 := by
  simp_rw [ex_update]
  have e : m - r + ((⟨r, hL⟩ : Fin L) : ℕ) = m := by simp
  rw [e, sum_sigLoc_update]

/-- `τ(σ^{(r)}_m) = v`. -/
theorem tau_sigmaR (r : ℕ) (m : ℤ) : tau (sigmaR (d := d) r m) = (vel d : ℂ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold sigmaR; rw [tau_dvec]
  congr 1
  rw [avg_update (Nat.pos_of_ne_zero (NeZero.ne d)) (⟨r, by omega⟩ : Fin (r + 1))]
  have : ∀ u : Config d (r + 1),
      (∑ c, sigLoc r m (ex (m - r) (r + 1) (Function.update u ⟨r, by omega⟩ c))) / d = vel d := by
    intro u; rw [sum_sigLoc_ex_update, vel]; field_simp
  simp_rw [this]; exact avg_const (Nat.pos_of_ne_zero (NeZero.ne d)) _

lemma sigmaR_sub_vel (r : ℕ) (m : ℤ) :
    sigmaR (d := d) r m - (vel d : ℂ) • Setting.one =
      dvec (fun ω => sigLoc r m ω - vel d) (m - r) (r + 1) := by
  rw [dvec_sub, dvec_const]; rfl

lemma sigmaR_sub_vel_apply (r : ℕ) (m : ℤ) {w : Word d} (hw : w m = 0) :
    ((sigmaR r m - (vel d : ℂ) • Setting.one : Hs d) : Word d → ℂ) w = 0 := by
  rw [sigmaR_sub_vel]
  exact dvec_apply_eq_zero (by push_cast; omega) (sum_sigLoc_sub_vel r m) hw

lemma not_suppIn_Iic_of {w : Word d} {m : ℤ} (hw : w m ≠ 0) : ¬ SuppIn (Set.Iic (m - 1)) w := by
  intro hs
  have := hs (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hw))
  simp at this

lemma EL_eq_zero_of_apply {Λ : Set ℤ} {v : Hs d} (h : ∀ w, SuppIn Λ w → (v : Word d → ℂ) w = 0) :
    EL Λ v = 0 := by
  refine ext_coef fun w => ?_
  by_cases hs : SuppIn Λ w
  · rw [EL, cproj_apply_pos _ hs, h w hs]; simp
  · rw [EL, cproj_apply_neg _ hs]; simp

/-- `E_{(-∞,m-1]} σ^{(r)}_m = v` (lem:hidden(ii)). -/
theorem EL_sigmaR (r : ℕ) (m : ℤ) :
    EL (Set.Iic (m - 1)) (sigmaR (d := d) r m) = (vel d : ℂ) • Setting.one := by
  have h0 : EL (Set.Iic (m - 1)) (sigmaR (d := d) r m - (vel d : ℂ) • Setting.one) = 0 :=
    EL_eq_zero_of_apply fun w hs => sigmaR_sub_vel_apply r m (by
      by_contra h; exact not_suppIn_Iic_of h hs)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, map_smul, EL_of_mem (one_mem_HL _)]

/-- `a^{(r)} = σ^{(r)}_0 - v ∈ 𝒦_f`. -/
theorem sigmaR_sub_vel_mem_Kf (r : ℕ) :
    sigmaR (d := d) r 0 - (vel d : ℂ) • Setting.one ∈ Kf d := by
  refine mem_Kf_of ?_ fun w hw h => hw (sigmaR_sub_vel_apply r 0 h)
  exact Submodule.sub_mem _ (sigmaR_mem_Iic r 0) (Submodule.smul_mem _ _ (one_mem_HL _))

/-! ### Convergence of the approximants -/

/-- Two consecutive approximants differ only if the walk of the past is near the root. -/
theorem norm_sigmaR_succ_sub_sq_le (hd : 3 ≤ d) (r : ℕ) (m : ℤ) :
    ‖sigmaR (d := d) (r + 1) m - sigmaR r m‖ ^ 2 ≤ 9 * (17 / 18) ^ (r + 1) := by
  have e1 : sigmaR (d := d) r m = dvec (sigLoc r m) (m - (r + 1 : ℕ)) (r + 1 + 1) :=
    dvec_frame (sigLoc_depOn r m) (by push_cast; omega) (by push_cast; omega)
  rw [e1, sigmaR, ← dvec_sub, norm_dvec_sq]
  calc _ ≤ avg (fun u : Config d (r + 1 + 1) =>
          4 * (if dep u (r + 1) ≤ 2 then (1 : ℝ) else 0)) := by
        refine avg_mono fun u => ?_
        by_cases h : 2 ≤ (red (pastW r m (ex (m - (r + 1 : ℕ)) (r + 1 + 1) u))).length
        · rw [sigLoc_succ_of_two_le h, sub_self, zero_pow two_ne_zero]; split_ifs <;> norm_num
        · have h2 : dep u (r + 1) ≤ 2 := by
            have := length_red_pastW_succ_le r m (ex (m - (r + 1 : ℕ)) (r + 1 + 1) u)
            rw [red_pastW_ex (by omega) u] at this
            unfold dep; omega
          rw [if_pos h2]
          rcases sigLoc_cases (r + 1) m (ex (m - (r + 1 : ℕ)) (r + 1 + 1) u) with h1 | h1 <;>
          rcases sigLoc_cases r m (ex (m - (r + 1 : ℕ)) (r + 1 + 1) u) with h3 | h3 <;>
          rw [h1, h3] <;> norm_num
    _ = 4 * avg (fun u : Config d (r + 1 + 1) => if dep u (r + 1) ≤ 2 then (1 : ℝ) else 0) :=
        avg_mul_left _ _
    _ ≤ 4 * ((3 / 2) ^ 2 * (17 / 18) ^ (r + 1)) := by
        gcongr; exact avg_dep_le_le hd (by omega) 2
    _ = 9 * (17 / 18) ^ (r + 1) := by ring

/-- The rate `√(17/18)` of convergence of the approximants. -/
def hidRate : ℝ := Real.sqrt (17 / 18)

lemma hidRate_sq : hidRate ^ 2 = 17 / 18 := Real.sq_sqrt (by norm_num)

lemma hidRate_nonneg : 0 ≤ hidRate := Real.sqrt_nonneg _

lemma hidRate_lt_one : hidRate < 1 := by
  rw [hidRate, Real.sqrt_lt' one_pos]; norm_num

lemma dist_sigmaR_succ_le (hd : 3 ≤ d) (r : ℕ) (m : ℤ) :
    dist (sigmaR (d := d) r m) (sigmaR (r + 1) m) ≤ 3 * hidRate * hidRate ^ r := by
  rw [dist_comm, dist_eq_norm]
  have h := norm_sigmaR_succ_sub_sq_le hd r m
  have e : (9 : ℝ) * (17 / 18) ^ (r + 1) = (3 * hidRate * hidRate ^ r) ^ 2 := by
    rw [show (3 * hidRate * hidRate ^ r) ^ 2 = 9 * (hidRate ^ 2) ^ (r + 1) by ring, hidRate_sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hidRate_nonneg) (pow_nonneg hidRate_nonneg r))
    two_ne_zero).1 (h.trans e.le)

/-- The hidden density `σ_m` (sec:hidden), as the limit in `ℋ` of the approximants
`σ^{(r)}_m`. -/
def sigma (m : ℤ) : Hs d := limUnder atTop fun r => sigmaR (d := d) r m

theorem tendsto_sigmaR (hd : 3 ≤ d) (m : ℤ) :
    Tendsto (fun r => sigmaR (d := d) r m) atTop (𝓝 (sigma m)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric hidRate (3 * hidRate) hidRate_lt_one
      fun r => dist_sigmaR_succ_le hd r m))

theorem norm_sigmaR_sub_sigma_le (hd : 3 ≤ d) (r : ℕ) (m : ℤ) :
    ‖sigmaR (d := d) r m - sigma m‖ ≤ 3 * hidRate * hidRate ^ r / (1 - hidRate) := by
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto hidRate (3 * hidRate) hidRate_lt_one
    (fun r => dist_sigmaR_succ_le hd r m) (tendsto_sigmaR hd m) r

/-- lem:hidden(ii): the approximant differs from `σ_m` with exponentially small probability
(`‖σ^{(r)}_m - σ_m‖²/4` is the probability that the two `±1`-valued diagonal operators
differ). -/
theorem sigmaR_sub_sigma_sq_le (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ (r : ℕ) (m : ℤ), ‖sigmaR (d := d) r m - sigma m‖ ^ 2 ≤ C * (17 / 18) ^ r := by
  refine ⟨(3 * hidRate / (1 - hidRate)) ^ 2, fun r m => ?_⟩
  have h1 := norm_sigmaR_sub_sigma_le hd r m
  have h0 : (0 : ℝ) < 1 - hidRate := by linarith [hidRate_lt_one]
  calc ‖sigmaR (d := d) r m - sigma m‖ ^ 2 ≤ (3 * hidRate * hidRate ^ r / (1 - hidRate)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (3 * hidRate / (1 - hidRate)) ^ 2 * (hidRate ^ 2) ^ r := by
        field_simp; ring
    _ = _ := by rw [hidRate_sq]

lemma Sh_sigma (hd : 3 ≤ d) (m n : ℤ) : Sh n (sigma (d := d) m) = sigma (m + n) := by
  have h1 : Tendsto (fun r => Sh n (sigmaR (d := d) r m)) atTop (𝓝 (Sh n (sigma m))) :=
    ((Sh n).continuous.tendsto _).comp (tendsto_sigmaR hd m)
  simp_rw [Sh_sigmaR] at h1
  exact tendsto_nhds_unique h1 (tendsto_sigmaR hd (m + n))

lemma sigma_mem_Iic (hd : 3 ≤ d) (m : ℤ) : sigma (d := d) m ∈ HL (Set.Iic m) :=
  (isClosed_HL _).mem_of_tendsto (tendsto_sigmaR hd m) (Eventually.of_forall fun r => sigmaR_mem_Iic r m)

theorem norm_sigma (hd : 3 ≤ d) (m : ℤ) : ‖sigma (d := d) m‖ = 1 := by
  have := ((continuous_norm.tendsto _).comp (tendsto_sigmaR (d := d) hd m))
  simp only [Function.comp_def, norm_sigmaR] at this
  exact tendsto_nhds_unique tendsto_const_nhds this |>.symm

lemma continuous_tau : Continuous (tau (d := d)) := by
  have : (tau (d := d)) = fun v => ⟪Setting.one, v⟫_ℂ := funext tau_eq_inner
  rw [this]; exact continuous_const.inner continuous_id

theorem tau_sigma (hd : 3 ≤ d) (m : ℤ) : tau (sigma (d := d) m) = (vel d : ℂ) := by
  have := (continuous_tau.tendsto _).comp (tendsto_sigmaR (d := d) hd m)
  simp only [Function.comp_def, tau_sigmaR] at this
  exact tendsto_nhds_unique tendsto_const_nhds this |>.symm

theorem EL_sigma (hd : 3 ≤ d) (m : ℤ) :
    EL (Set.Iic (m - 1)) (sigma (d := d) m) = (vel d : ℂ) • Setting.one := by
  have := ((EL (Set.Iic (m - 1))).continuous.tendsto _).comp (tendsto_sigmaR (d := d) hd m)
  simp only [Function.comp_def, EL_sigmaR] at this
  exact tendsto_nhds_unique tendsto_const_nhds this |>.symm

/-! ### The centred density `a = σ_0 - v` -/

/-- `a_j = σ_j - v` (sec:hidden). -/
def aDen (j : ℤ) : Hs d := sigma j - (vel d : ℂ) • Setting.one

/-- `a = a_0 = σ_0 - v`. -/
def aHid : Hs d := aDen 0

lemma tau_one : tau (Setting.one : Hs d) = 1 := by
  rw [Setting.one, tau, ew_apply, if_pos rfl]

lemma Sh_one (n : ℤ) : Sh n (Setting.one : Hs d) = Setting.one := by
  rw [Setting.one, Sh_ew]
  congr 1

theorem Sh_aDen (hd : 3 ≤ d) (j n : ℤ) : Sh n (aDen (d := d) j) = aDen (j + n) := by
  unfold aDen; rw [map_sub, map_smul, Sh_sigma hd, Sh_one]

theorem tau_aDen (hd : 3 ≤ d) (j : ℤ) : tau (aDen (d := d) j) = 0 := by
  rw [aDen, tau_eq_inner, inner_sub_right, inner_smul_right, ← tau_eq_inner, ← tau_eq_inner,
    tau_sigma hd, tau_one]; ring

/-- `E_{(-∞,j-1]} a_j = 0` (lem:hidden(i)). -/
theorem EL_aDen (hd : 3 ≤ d) (j : ℤ) : EL (Set.Iic (j - 1)) (aDen (d := d) j) = 0 := by
  rw [aDen, map_sub, map_smul, EL_sigma hd, EL_of_mem (one_mem_HL _), sub_self]

lemma tendsto_aR (hd : 3 ≤ d) :
    Tendsto (fun r => sigmaR (d := d) r 0 - (vel d : ℂ) • Setting.one) atTop (𝓝 aHid) :=
  (tendsto_sigmaR hd 0).sub tendsto_const_nhds

/-- `a ∈ 𝒦_f` (lem:hidden(i)). -/
theorem aHid_mem_Kf (hd : 3 ≤ d) : aHid (d := d) ∈ Kf d :=
  isClosed_Kf.mem_of_tendsto (tendsto_aR hd) (Eventually.of_forall sigmaR_sub_vel_mem_Kf)

lemma norm_one' : ‖(Setting.one : Hs d)‖ = 1 := norm_ew _

/-- `‖a_j‖² = 1 - v² = 4(d-1)/d²` (lem:hidden(i)). -/
theorem norm_aDen_sq (hd : 3 ≤ d) (j : ℤ) :
    ‖aDen (d := d) j‖ ^ 2 = 1 - vel d ^ 2 ∧ 1 - vel d ^ 2 = 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  refine ⟨?_, by rw [vel]; field_simp; ring⟩
  have e : ⟪sigma (d := d) j, (vel d : ℂ) • Setting.one⟫_ℂ = ((vel d ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, ← tau_eq_inner, tau_sigma hd, Complex.conj_ofReal]
    push_cast; ring
  rw [aDen, norm_sub_sq (𝕜 := ℂ), norm_sigma hd, e, RCLike.re_to_complex, Complex.ofReal_re, norm_smul, norm_one',
    Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-! ### The law of the approximants -/

/-- The indicator of `{σ^{(r)}_{j+i} = -1 ⟺ s_i}`. -/
def evtF (r : ℕ) (j : ℤ) {n : ℕ} (s : Fin n → Bool) (i : Fin n) (ω : ICfg d) : ℝ :=
  if (sigLoc r (j + i) ω = -1 ↔ s i = true) then 1 else 0

/-- The indicator of the event `{σ^{(r)}_{j+i} = -1 ⟺ s_i for all i < n}`. -/
def evtLoc (r : ℕ) (j : ℤ) (n : ℕ) (s : Fin n → Bool) (ω : ICfg d) : ℝ :=
  ∏ i : Fin n, evtF r j s i ω

/-- The law of lem:hidden(i): `P(σ = -1) = 1/d`, `P(σ = +1) = (d-1)/d`. -/
def sgnProb (d : ℕ) (b : Bool) : ℝ := if b then 1 / d else ((d : ℝ) - 1) / d

lemma sum_evtF_update (r : ℕ) (j : ℤ) {n : ℕ} (s : Fin n → Bool) (i : Fin n) (ω : ICfg d) :
    ∑ c : Fin d, evtF r j s i (Function.update ω (j + i) c) = d * sgnProb d (s i) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold evtF
  simp_rw [sigLoc_update]
  have : ∀ c : Fin d, (if ((if c = tgt (red (pastW r (j + i) ω)) then (-1 : ℝ) else 1) = -1 ↔
      s i = true) then (1 : ℝ) else 0) = if c = tgt (red (pastW r (j + i) ω)) then
        (if s i then 1 else 0) else (if s i then 0 else 1) := by
    intro c; by_cases hc : c = tgt (red (pastW r (j + i) ω)) <;> cases s i <;> norm_num [hc]
  simp_rw [this]; rw [sum_ite_letter]; unfold sgnProb
  cases s i
  · simp; field_simp
  · simp

lemma evtF_update_of_lt (r : ℕ) (j : ℤ) {n : ℕ} (s : Fin n → Bool) (i : Fin n) {x : ℤ}
    (hx : j + i < x) (ω : ICfg d) (c : Fin d) :
    evtF r j s i (Function.update ω x c) = evtF r j s i ω := by
  unfold evtF
  rw [sigLoc_depOn r (j + i) (Function.update ω x c) ω fun t => by
    rw [Function.update_of_ne]; have := t.isLt; omega]

/-- lem:hidden(i) for the approximants: for every `r`, `σ^{(r)}_j, …, σ^{(r)}_{j+n-1}` are
independent with `P(σ^{(r)} = -1) = 1/d` (given the past, exactly one of the `d` letters at the
site `m` gives `σ^{(r)}_m = -1`). -/
theorem avg_evtLoc (r : ℕ) (j : ℤ) (n : ℕ) (s : Fin n → Bool) :
    avg (fun u : Config d (r + n) => evtLoc r j n s (ex (j - r) (r + n) u)) =
      ∏ i, sgnProb d (s i) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have key : ∀ k, k ≤ n → avg (fun u : Config d (r + n) =>
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), evtF r j s i (ex (j - r) (r + n) u)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), sgnProb d (s i) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by ext i; simp
      rw [h0]
      simp only [Finset.prod_empty]
      exact avg_const hd0 1
    | succ k ih =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
        simp
      simp_rw [hfilt, Finset.prod_insert hnot]
      rw [avg_update hd0 (⟨r + k, by omega⟩ : Fin (r + n))]
      have e : ∀ u : Config d (r + n),
          (∑ c, evtF r j s ⟨k, by omega⟩ (ex (j - r) (r + n) (Function.update u ⟨r + k, by omega⟩ c)) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
              evtF r j s i (ex (j - r) (r + n) (Function.update u ⟨r + k, by omega⟩ c))) / d =
          sgnProb d (s ⟨k, by omega⟩) * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
            evtF r j s i (ex (j - r) (r + n) u) := by
        intro u
        simp_rw [ex_update]
        have hx : j - r + ((⟨r + k, by omega⟩ : Fin (r + n)) : ℕ) =
            j + ((⟨k, by omega⟩ : Fin n) : ℕ) := by simp; ring
        rw [hx]
        have hprod : ∀ c, ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
            evtF r j s i (Function.update (ex (j - r) (r + n) u) (j + ((⟨k, by omega⟩ : Fin n) : ℕ)) c) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
              evtF r j s i (ex (j - r) (r + n) u) := by
          intro c
          refine Finset.prod_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact evtF_update_of_lt r j s i (by simp; omega) _ c
        simp_rw [hprod, ← Finset.sum_mul]
        rw [sum_evtF_update]; field_simp
      simp_rw [e]
      rw [avg_mul_left, ih (by omega)]
  have h := key n le_rfl
  have hu : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [hu] at h
  exact h

/-- lem:hidden(i) for the approximants, in the trace state: the trace of the indicator of a sign
pattern of `σ^{(r)}_j, …, σ^{(r)}_{j+n-1}` is the product of the probabilities. -/
theorem tau_evtLoc (r : ℕ) (j : ℤ) (n : ℕ) (s : Fin n → Bool) :
    tau (dvec (evtLoc (d := d) r j n s) (j - r) (r + n)) = ((∏ i, sgnProb d (s i) : ℝ) : ℂ) := by
  rw [tau_dvec, avg_evtLoc]

end Kpz.Singlet
