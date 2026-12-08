import Kpz.Singlet.Gauss.Twist
import Kpz.Singlet.HiddenWords
import Kpz.TraceState.Chf
import Kpz.Singlet.Overlap

/-! lem:twist (ii): the step of the depth at a bond is local up to an exponentially small event.

On the open chain of `L` sites (sites `1, …, L` of the manuscript are `0, …, L-1` here), the
step of the depth `ς_j = R_j - R_{j-1}` (`stepS j`) is `-1` iff `w_j` is the last letter of the
reduced word of `w_1 ⋯ w_{j-1}`. Its local version `σ^{(r)}_j` (`sigN r j`) uses only
`w_{j-r}, …, w_j`: it is `-1` iff `w_j` is the last letter of `red(w_{j-r} ⋯ w_{j-1})` (the letter
`0` if this word is empty), the rule of lem:hidden (ii).

The event `G_j` (`twEv r j`) is: `R_{j-1} ≠ 0` and, for `r ≤ r' ≤ j - 2`, the reduced word of
`w_{j-r'} ⋯ w_{j-1}` has length at least `2`. Prepending a letter to a reduced word of length at
least two does not change its last letter (`Kpz.Singlet.tgt_red_cons`), so on `G_j` the last letter
of `red(w_{j-r'} ⋯ w_{j-1})` is the same for all `r ≤ r' ≤ j - 1`, and `ς_j = σ^{(r)}_j`. The
reduced word of a segment of `r'` uniform letters has the law of `R_{r'}` (`avg_comp_emb`), so
`P(G_j^c) ≤ P(R_{j-1} = 0) + Σ_{r' ≥ r} P(R_{r'} ≤ 1) ≤ 28 (17/18)^r` (`Kpz.Singlet.avg_dep_le_le`).
This replaces the manuscript's estimate through the probability that the walk revisits `x_{j-1}`.

Consequences: `‖ς_j - σ^{(r)}_j‖₂² ≤ 4 P(G_j^c)` and
`‖Δ_j(θ) - Δ^{(r)}_j(θ)‖₂² ≤ 4d P(G_j^c)`, because the two twists have the same matrix elements
between words in `G_j` and a row of `e_j` has at most `d` nonzero entries.
-/

noncomputable section
open Matrix Finset

namespace Kpz.Singlet

variable {d L : ℕ}

/-! ### Averages of functions of a segment -/

/-- The average of a function of the letters at the positions `e 0, …, e (n-1)` is the average
over words of length `n`. -/
theorem avg_comp_emb (hd : 0 < d) {n : ℕ} (e : Fin n ↪ Fin L) (G : Config d n → ℝ) :
    avg (fun w : Config d L => G (fun i => w (e i))) = avg G := by
  classical
  let p : Fin L → Prop := fun i => i ∈ Set.range e
  let E := Equiv.piEquivPiSubtypeProd p (fun _ => Fin d)
  let eR : Fin n ≃ {i // p i} := Equiv.ofInjective e e.injective
  have hnL : n ≤ L := by simpa using Fintype.card_le_of_embedding e
  have key : ∑ w : Config d L, G (fun i => w (e i)) =
      (d : ℝ) ^ (L - n) * ∑ u : Config d n, G u := by
    rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
    have hx : ∀ (x : {i // p i} → Fin d) (y : {i // ¬ p i} → Fin d),
        (fun i => E.symm (x, y) (e i)) = fun i => x (eR i) := by
      intro x y
      funext i
      have hp : p (e i) := ⟨i, rfl⟩
      simp only [E, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hp]
      rfl
    simp_rw [hx]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    · rw [Fintype.card_fun, Fintype.card_fin]
      have hc : Fintype.card {i // ¬ p i} = L - n := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        congr 1
        rw [← Fintype.card_congr eR, Fintype.card_fin]
      rw [hc]; push_cast; rfl
    · exact Fintype.sum_equiv (eR.arrowCongr (Equiv.refl _)).symm _ _ fun x => by
        congr 1
  unfold avg
  rw [key]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [show (d : ℝ) ^ L = (d : ℝ) ^ (L - n) * (d : ℝ) ^ n by rw [← pow_add]; congr 1; omega]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hd')]

/-! ### Segments of a word -/

/-- The letters `w_{l-r}, …, w_{l-1}` (sites `l-r-1, …, l-2` here). -/
def segW (r l : ℕ) (w : Config d L) : List (Fin d) := ((List.ofFn w).take (l - 1)).drop (l - 1 - r)

/-- Their reduced word. -/
def segRed (r l : ℕ) (w : Config d L) : List (Fin d) := red (segW r l w)

theorem segW_eq_ofFn {r l : ℕ} (hr : r ≤ l - 1) (hl : l - 1 ≤ L) (w : Config d L) :
    segW r l w = List.ofFn fun i : Fin r => w ⟨l - 1 - r + i, by omega⟩ := by
  unfold segW
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_take, List.getElem_ofFn]

theorem segW_succ {r l : ℕ} (hr : r + 2 ≤ l) (hl : l - 1 ≤ L) (w : Config d L) :
    segW (r + 1) l w = w ⟨l - 2 - r, by omega⟩ :: segW r l w := by
  rw [segW_eq_ofFn (by omega) hl, segW_eq_ofFn (by omega) hl, List.ofFn_succ]
  congr 1
  · congr 1; ext; simp; omega
  · congr 1; funext i; congr 1; ext; simp; omega

theorem segW_full {l : ℕ} (w : Config d L) : segW (l - 1) l w = (List.ofFn w).take (l - 1) := by
  simp [segW]

theorem segRed_full {l : ℕ} (w : Config d L) : segRed (l - 1) l w = stk w (l - 1) := by
  rw [segRed, segW_full]; rfl

/-- The reduced word of a segment of `r` letters has the law of `stk u r` for a uniform word `u`
of length `r`. -/
theorem avg_segRed (hd : 0 < d) {r l : ℕ} (hr : r ≤ l - 1) (hl : l - 1 ≤ L) (F : List (Fin d) → ℝ) :
    avg (fun w : Config d L => F (segRed r l w)) = avg (fun u : Config d r => F (stk u r)) := by
  let e : Fin r ↪ Fin L := ⟨fun i => ⟨l - 1 - r + i, by omega⟩, fun i i' h => by
    simp only [Fin.mk.injEq] at h; ext; omega⟩
  have := avg_comp_emb (d := d) hd e (fun u => F (stk u r))
  rw [← this]
  congr 1
  funext w
  rw [segRed, segW_eq_ofFn hr hl, stk, List.take_of_length_le (by simp)]
  rfl

/-! ### The local step `σ^{(r)}_l` -/

/-- `σ^{(r)}_l`: `-1` iff `w_l` is the last letter of `red(w_{l-r} ⋯ w_{l-1})` (the letter `0` if
this word is empty), `+1` otherwise (sites `l-r-1, …, l-1` here). -/
def sigN [NeZero d] (r l : ℕ) (w : Config d L) : ℝ :=
  if (List.ofFn w)[l - 1]? = some (tgt (segRed r l w)) then -1 else 1

/-- The step of the depth: `ς_j = -1` iff `w_j` is the last letter of `x_{j-1}`. -/
theorem stepS_eq {j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (w : Config d L) :
    stepS j w = if (stk w (j - 1)).getLast? = some (w ⟨j - 1, by omega⟩) then -1 else 1 := by
  unfold stepS dep
  have hs : stk w j = push (stk w (j - 1)) (w ⟨j - 1, by omega⟩) := by
    have := stk_succ w (show j - 1 < L by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  rw [hs]
  split_ifs with h
  · have := length_push_of_last h
    rw [← this]; push_cast; ring
  · rw [length_push_of_not_last h]; push_cast; ring

/-! ### The event `G_j` -/

/-- The event `G_j`: `R_{j-1} ≠ 0` and `|red(w_{j-r'} ⋯ w_{j-1})| ≥ 2` for `r ≤ r' ≤ j - 2`. -/
def twEv (r j : ℕ) (w : Config d L) : Prop :=
  dep w (j - 1) ≠ 0 ∧ ∀ r' ∈ Ico r (j - 1), 2 ≤ (segRed r' j w).length

instance (r j : ℕ) (w : Config d L) : Decidable (twEv r j w) := by
  unfold twEv; infer_instance

/-- `G_j` depends only on `w_1, …, w_{j-1}`. -/
theorem twEv_congr {r j : ℕ} {w w' : Config d L} (h : ∀ k : Fin L, k.val < j - 1 → w k = w' k) :
    twEv r j w ↔ twEv r j w' := by
  have hs : ∀ r', segW r' j w = segW r' j w' := by
    intro r'
    unfold segW
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn] at h1
    exact h _ (by simp; omega)
  have hd : dep w (j - 1) = dep w' (j - 1) := by
    unfold dep; rw [stk_congr_lt h]
  unfold twEv segRed
  simp only [hs, hd]

/-- On `G_j` the last letter of the reduced segment does not depend on its length. -/
theorem tgt_segRed_of_twEv [NeZero d] {r j : ℕ} (hjL : j - 1 ≤ L) (hrj : r ≤ j - 1)
    {w : Config d L} (hG : twEv r j w) : tgt (stk w (j - 1)) = tgt (segRed r j w) := by
  have key : ∀ k, r + k ≤ j - 1 → tgt (segRed (r + k) j w) = tgt (segRed r j w) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), segRed, ← add_assoc, segW_succ (by omega) hjL,
        tgt_red_cons _ (hG.2 (r + k) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))]
      rfl
  have := key (j - 1 - r) (by omega)
  rwa [show r + (j - 1 - r) = j - 1 by omega, segRed_full] at this

/-- **lem:twist (ii)**, the identity on `G_j`: `ς_j = σ^{(r)}_j`. -/
theorem stepS_eq_sigN [NeZero d] {r j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (hrj : r ≤ j - 1)
    {w : Config d L} (hG : twEv r j w) : stepS j w = sigN r j w := by
  rw [stepS_eq hj hjL, sigN, getLast?_eq_tgt (fun h => hG.1 (by simp [dep, h])),
    tgt_segRed_of_twEv (by omega) hrj hG]
  have : (List.ofFn w)[j - 1]? = some (w ⟨j - 1, by omega⟩) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
  rw [this]
  simp only [Option.some.injEq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The error of lem:twist (ii): `P(G_j^c) ≤ 28 (17/18)^r`. -/
def twErr (r : ℕ) : ℝ := 28 * (17 / 18) ^ r

theorem twErr_nonneg (r : ℕ) : 0 ≤ twErr r := by unfold twErr; positivity

/-- **lem:twist (ii)**, the probability of the event: `P(G_j^c) ≤ 28 (17/18)^r`. -/
theorem avg_not_twEv (hd : 3 ≤ d) {r j : ℕ} (hrj : r + 2 ≤ j) (hjL : j ≤ L) :
    avg (fun w : Config d L => if twEv r j w then (0 : ℝ) else 1) ≤ twErr r := by
  have hpt : ∀ w : Config d L, (if twEv r j w then (0 : ℝ) else 1) ≤
      (if dep w (j - 1) ≤ 0 then 1 else 0) +
        ∑ r' ∈ Ico r (j - 1), (if (segRed r' j w).length ≤ 1 then (1 : ℝ) else 0) := by
    intro w
    have h0 : 0 ≤ ∑ r' ∈ Ico r (j - 1), (if (segRed r' j w).length ≤ 1 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hb : 0 ≤ (if dep w (j - 1) ≤ 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hG : twEv r j w
    · rw [ite_eq_left hG]; positivity
    rw [ite_eq_right hG]
    by_cases h1 : dep w (j - 1) ≤ 0
    · rw [ite_eq_left h1]; linarith
    · rw [ite_eq_right h1, zero_add]
      have hdep : dep w (j - 1) ≠ 0 := fun h => h1 (le_of_eq h)
      have hn : ¬ ∀ r' ∈ Ico r (j - 1), 2 ≤ (segRed r' j w).length := fun h => hG ⟨hdep, h⟩
      push Not at hn
      obtain ⟨r', hr', hl⟩ := hn
      have hle := Finset.single_le_sum
        (f := fun r' => if (segRed r' j w).length ≤ 1 then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hr'
      have h1' : (segRed r' j w).length ≤ 1 := by omega
      simp only [h1', ite_true] at hle
      linarith
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_sum]
  have h1 := avg_dep_le_le (d := d) (L := L) hd (show j - 1 ≤ L by omega) 0
  have h2 : ∀ r' ∈ Ico r (j - 1), avg (fun w : Config d L =>
      if (segRed r' j w).length ≤ 1 then (1 : ℝ) else 0) ≤ 3 / 2 * (17 / 18) ^ r' := by
    intro r' hr'
    have hr'' := Finset.mem_Ico.1 hr'
    rw [avg_segRed (F := fun s => if s.length ≤ 1 then (1 : ℝ) else 0) (by omega) (by omega)
      (by omega)]
    have := avg_dep_le_le (d := d) (L := r') hd le_rfl 1
    exact le_of_eq_of_le rfl (this.trans (le_of_eq (by ring)))
  have hgeom : ∑ r' ∈ Ico r (j - 1), (3 / 2 : ℝ) * (17 / 18) ^ r' ≤ 27 * (17 / 18) ^ r := by
    have e : ∀ m, ∑ r' ∈ Ico r (r + m), (17 / 18 : ℝ) ^ r' = 18 * (17 / 18) ^ r * (1 - (17 / 18) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show r + (m + 1) = (r + m) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
          pow_add, pow_succ]
        ring
    rw [← Finset.mul_sum]
    obtain ⟨m, hm⟩ : ∃ m, j - 1 = r + m := ⟨j - 1 - r, by omega⟩
    rw [hm, e m]
    have : 0 ≤ (17 / 18 : ℝ) ^ m := by positivity
    have : 0 ≤ (17 / 18 : ℝ) ^ r := by positivity
    nlinarith
  have hfirst : (3 / 2 : ℝ) ^ 0 * (17 / 18) ^ (j - 1) ≤ (17 / 18) ^ r := by
    rw [pow_zero, one_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold twErr
  calc _ ≤ (3 / 2 : ℝ) ^ 0 * (17 / 18) ^ (j - 1) + ∑ r' ∈ Ico r (j - 1), 3 / 2 * (17 / 18) ^ r' :=
        add_le_add h1 (Finset.sum_le_sum h2)
    _ ≤ (17 / 18) ^ r + 27 * (17 / 18) ^ r := add_le_add hfirst hgeom
    _ = 28 * (17 / 18) ^ r := by ring

/-! ### The local twist and the norms -/

/-- `Δ^{(r)}_j(θ) = e^{-iθσ^{(r)}_j} e_j e^{iθσ^{(r)}_j} - e_j`. -/
def twistR [NeZero d] (r j : ℕ) (θ : ℝ) : Op d L :=
  dexp (fun w => -(θ * sigN r j w)) * bond (j - 1) * dexp (fun w => θ * sigN r j w) - bond (j - 1)

theorem hs_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι → ℝ) :
    hs (diagonal fun w => (h w : ℂ)) = ∑ w, h w ^ 2 := by
  rw [hs_eq_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w (fun w' _ hw' => by rw [diagonal_apply_ne _ (Ne.symm hw')]; simp)
    (by simp), diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **lem:twist (ii)**, the step: `‖ς_j - σ^{(r)}_j‖₂² ≤ 4 · 28 (17/18)^r`. -/
theorem n2_stepS_sub_sigN_sq [NeZero d] (hd : 3 ≤ d) {r j : ℕ} (hrj : r + 2 ≤ j) (hjL : j ≤ L) :
    TraceState.n2 (diagonal fun w : Config d L => ((stepS j w - sigN r j w : ℝ) : ℂ)) ^ 2 ≤
      4 * twErr r := by
  rw [TraceState.n2, Real.sq_sqrt (div_nonneg (hs_nonneg _) (by positivity)), hs_diagonal_real]
  have hpt : ∀ w : Config d L, (stepS j w - sigN r j w) ^ 2 ≤
      4 * (if twEv r j w then (0 : ℝ) else 1) := by
    intro w
    split_ifs with hG
    · rw [stepS_eq_sigN (by omega) hjL (by omega) hG]; simp
    · have h1 : stepS j w = -1 ∨ stepS j w = 1 := by
        rw [stepS_eq (by omega) hjL]; split_ifs <;> simp
      have h2 : sigN r j w = -1 ∨ sigN r j w = 1 := by unfold sigN; split_ifs <;> simp
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have := avg_mono hpt
  rw [avg_mul_left] at this
  have h2 := avg_not_twEv hd hrj hjL (L := L)
  unfold avg at this h2
  linarith

/-- The matrix elements of the difference of two diagonal conjugations. -/
theorem conj_dexp_sub_apply (f g : Config d L → ℝ) (B : Op d L) (w w' : Config d L) :
    (dexp (fun w => -f w) * B * dexp f - dexp (fun w => -g w) * B * dexp g) w w' =
      (Complex.exp (Complex.I * (f w' - f w)) - Complex.exp (Complex.I * (g w' - g w))) *
        B w w' := by
  rw [Matrix.sub_apply, conj_dexp_apply, conj_dexp_apply]; ring

/-- **lem:twist (ii)**, the twists: `‖Δ_j(θ) - Δ^{(r)}_j(θ)‖₂² ≤ 4d · 28 (17/18)^r` for
`r + 2 ≤ j ≤ L - 1`. -/
theorem n2_twistD_sub_twistR_sq [NeZero d] (hd : 3 ≤ d) {r j : ℕ} (hrj : r + 2 ≤ j)
    (hjL : j + 1 ≤ L) (θ : ℝ) :
    TraceState.n2 (twistD j θ - twistR r j θ : Op d L) ^ 2 ≤ 4 * d * twErr r := by
  rw [TraceState.n2, Real.sq_sqrt (div_nonneg (hs_nonneg _) (by positivity)), hs_eq_sum]
  have e : (twistD j θ - twistR r j θ : Op d L) =
      dexp (fun w => -(θ * stepS j w)) * bond (j - 1) * dexp (fun w => θ * stepS j w) -
        dexp (fun w => -(θ * sigN r j w)) * bond (j - 1) * dexp (fun w => θ * sigN r j w) := by
    unfold twistD twistR; abel
  rw [e]
  set X : Op d L :=
    dexp (fun w => -(θ * stepS j w)) * bond (j - 1) * dexp (fun w => θ * stepS j w) -
      dexp (fun w => -(θ * sigN r j w)) * bond (j - 1) * dexp (fun w => θ * sigN r j w) with hX
  have hl : j - 1 + 1 < L := by omega
  -- a row of the bond has squared norm at most `d`
  have hrow : ∀ w : Config d L, ∑ w', ‖(bond (j - 1) : Op d L) w w'‖ ^ 2 ≤ d := by
    intro w
    rw [bond_of_lt hl]
    have hij : (⟨j - 1, by omega⟩ : Fin L) ≠ ⟨j - 1 + 1, hl⟩ := by simp
    set T : Op d L := tl ⟨j - 1, by omega⟩ ⟨j - 1 + 1, hl⟩
    have hsq : ∀ w', ‖T w w'‖ ^ 2 = (T w w' * T w' w).re := by
      intro w'
      simp only [T]
      rw [tl_symm _ _ w' w, tl_apply]
      split_ifs <;> simp
    have h2 : ∑ w', (T w w' * T w' w) = (T * T) w w := by rw [Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun w' _ => hsq w', ← Complex.re_sum, h2, tl_mul_self hij,
      Matrix.smul_apply, tl_apply_self, smul_eq_mul]
    split_ifs <;> simp
  have hpt : ∀ w w' : Config d L, ‖X w w'‖ ^ 2 ≤ 4 * (if twEv r j w then (0 : ℝ) else 1) * ‖(bond (j - 1) : Op d L) w w'‖ ^ 2 := by
    intro w w'
    rw [hX, conj_dexp_sub_apply, norm_mul, mul_pow]
    by_cases hb : (bond (j - 1) : Op d L) w w' = 0
    · rw [hb]; simp
    obtain ⟨_, -, -, hag⟩ := bond_apply_ne_zero hb
    have hlt : ∀ k : Fin L, k.val < j - 1 → w k = w' k := fun k hk =>
      hag k (by intro h; rw [h] at hk; simp at hk) (by intro h; rw [h] at hk; simp at hk)
    split_ifs with hG
    · have hG' := (twEv_congr hlt).1 hG
      rw [stepS_eq_sigN (by omega) (by omega) (by omega) hG,
        stepS_eq_sigN (by omega) (by omega) (by omega) hG']
      simp
    · have : ‖Complex.exp (Complex.I * ↑(θ * stepS j w' - θ * stepS j w)) -
          Complex.exp (Complex.I * ↑(θ * sigN r j w' - θ * sigN r j w))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [mul_comm Complex.I, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I]
        norm_num
      have h0 : 0 ≤ ‖Complex.exp (Complex.I * ↑(θ * stepS j w' - θ * stepS j w)) -
          Complex.exp (Complex.I * ↑(θ * sigN r j w' - θ * sigN r j w))‖ := norm_nonneg _
      have hsq : ‖Complex.exp (Complex.I * ↑(θ * stepS j w' - θ * stepS j w)) -
          Complex.exp (Complex.I * ↑(θ * sigN r j w' - θ * sigN r j w))‖ ^ 2 ≤ 4 := by nlinarith
      push_cast at hsq ⊢
      nlinarith [sq_nonneg ‖(bond (j - 1) : Op d L) w w'‖]
  have hsum : ∑ w : Config d L, ∑ w', ‖X w w'‖ ^ 2 ≤
      ∑ w : Config d L, (4 * d) * (if twEv r j w then (0 : ℝ) else 1) := by
    refine Finset.sum_le_sum fun w _ => ?_
    calc _ ≤ ∑ w', 4 * (if twEv r j w then (0 : ℝ) else 1) * ‖(bond (j - 1) : Op d L) w w'‖ ^ 2 :=
          Finset.sum_le_sum fun w' _ => hpt w w'
      _ = 4 * (if twEv r j w then (0 : ℝ) else 1) * ∑ w', ‖(bond (j - 1) : Op d L) w w'‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 4 * (if twEv r j w then (0 : ℝ) else 1) * d :=
          mul_le_mul_of_nonneg_left (hrow w) (by split_ifs <;> norm_num)
      _ = _ := by ring
  have h2 := avg_not_twEv hd (show r + 2 ≤ j by omega) (show j ≤ L by omega) (L := L)
  unfold avg at h2
  rw [← Finset.mul_sum] at hsum
  have hdL : (0 : ℝ) < (d : ℝ) ^ L := pow_pos (by exact_mod_cast (show 0 < d by omega)) L
  rw [div_le_iff₀ hdL]
  rw [div_le_iff₀ hdL] at h2
  have hd0 : (0 : ℝ) ≤ 4 * d := by positivity
  nlinarith

end Kpz.Singlet
