import Kpz.Singlet.Height
import Kpz.Singlet.Transfer

/-!
# The height function and the two-measurement law (lem:height (iii), limit form)

On the open Temperley–Lieb chain of `2n` sites, the configuration `w` is measured, evolved for
the time `t` and measured again, giving `w'`; the pair has the law `p_t`
(`Kpz.Singlet.pairAvg`). With `F(x_l) = Σ_{y ≤ l} (-1)^y q̂_y` the staggered charge of the first
`l` sites (lem:staggered; `altSum q (stk w l)`), lem:height (iii) compares
`E_{p_t}[(F(x'_n) - F(x_{n+r}))²]` with `χ h_t(r)`, the height function of the infinite
singlet-projector chain (`Kpz.Singlet.height`).

* `hs_evo_diagonal_sub_diagonal`, `pairAvg_sq_sub_diagonal`: for real diagonal `f, g`,
  `E_{p_t}[(g(w') - f(w))²] = ‖τ_t(g) - f‖²` (normalized trace), the two-function form of
  eq:singlet-twomeas.
* `hs_gauge_cut`: the gauge of lem:alternating carries `τ_t(Σ_{i<n} X_i) - Σ_{i<m} X_i` of the
  singlet-projector chain to `τ_t(F(x_n)) - F(x_m)` of the Temperley–Lieb chain, for any two cuts.
* `qL_toNat_eq`: on the frame `[1-n, n]`, the charge left of the cut `n + r` is that left of the
  cut `n` plus `Q_r`.
* `tendsto_pairAvg_cut_sq`: **`E_{p_t}[(F(x'_n) - F(x_{n+r}))²] → χ h_t(r)` as `n → ∞`**, for
  every `r ∈ ℤ` and every real `t`.

The proof follows the manuscript: the expectation is `‖A_N(t) + α(𝖲^n Q_r)‖²`, and `A_N(t)`
converges to `∫_0^t τ_u(j_n) du` (`Kpz.Setting.Bond.tendsto_frameTransfer`), so the limit is
given by lem:height (ii). The rate `C √χ t e^{v_LR t - n}` of lem:height (iii) is not proved here:
the convergence of the open-chain dynamics to the infinite-chain dynamics is used in its
qualitative form.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix

namespace Kpz.Singlet

open Kpz.CurrentBound Kpz.Rows Kpz.Setting

/-! ### Two diagonal operators under the two-measurement law -/

section TwoDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The Hilbert–Schmidt norm is invariant under conjugation by a unitary. -/
theorem hs_conj_unitary {G : Matrix ι ι ℂ} (hG2 : Gᴴ * G = 1) (M : Matrix ι ι ℂ) :
    hs (G * M * Gᴴ) = hs M := by
  unfold hs
  have e : (G * M * Gᴴ)ᴴ * (G * M * Gᴴ) = G * (Mᴴ * M * Gᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gᴴ G, hG2, Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc, hG2, Matrix.mul_one]

/-- eq:singlet-twomeas for two real diagonal operators:
`‖τ_t(g) - f‖² = Σ_{w,w'} |⟨w|e^{itH}|w'⟩|² (g(w') - f(w))²`. -/
theorem hs_evo_diagonal_sub_diagonal (hH : Hᴴ = H) (t : ℝ) (f g : ι → ℝ) :
    hs (evo H t (diagonal fun w => (g w : ℂ)) - diagonal fun w => (f w : ℂ)) =
      ∑ w, ∑ w', tw H t w w' * (g w' - f w) ^ 2 := by
  set G : Matrix ι ι ℂ := diagonal fun w => (g w : ℂ) with hG
  set F : Matrix ι ι ℂ := diagonal fun w => (f w : ℂ) with hF
  have hGh : Gᴴ = G := by
    rw [hG, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun w => Complex.conj_ofReal (g w))
  have hFh : Fᴴ = F := by
    rw [hF, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun w => Complex.conj_ofReal (f w))
  have hEh : (evo H t G)ᴴ = evo H t G := by rw [evo_conjTranspose hH, hGh]
  have hdiag : ∀ h : ι → ℝ, hs (diagonal fun w => (h w : ℂ)) = ∑ w, h w ^ 2 := by
    intro h
    rw [hs_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single w]
    · rw [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro w' _ h'; rw [Matrix.diagonal_apply_ne _ h'.symm]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hcross : (trace (F * evo H t G)).re = ∑ w, ∑ w', tw H t w w' * (f w * g w') := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.diag_apply, hF, Matrix.diagonal_mul, evo_diagonal_apply_self hH, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hexp : hs (evo H t G - F) = hs (evo H t G) - 2 * (trace (F * evo H t G)).re + hs F := by
    unfold hs
    rw [Matrix.conjTranspose_sub, hEh, hFh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [Matrix.trace_mul_comm (evo H t G) F]
    ring
  rw [hexp, hs_evo hH, hG, hF, hdiag, hdiag, ← hG, ← hF, hcross]
  have h1 : ∑ w, ∑ w', tw H t w w' * (g w' - f w) ^ 2 =
      ∑ w, ∑ w', tw H t w w' * g w' ^ 2 - 2 * ∑ w, ∑ w', tw H t w w' * (f w * g w') +
        ∑ w, ∑ w', tw H t w w' * f w ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w' _ => ?_
    ring
  have h2 : ∑ w, ∑ w', tw H t w w' * g w' ^ 2 = ∑ w, g w ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← Finset.sum_mul, sum_tw_left hH, one_mul]
  have h3 : ∑ w, ∑ w', tw H t w w' * f w ^ 2 = ∑ w, f w ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, sum_tw_right hH, one_mul]
  rw [h1, h2, h3]

end TwoDiagonal

variable {d L : ℕ}

/-- eq:singlet-twomeas for two real diagonal operators, as a mean over the two-measurement law:
`E_{p_t}[(g(w') - f(w))²] = ‖τ_t(g) - f‖²/d^L`. -/
theorem pairAvg_sq_sub_diagonal (t : ℝ) (f g : Config d L → ℝ) :
    pairAvg t (fun w w' => (g w' - f w) ^ 2) =
      hs (evo (tlH d L) t (diagonal fun w => (g w : ℂ)) - diagonal fun w => (f w : ℂ)) /
        (d : ℝ) ^ L := by
  unfold pairAvg
  rw [hs_evo_diagonal_sub_diagonal tlH_conjTranspose]

/-- The gauge of lem:alternating for two cuts: the Hilbert–Schmidt norm of
`τ_t(Σ_{i<n} X_i) - Σ_{i<m} X_i` on the singlet-projector chain equals that of
`τ_t(F(x_n)) - F(x_m)` on the Temperley–Lieb chain. -/
theorem hs_gauge_cut {J X W : Matrix (Fin d) (Fin d) ℂ} {q : Fin d → ℝ}
    (hJ1 : J * Jᴴ = 1) (hW1 : Wᴴ * W = 1) (hX : Xᵀ * J = -(J * X))
    (hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ)) (n m : ℕ) (t : ℝ) :
    hs (evo (tlH d L) t (stagCharge q n) - stagCharge q m) =
      hs (evo (hamiltonian J L) t (∑ i : Fin L, if i.val < n then siteOp i X else 0) -
        ∑ i : Fin L, if i.val < m then siteOp i X else 0) := by
  set G : Op d L := gaugeG J W L
  have hG1 : G * Gᴴ = 1 := gaugeG_unitary hJ1 hW1 _
  have hG2 : Gᴴ * G = 1 := mul_eq_one_comm.1 hG1
  have e : G * (evo (hamiltonian J L) t (∑ i : Fin L, if i.val < n then siteOp i X else 0) -
      ∑ i : Fin L, if i.val < m then siteOp i X else 0) * Gᴴ =
        evo (tlH d L) t (stagCharge q n) - stagCharge q m := by
    rw [Matrix.mul_sub, Matrix.sub_mul, conj_evo hG1 hG2, gauge_hamiltonian hJ1 hW1,
      gauge_charge hJ1 hW1 hX hD n, gauge_charge hJ1 hW1 hX hD m]
  rw [← e, hs_conj_unitary hG2]

/-! ### Charges left of a cut -/

variable [NeZero d]

/-- The charge of the first `m` sites of the frame `[b, b+L)` is `Σ_{b ≤ x < b+m} X_x`. -/
theorem emb_cutSum (X : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) {L m : ℕ} (hm : m ≤ L) :
    Setting.emb b L (∑ i : Fin L, if i.val < m then siteOp i X else 0) = qL X b m := by
  unfold qL
  rw [Setting.emb_sum]
  have h : ∀ i : Fin L, Setting.emb b L (if (i : ℕ) < m then siteOp i X else 0)
      = if (i : ℕ) < m then qv X (b + ((i : ℕ) : ℤ)) else 0 := by
    intro i
    split_ifs
    · exact emb_loc b i X
    · exact Rows.emb_zero _ _
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then qv X (b + (i : ℤ)) else 0) L,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma qL_add_nat (X : Matrix (Fin d) (Fin d) ℂ) (n k : ℕ) :
    qL X (1 - (n : ℤ)) (n + k) = qL X (1 - (n : ℤ)) n + cutCharge X k := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.cast_zero, cutCharge_zero, add_zero]
  | succ k ih =>
    have e := cutCharge_eq_sub_one_add X ((k + 1 : ℕ) : ℤ)
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring] at e
    unfold qL at ih ⊢
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih, e,
      show 1 - (n : ℤ) + ((n + k : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    abel

lemma qL_sub_nat (X : Matrix (Fin d) (Fin d) ℂ) {n k : ℕ} (hk : k ≤ n) :
    qL X (1 - (n : ℤ)) (n - k) = qL X (1 - (n : ℤ)) n + cutCharge X (-(k : ℤ)) := by
  induction k with
  | zero => rw [Nat.sub_zero, Nat.cast_zero, neg_zero, cutCharge_zero, add_zero]
  | succ k ih =>
    have ih' := ih (by omega)
    have e := cutCharge_eq_sub_one_add X (-(k : ℤ))
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at e
    have hs : n - k = (n - (k + 1)) + 1 := by omega
    unfold qL at ih' ⊢
    rw [hs, Finset.sum_range_succ,
      show 1 - (n : ℤ) + ((n - (k + 1) : ℕ) : ℤ) = -(k : ℤ) by push_cast [show k + 1 ≤ n by omega]; ring,
      e] at ih'
    have := congrArg (fun v => v - qv X (-(k : ℤ))) ih'
    simp only [add_sub_cancel_right] at this
    rw [this]
    abel

/-- On the frame `[1-n, n]`, the charge left of the cut `n + r` is the charge left of the cut `n`
plus `Q_r`, for `|r| ≤ n`. -/
theorem qL_toNat_eq (X : Matrix (Fin d) (Fin d) ℂ) {n : ℕ} {r : ℤ} (hr : r.natAbs ≤ n) :
    qL X (1 - (n : ℤ)) ((n : ℤ) + r).toNat = qL X (1 - (n : ℤ)) n + cutCharge X r := by
  rcases le_or_gt 0 r with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show ((n : ℤ) + (k : ℤ)).toNat = n + k by omega]
    exact qL_add_nat X n k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = -(k : ℤ) := ⟨r.natAbs, by omega⟩
    subst hk
    rw [show ((n : ℤ) + -(k : ℤ)).toNat = n - k by omega]
    exact qL_sub_nat X (by omega)

/-! ### lem:height (iii) -/

/-- **lem:height (iii), limit form.** Let `J` be unitary, `X ≠ 0` Hermitian with `Xᵀ J = -J X`,
`W` a unitary with `W* X W = diag(q)`, and on the open Temperley–Lieb chain of `2n` sites let
`(w, w')` have the two-measurement law `p_t` and `F(x_l) = Σ_{y ≤ l} (-1)^y q_y` (lem:staggered).
Then for every real `t` and every `r ∈ ℤ`,

  `E_{p_t}[(F(x'_n) - F(x_{n+r}))²] → χ h_t(r)`   as `n → ∞`,

where `h_t` is the height function of the infinite singlet-projector chain. -/
theorem tendsto_pairAvg_cut_sq {J X W : Matrix (Fin d) (Fin d) ℂ} {q : Fin d → ℝ}
    (hJ : J ∈ unitaryGroup (Fin d) ℂ) (hW1 : Wᴴ * W = 1) (hXh : Xᴴ = X) (hX0 : X ≠ 0)
    (hX : Xᵀ * J = -(J * X)) (hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ)) (t : ℝ) (r : ℤ) :
    Tendsto (fun n : ℕ => pairAvg (d := d) (L := 2 * n) t
        (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + r).toNat)) ^ 2))
      atTop (𝓝 (susceptibility X * height (sBond J) X t r)) := by
  have hJ1 : J * Jᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 hJ
    rwa [star_eq_conjTranspose] at this
  have hc := sBond_conserves J X hXh hX
  have htr := trace_eq_zero_of_skew hJ hX
  rw [susceptibility_eq_chi, ← norm_Nt_add_cutCharge_sq (sBond J) hc hXh hX0 htr t r]
  have hlim := ((((sBond J).tendsto_frameTransfer (q := X) t).add_const
    (cutCharge X r)).norm).pow 2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (r.natAbs + 1)] with n hn
  have hmL : ((n : ℤ) + r).toNat ≤ 2 * n := by omega
  have hnL : n ≤ 2 * n := by omega
  -- the expectation as a Hilbert–Schmidt norm in the Temperley–Lieb picture
  have k1 : pairAvg (d := d) (L := 2 * n) t
      (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + r).toNat)) ^ 2) =
        hs (evo (tlH d (2 * n)) t (stagCharge q n) - stagCharge q ((n : ℤ) + r).toNat) /
          (d : ℝ) ^ (2 * n) := by
    rw [stagCharge_eq_diagonal q hnL, stagCharge_eq_diagonal q hmL]
    exact pairAvg_sq_sub_diagonal t (fun w => altSum q (stk w ((n : ℤ) + r).toNat))
      (fun w => altSum q (stk w n))
  -- the gauge to the singlet-projector chain, and the frame `[1-n, n]`
  set M : Op d (2 * n) := evo (hamiltonian J (2 * n)) t
      (∑ i : Fin (2 * n), if i.val < n then siteOp i X else 0) -
    ∑ i : Fin (2 * n), if i.val < ((n : ℤ) + r).toNat then siteOp i X else 0 with hM
  have k2 : hs M / (d : ℝ) ^ (2 * n) = ‖Setting.emb (1 - (n : ℤ)) (2 * n) M‖ ^ 2 := by
    have h0 : 0 ≤ hs M / (d : ℝ) ^ (2 * n) := div_nonneg (by rw [hs_eq_sum]; positivity)
      (by positivity)
    rw [norm_emb, nrmA]
    exact (Real.sq_sqrt h0).symm
  have k3 : Setting.emb (1 - (n : ℤ)) (2 * n) M =
      -((sBond J).frameTransfer X (1 - n) (2 * n) t + cutCharge X r) := by
    rw [hM, Setting.emb_sub, ← HZ_sBond J (1 - (n : ℤ)) (2 * n), (sBond J).emb_evo,
      emb_cutSum X _ hnL, emb_cutSum X _ hmL, qL_toNat_eq X (by omega),
      (sBond J).frameTransfer_eq hc (by omega) t]
    abel
  rw [k1, hs_gauge_cut hJ1 hW1 hX hD, ← hM, k2, k3, norm_neg]

/-! ### Reflection of the open chain and the evenness of `h_t` and `c_t` -/

section Reflection

/-- The reflection `w ↦ (w_{L-1-i})_i` of the configurations of the open chain. -/
def revCfg (d L : ℕ) : Equiv.Perm (Config d L) where
  toFun w := fun i => w (Fin.rev i)
  invFun w := fun i => w (Fin.rev i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

lemma revCfg_apply (w : Config d L) (i : Fin L) : revCfg d L w i = w (Fin.rev i) := rfl

theorem tl_revCfg (i j : Fin L) (w w' : Config d L) :
    tl i j (revCfg d L w) (revCfg d L w') = tl (Fin.rev i) (Fin.rev j) w w' := by
  rw [tl_apply, tl_apply]
  have hA : AgreeOff (revCfg d L w) (revCfg d L w') i j ↔
      AgreeOff w w' (Fin.rev i) (Fin.rev j) := by
    constructor
    · intro h k hki hkj
      have := h (Fin.rev k) (fun e => hki (by rw [← e, Fin.rev_rev]))
        (fun e => hkj (by rw [← e, Fin.rev_rev]))
      simpa only [revCfg_apply, Fin.rev_rev] using this
    · intro h k hki hkj
      exact h (Fin.rev k) (fun e => hki (Fin.rev_injective e)) (fun e => hkj (Fin.rev_injective e))
  simp only [revCfg_apply, hA]

/-- The Temperley–Lieb Hamiltonian of the open chain is invariant under the reflection. -/
theorem tlH_submatrix_revCfg : (tlH d L).submatrix (revCfg d L) (revCfg d L) = tlH d L := by
  ext w w'
  rw [Matrix.submatrix_apply]
  unfold tlH
  rw [Matrix.sum_apply, Matrix.sum_apply]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  have hlast : ∀ v v' : Config d (M + 1), (bond M : Op d (M + 1)) v v' = 0 := by
    intro v v'; rw [bond_of_ge (by omega)]; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hlast, hlast, add_zero, add_zero,
    ← Finset.sum_range_reflect (fun l => (bond l : Op d (M + 1)) w w') M]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  rw [bond_of_lt (show l + 1 < M + 1 by omega), bond_of_lt (show M - 1 - l + 1 < M + 1 by omega),
    tl_revCfg, tl_comm_sites]
  congr 1 <;> ext <;> simp only [Fin.val_rev] <;> omega

/-- The two-measurement law is invariant under the reflection of both configurations. -/
theorem pairAvg_revCfg (t : ℝ) (f : Config d L → Config d L → ℝ) :
    pairAvg t f = pairAvg t (fun w w' => f (revCfg d L w) (revCfg d L w')) := by
  unfold pairAvg
  congr 1
  rw [← Equiv.sum_comp (revCfg d L)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Equiv.sum_comp (revCfg d L)]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [tw_perm (revCfg d L) tlH_submatrix_revCfg]

lemma neg_one_pow_of_add (a j m : ℕ) (h : a + j + 1 = 2 * m) :
    (-1 : ℝ) ^ a = -(-1 : ℝ) ^ j := by
  have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ j = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨m - 1, by omega⟩
  rcases neg_one_pow_eq_or ℝ j with h2 | h2 <;> rw [h2] at h1 ⊢ <;> linarith

/-- Under the reflection, the staggered charge of the first `l` sites of the chain of `2n` sites
becomes minus the staggered charge of the last `l` sites:
`F_l(Rw) = -(F_{2n}(w) - F_{2n-l}(w))`. -/
theorem altSum_stk_revCfg (q : Fin d → ℝ) {n l : ℕ} (hl : l ≤ 2 * n) (w : Config d (2 * n)) :
    altSum q (stk (revCfg d (2 * n) w) l) =
      -(altSum q (stk w (2 * n)) - altSum q (stk w (2 * n - l))) := by
  rw [altSum_stk q _ hl, altSum_stk q w le_rfl, altSum_stk q w (by omega),
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, revCfg_apply, Fin.rev_rev, Fin.val_rev]
  have hj := j.isLt
  by_cases h1 : 2 * n - (j.val + 1) < l
  · rw [ite_eq_left h1, ite_eq_left (show j.val < 2 * n by omega),
      ite_eq_right (show ¬ j.val < 2 * n - l by omega),
      neg_one_pow_of_add (2 * n - (j.val + 1)) j.val n (by omega)]
    ring
  · rw [ite_eq_right h1, ite_eq_left (show j.val < 2 * n by omega),
      ite_eq_left (show j.val < 2 * n - l by omega)]
    ring

end Reflection

/-- The two-measurement expectations at the cuts `n + r` and `n - r` agree, by the reflection of
the open chain of `2n` sites and the conservation of the total staggered charge. -/
theorem pairAvg_cut_neg (q : Fin d → ℝ) {n : ℕ} {r : ℤ} (hr : r.natAbs ≤ n) (t : ℝ) :
    pairAvg (d := d) (L := 2 * n) t
        (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + r).toNat)) ^ 2) =
      pairAvg (d := d) (L := 2 * n) t
        (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + -r).toNat)) ^ 2) := by
  rw [pairAvg_revCfg]
  have hcomm := tlH_commute_diagonal_last (d := d) (L := 2 * n)
    (fun y => ((altSum q y : ℝ) : ℂ)) (le_refl (2 * n))
  refine pairAvg_congr_of_commute hcomm t fun w w' hD => ?_
  have hD' : altSum q (stk w (2 * n)) = altSum q (stk w' (2 * n)) := Complex.ofReal_injective hD
  rw [altSum_stk_revCfg q (by omega), altSum_stk_revCfg q (by omega),
    show 2 * n - n = n by omega, show 2 * n - ((n : ℤ) + r).toNat = ((n : ℤ) + -r).toNat by omega,
    hD']
  ring

/-- **lem:height (i), second identity, for the singlet-projector chain**: for every unitary `J`
and every Hermitian `X ≠ 0` with `Xᵀ J = -J X`, `h_t(-r) = h_t(r)` for all `t` and `r`. -/
theorem singlet_height_neg {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hXh : Xᴴ = X) (hX0 : X ≠ 0) (hX : Xᵀ * J = -(J * X)) (t : ℝ) (r : ℤ) :
    height (sBond J) X t (-r) = height (sBond J) X t r := by
  obtain ⟨W, q, hW1, hspec⟩ := exists_diagonalization hXh
  have hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ) := by
    conv_lhs => rw [hspec]
    calc Wᴴ * (W * (diagonal fun a => (q a : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * (diagonal fun a => (q a : ℂ)) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
  have h1 := tendsto_pairAvg_cut_sq hJ hW1 hXh hX0 hX hD t r
  have h2 := tendsto_pairAvg_cut_sq hJ hW1 hXh hX0 hX hD t (-r)
  have h3 : Tendsto (fun n : ℕ => pairAvg (d := d) (L := 2 * n) t
        (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + r).toNat)) ^ 2))
      atTop (𝓝 (susceptibility X * height (sBond J) X t (-r))) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop r.natAbs] with n hn
    exact (pairAvg_cut_neg q hn t).symm
  have h4 := tendsto_nhds_unique h3 h1
  have hχ : 0 < susceptibility X := chi_pos hXh hX0
  exact mul_left_cancel₀ hχ.ne' h4

/-- **The charge correlation of the singlet-projector chain is even**: `c_t(-x) = c_t(x)`
(used in lem:height (i), from the reflection of the picture of lem:alternating). -/
theorem singlet_ct_neg {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hXh : Xᴴ = X) (hX0 : X ≠ 0) (hX : Xᵀ * J = -(J * X)) (t : ℝ) (x : ℤ) :
    (sBond J).ct X t (-x) = (sBond J).ct X t x := by
  have hc := sBond_conserves J X hXh hX
  have htr := trace_eq_zero_of_skew hJ hX
  have e1 := height_second_diff (sBond J) hc hXh hX0 htr t x
  have e2 := height_second_diff (sBond J) hc hXh hX0 htr t (-x)
  have hev := singlet_height_neg hJ hXh hX0 hX t
  rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, hev, hev, hev] at e2
  linarith

end Kpz.Singlet
