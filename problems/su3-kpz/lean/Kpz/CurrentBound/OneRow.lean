import Kpz.Fibre.Overlap
import Kpz.Rows.Merge
import Kpz.Rows.GateRow

/-!
# lem:column, cor:mixed and prop:one-row in the fibre

For `o ∈ 𝒦_f` local and the current fibre `x_k = e^{ik} 𝖲^{-1}𝗑`, the compressions are

  `⟨J o, T_s^n J 𝖲^{-1}𝗑⟩ = a_{-1} + ζ a_0 + ζ f(ζ)`,  `ζ = r e^{-ik}`,
  `a_m = ⟨o, T_s^n 𝖲^m 𝗑⟩`,  `f(ζ) = Σ_{m≥1} a_m ζ^m`

(`wf_pow_xa`; the coefficients `a_m`, `m ≤ -2`, vanish).  So every bound for
`|a_{-1}| + |a_0| + |f(ζ)|` on the open disc is a bound for `⟨o, T_s(k)^n x_k⟩` at **every** `k`
(`norm_inner_pow_xk_le`); no boundary values and no null sets are involved
(compare lem:column and rem:uniform-null).

* `column_fib`: lem:column in fibre form (the Abel formula is `Kpz.Rows.Gate.wf_pow_anchor`).
* `mixed_fib`: cor:mixed in fibre form.
* `one_row_fib`: **field `one_row`** (eq:one-row-datum) at every `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.CurrentBound

open Kpz.Fibre Kpz.Rows Kpz.Setting

open Kpz.Lax

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### The matrix of a local vector of `𝒦_f` -/

lemma cf_ptrLeft {r : ℕ} (M : Matrix (Cfg d r) (Cfg d r) ℂ) (v : Fin r → Lt d) :
    ∀ k : ℕ, k ≤ r → cf v (Kpz.CurrentBound.ptrLeft M k)
      = if (∀ i : Fin r, i.val < k → v i = 0) then cf v M else 0
  | 0, _ => by
    rw [if_pos (fun i hi => absurd hi (Nat.not_lt_zero _))]; rfl
  | k + 1, hk => by
    have hk' : k < r := hk
    rw [Kpz.CurrentBound.ptrLeft_succ M k hk', cf_ptr, cf_ptrLeft M v k hk'.le]
    by_cases h1 : v ⟨k, hk'⟩ = 0
    · rw [if_pos h1]
      by_cases h2 : ∀ i : Fin r, i.val < k → v i = 0
      · rw [if_pos h2, if_pos]
        intro i hi
        by_cases hik : i.val < k
        · exact h2 i hik
        · have : i = ⟨k, hk'⟩ := Fin.ext (by show i.val = k; omega)
          rw [this]; exact h1
      · rw [if_neg h2, if_neg]
        exact fun h => h2 fun i hi => h i (Nat.lt_succ_of_lt hi)
    · rw [if_neg h1, if_neg]
      exact fun h => h1 (h ⟨k, hk'⟩ (Nat.lt_succ_self k))

lemma cf_zero' {r : ℕ} (v : Fin r → Lt d) : cf v (0 : Matrix (Cfg d r) (Cfg d r) ℂ) = 0 :=
  (cfL v).map_zero

/-- Every word of a vector of `𝒦_f` has a traceless letter at the site `0`: the partial trace
over the last site of its matrix on `[-R, 0]` vanishes. -/
theorem ptr_last_toMat {R : ℕ} {o : Hs d} (ho : o ∈ Kf d) :
    (siteMU (Fin.last R)).ptr (toMat (-(R : ℤ)) (R + 1) o) = 0 := by
  refine ext_cf fun v => ?_
  rw [cf_ptr, cf_zero']
  split_ifs with h
  · rw [cf_toMat]
    refine ho _ fun hA => hA.1 ?_
    have := wd_apply_add (-(R : ℤ)) v (Fin.last R)
    rw [Fin.val_last, neg_add_cancel] at this
    rw [this, h]
  · rfl

/-- A word on `[-R, 0]` whose letters at the sites `< 0` are trivial is a one-site word. -/
lemma wd_single {R : ℕ} (v : Fin (R + 1) → Lt d) (h : ∀ i : Fin (R + 1), i.val < R → v i = 0) :
    wd (-(R : ℤ)) v = Finsupp.single 0 (v (Fin.last R)) := by
  refine Finsupp.ext fun x => ?_
  by_cases hx : -(R : ℤ) ≤ x ∧ x < -(R : ℤ) + ((R + 1 : ℕ) : ℤ)
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (R + 1), x = -(R : ℤ) + j :=
      ⟨⟨(x + R).toNat, by push_cast at hx; omega⟩, by simp; push_cast at hx; omega⟩
    rw [wd_apply_add]
    by_cases hj : j.val < R
    · rw [h j hj, Finsupp.single_eq_of_ne (by omega)]
    · have : j = Fin.last R := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      rw [this, Fin.val_last, neg_add_cancel, Finsupp.single_eq_same]
  · rw [wd_apply_out _ _ hx, Finsupp.single_eq_of_ne (by push_cast at hx; omega)]

/-- A vector of `𝒦_f` without one-site part: the partial trace of its matrix over the sites
`-R, …, -1` vanishes. -/
theorem ptrLeft_toMat {R : ℕ} {o : Hs d} (ho : o ∈ Kf d) (h1 : NoOneSite 0 o) :
    Kpz.CurrentBound.ptrLeft (toMat (-(R : ℤ)) (R + 1) o) R = 0 := by
  refine ext_cf fun v => ?_
  rw [cf_ptrLeft _ v R (Nat.le_succ R), cf_zero']
  split_ifs with h
  · rw [cf_toMat, wd_single v h]
    by_cases hb : v (Fin.last R) = 0
    · rw [hb, Finsupp.single_zero]; exact Kf_le_H0 ho
    · exact h1 _ hb
  · rfl

/-! ### The Abel formula for `⟨o, T^n x_k⟩`

For the row of any gate this is `Kpz.Rows.Gate.wf_pow_anchor` and
`Kpz.Rows.Gate.norm_inner_pow_anchor_le`; here `X = 𝗑` and `x_k = e^{ik} 𝖲^{-1}𝗑` (`coe_xk`). -/

/-- A bound for the compressions up to a convergent correction bounds the matrix element of the
fibre up to the limit of the correction. -/
lemma norm_inner_fibOp_sub_le {M : Hs d →L[ℂ] Hs d} {k : ℝ} {a b : Kf d} {c : ℝ → ℂ} {L : ℂ}
    {C : ℝ} (hc : Tendsto c (𝓝[<] 1) (𝓝 L))
    (h : ∀ r : ℝ, 0 < r → r < 1 → ‖wf M k (a : Hs d) (b : Hs d) r - c r‖ ≤ C) :
    ‖⟪a, fibOp M k b⟫_ℂ - L‖ ≤ C := by
  rw [inner_fibOp]
  have ht := (tendsto_ulim (bdd_wf M k a.2 b.2)).sub (hc.mono_left UF_le)
  refine le_of_tendsto ht.norm (Filter.Eventually.filter_mono UF_le ?_)
  filter_upwards [ev_unit] with r hr using h r hr.1 hr.2

lemma wf_xk (M : Hs d →L[ℂ] Hs d) (k : ℝ) (o : Kf d) (r : ℝ) :
    wf M k (o : Hs d) (xk q k : Kf d) r
      = Fibre.ph k 1 * ⟪Jz k r (o : Hs d), M (Jz k r (Sh (-1) (xv q)))⟫_ℂ := by
  unfold wf
  rw [coe_xk, map_smul, map_smul, inner_smul_right]
  rfl

section published

variable (hd : 2 ≤ d)
include hd

/-- **Disc bounds are fibre bounds, at every `k`** (`Kpz.Rows.Gate.norm_inner_pow_anchor_le` for
the zero-rapidity row): if for every `ζ` in the open unit disc
`|a_{-1}| + |a_0| + |Σ_{m≥1} a_m ζ^m| ≤ C` with `a_m = ⟨o, T_s^n 𝖲^m 𝗑⟩`, then
`|⟨o, T_s(k)^n x_k⟩| ≤ C`. -/
theorem norm_inner_pow_xk_le {s : ℕ} (hs : 1 ≤ s) (k : ℝ) (n : ℕ) {o : Kf d} {C : ℝ}
    (h : ∀ ζ : ℂ, ‖ζ‖ < 1 → ∃ g : ℂ,
      HasSum (fun m : ℕ => ⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh ((m + 1 : ℕ) : ℤ) (xv q))⟫_ℂ
        * ζ ^ (m + 1)) g ∧
      ‖⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ‖
        + ‖⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh ((0 : ℕ) : ℤ) (xv q))⟫_ℂ‖ + ‖g‖ ≤ C) :
    ‖⟪o, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ‖ ≤ C :=
  (symGate s 0).norm_inner_pow_anchor_le k (fibred_row hd hs k) n (xv_mem_HL q) (coe_xk k) h

/-- **lem:column in fibre form**, at every `k`: for `o ∈ 𝒦_f` supported in `[-R, 0]` without
one-site part, `⟨o, T_s(k)^n x_k⟩ = e^{ik}(a_{-1} + e^{-ik} a_0) + ρ` with
`|ρ| ≤ 2√(2R) α_n ‖o‖` (`ρ` is the boundary value of the colligation series of lem:column). -/
theorem column_fib (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ} (hs : 1 ≤ s)
    {R : ℕ} {o : Kf d} (ho : (o : Hs d) ∈ HL (Iv (-(R : ℤ)) (R + 1)))
    (h1 : NoOneSite 0 (o : Hs d)) (n : ℕ) (k : ℝ) :
    ‖⟪o, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ
        - Fibre.ph k 1 * (⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ
          + Complex.exp (-(k : ℂ) * Complex.I)
            * ⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh ((0 : ℕ) : ℤ) (xv q))⟫_ℂ)‖
      ≤ 2 * Real.sqrt (2 * R) * alpha d s n * ‖o‖ := by
  unfold Kpz.Rows.Gate.Tf
  rw [← fibOp_pow (fibred_row hd hs k) n]
  have hemb := emb_eq_of_mem ho
  have hnrm : nrmA (toMat (-(R : ℤ)) (R + 1) (o : Hs d)) = ‖o‖ := by
    rw [← norm_emb (-(R : ℤ)), hemb]; rfl
  refine norm_inner_fibOp_sub_le
    (c := fun r => Fibre.ph k 1 * (⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ
      + zk k r * ⟪(o : Hs d), ((symGate s 0).Trow ^ n) (Sh ((0 : ℕ) : ℤ) (xv q))⟫_ℂ))
    (tendsto_const_nhds.mul (tendsto_const_nhds.add ((tendsto_zk k).mul_const _)))
    fun r h0 h1' => ?_
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0.le]; exact h1'
  obtain ⟨g, hg, hb⟩ := Kpz.Rows.column_disc hd hqH hq0 hq s n R
    (toMat (-(R : ℤ)) (R + 1) (o : Hs d)) (ptr_last_toMat o.2) (ptrLeft_toMat o.2 h1) hζ
  rw [hemb] at hg
  rw [wf_xk, (symGate s 0).wf_pow_anchor n k o.2 (xv_mem_HL q) h0 h1' hg, ← mul_sub, norm_mul,
    Fibre.norm_ph, one_mul,
    add_sub_cancel_left, norm_mul, ← hnrm]
  exact (mul_le_of_le_one_left (norm_nonneg _) hζ.le).trans hb

/-- **cor:mixed in fibre form**, at every `k`: for `o ∈ 𝒦_f` supported in `[-R, 0]`
without one-site part, under the hypotheses of prop:block for `r = R + 2`,
`|⟨o, T_s(k)^n x_k⟩| ≤ ‖o‖ (2√2 ρ_d^n + 2√2 C_blk √r λ^{J/2} + 2√(2R) α_n)`. -/
theorem mixed_fib (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s J R : ℕ} (hs : 1 ≤ s)
    (hJ : 2 ≤ J) (hR : 1 ≤ R) (hlam : lamB d (R + 2) s J ≤ eps0B d)
    (hJs : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d)
    {o : Kf d} (ho : (o : Hs d) ∈ HL (Iv (-(R : ℤ)) (R + 1)))
    (h1 : NoOneSite 0 (o : Hs d)) (n : ℕ) (k : ℝ) :
    ‖⟪o, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ‖
      ≤ ‖o‖ * (2 * Real.sqrt 2 * rho d ^ n
          + 2 * Real.sqrt 2 * CblkB d * Real.sqrt ((R + 2 : ℕ) : ℝ)
            * lamB d (R + 2) s J ^ ((J : ℝ) / 2)
          + 2 * Real.sqrt (2 * R) * alpha d s n) := by
  have hemb := emb_eq_of_mem ho
  have hnrm : nrmA (toMat (-(R : ℤ)) (R + 1) (o : Hs d)) = ‖o‖ := by
    rw [← norm_emb (-(R : ℤ)), hemb]; rfl
  refine norm_inner_pow_xk_le hd hs k n fun ζ hζ => ?_
  obtain ⟨g, hg, hb⟩ := Kpz.Rows.mixed_disc hd hJ hR hlam hJs hqH hq0 hq
    (toMat (-(R : ℤ)) (R + 1) (o : Hs d)) (ptr_last_toMat o.2) (ptrLeft_toMat o.2 h1) n hζ
  rw [hemb, hnrm] at hb
  rw [hemb] at hg
  exact ⟨g, hg, hb⟩

/-- The anchored current as an element of `𝒦_f`. -/
def xak (q : Matrix (Fin d) (Fin d) ℂ) : Kf d := ⟨Fibre.xa q, xa_mem⟩

omit hd in
lemma xk_eq (k : ℝ) : xk q k = Fibre.ph k 1 • xak q := Subtype.ext (coe_xk k)

omit hd in
lemma xa_noOneSite : NoOneSite 0 (Fibre.xa q) := by
  intro l hl
  unfold Fibre.xa
  rw [Sh_apply, neg_neg, xv_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have h : shW 1 (Finsupp.single (0 : ℤ) l) = Finsupp.single (1 : ℤ) l := by
    refine Finsupp.ext fun x => ?_
    rw [shW_apply]
    by_cases hx : x = 1
    · subst hx; simp
    · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]
  rw [h, jv_noOneSite 0 1 l hl, mul_zero]

omit hd in
lemma xa_eq_emb : Fibre.xa q = emb (-((1 : ℕ) : ℤ)) (1 + 1) (xcur q 0 1) := by
  unfold Fibre.xa xv; rw [Sh_emb]; rfl

/-- **Field `one_row`** (eq:one-row-datum; prop:one-row), at every `k`. -/
theorem one_row_fib (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s n : ℕ}
    (hs0 : Kpz.CurrentBound.s0 d ≤ s) (hs : 1 ≤ s) (k : ℝ) :
    ‖⟪xk q k, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ‖ ≤ 4 * rho d ^ n + 8 * alpha d s n := by
  have hα := alpha_nonneg d s n hs
  have e : ⟪xk q k, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ
      = conj (Fibre.ph k 1) * ⟪xak q, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ := by
    rw [xk_eq k]
    exact inner_smul_left (𝕜 := ℂ) (xak q) (((symGate s 0).Tf k ^ n) (Fibre.ph k 1 • xak q)) (Fibre.ph k 1)
  rw [e, norm_mul, RCLike.norm_conj, Fibre.norm_ph, one_mul]
  have hx2 : ‖Fibre.xa q‖ = Real.sqrt 2 := by
    unfold Fibre.xa; rw [LinearIsometryEquiv.norm_map, norm_xv hqH hq0 hq]
  have hM : toMat (-((1 : ℕ) : ℤ)) (1 + 1) (Fibre.xa q) = xcur q 0 1 := by
    rw [xa_eq_emb, toMat_emb]
  have hnr : nrmA (xcur q (0 : Fin (1 + 1)) 1) = Real.sqrt 2 := by
    rw [← norm_emb (-((1 : ℕ) : ℤ)), ← xa_eq_emb, hx2]
  have hO := ptr_last_toMat (R := 1) (xa_mem (q := q))
  have hO1 := ptrLeft_toMat (R := 1) (xa_mem (q := q)) xa_noOneSite
  rw [hM] at hO hO1
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hρ : 0 ≤ rho d ^ n := by unfold rho; positivity
  refine (norm_inner_pow_xk_le hd hs k n (o := xak q)
    (C := 4 * rho d ^ n + 4 * alpha d s n) fun ζ hζ => ?_).trans (by linarith)
  obtain ⟨g, hg, hb⟩ := Kpz.Rows.column_disc hd hqH hq0 hq s n 1 (xcur q 0 1) hO hO1 hζ
  rw [← xa_eq_emb] at hg
  refine ⟨g, hg, ?_⟩
  have ha : ‖⟪Fibre.xa q, ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ‖ ≤ Real.sqrt 2 * rho d ^ n * Real.sqrt 2 := by
    rw [xa_eq_emb, Kpz.Rows.inner_colCoefM1 (le_refl 1)]
    have := Kpz.CurrentBound.one_row_input hd hs0 hqH hq0 hq (Kpz.Rows.Finite.padR 1 (xcur q 0 1))
      (⟨0, by omega⟩ : Fin 3) (by norm_num) n
    rw [Kpz.CurrentBound.nrmA_padR, hnr] at this
    exact this
  have hb0 : ‖⟪Fibre.xa q, ((symGate s 0).Trow ^ n) (Sh ((0 : ℕ) : ℤ) (xv q))⟫_ℂ‖
      ≤ Real.sqrt 2 * rho d ^ n * Real.sqrt 2 := by
    rw [xa_eq_emb, Kpz.Rows.inner_colCoef]
    have := Kpz.CurrentBound.one_row_input hd hs0 hqH hq0 hq (Kpz.Rows.Finite.padR (0 + 1) (xcur q 0 1))
      (⟨1, by omega⟩ : Fin 3) (by norm_num) n
    rw [Kpz.CurrentBound.nrmA_padR, hnr] at this
    exact this
  rw [hnr] at hb
  have hb' : ‖g‖ ≤ 2 * Real.sqrt 2 * alpha d s n * Real.sqrt 2 := by
    refine hb.trans (le_of_eq ?_)
    norm_num
  show ‖⟪Fibre.xa q, ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ‖
    + ‖⟪Fibre.xa q, ((symGate s 0).Trow ^ n) (Sh ((0 : ℕ) : ℤ) (xv q))⟫_ℂ‖ + ‖g‖ ≤ _
  nlinarith [ha, hb0, hb', hsq]

end published

end Kpz.CurrentBound
