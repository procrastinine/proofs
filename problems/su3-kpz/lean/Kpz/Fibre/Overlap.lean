import Kpz.Fibre.Abel
import Kpz.Rows.Fibre
import Kpz.Rows.SwapCharge
import Kpz.LaxChain.Floor

/-!
# The fibres of the current and the charge; `overlap` and `window`

* `xk q k = 𝗑[k]`, `ek q k = e[k]` (def:SI): `𝗑[k] = e^{ik} 𝖲^{-1}𝗑`, `e[k] = e`;
  `‖𝗑[k]‖ = √2`, `‖e[k]‖ = 1`, for every `k`.
* `overlap_fib`: **field `overlap`** at every `k` and every real rapidity `u`:
  `⟨x_k, T_{s,u}(k) e_k⟩ = Σ_{m∈ℤ} z^m (ovj(m-1) - ovj(m))`, `z = e^{-ik}`.
* `inner_ek_Tf`: `⟨e_k, T_s(k) e_k⟩ = 1 + (γ_s/W_0)(z-1)/(1-λz)` (proof of prop:window).
* `window_e`: `‖(1 - T_s(k)) e_k‖² ≤ 2 γ_s W_0 D_k²` for every `k` (prop:window, first bound).
* `window_of_ward`: the second bound of prop:window from the Ward part
  `D_k ‖E_v(k)(1-T(k))x_k‖ ≤ v ‖(1-T(k))e_k‖`, which is supplied by
  `ward_fib` (it follows from `K(k)e_k = c_k x_k`, `|c_k| = D_k`, lem:ward, and
  `[T(k),K(k)] = 0 = [E_v(k),K(k)]`, `‖K(k)E_v(k)‖ ≤ v`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### The fibres `x_k`, `e_k` -/

lemma xv_mem_HL (q : Matrix (Fin d) (Fin d) ℂ) : xv q ∈ HL (Iv 0 2) := emb_mem 0 _

lemma jv_mem_H0 (x : ℤ) : jv q x ∈ H0 := by
  rw [mem_H0]; by_contra h; exact (jv_letters h).1 rfl

lemma xv_mem_H0 : xv q ∈ H0 := by
  rw [xv_eq]; exact Submodule.smul_mem _ _ (jv_mem_H0 0)

/-- The anchored current `𝖲^{-1} 𝗑 ∈ 𝒦_f` (supported on the bond `(-1,0)`). -/
def xa (q : Matrix (Fin d) (Fin d) ℂ) : Hs d := Sh (-1) (xv q)

lemma xa_mem : xa q ∈ Kf d := by
  refine mem_Kf_of ?_ fun w hw => ?_
  · unfold xa xv; rw [Sh_emb]
    exact HL_mono (fun x hx => by
      simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢; push_cast at hx; omega) (emb_mem _ _)
  · unfold xa at hw
    rw [Sh_apply, neg_neg, xv_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hw
    have h1 : (jv q 0 : Word d → ℂ) (shW 1 w) ≠ 0 := fun h => hw (by rw [h, mul_zero])
    have h2 := (jv_letters h1).2
    rwa [zero_add, shW_apply, sub_self] at h2

lemma xv_eq_Sh : xv q = Sh 1 (xa q) := by unfold xa; rw [Sh_Sh_neg]

/-- **`x_k = 𝗑[k]`** (def:SI). -/
def xk (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Kf d := fibK k (xv q)

/-- **`e_k = e[k]`** (def:SI). -/
def ek (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Kf d := fibK k (ev q)

lemma coe_xk (k : ℝ) : ((xk q k : Kf d) : Hs d) = ph k 1 • xa q := by
  unfold xk; rw [coe_fibK, xv_eq_Sh, fib_Sh, fib_of_Kf k xa_mem]

lemma hasFib_xv (k : ℝ) : HasFib k (xv q) (xk q k : Kf d) :=
  hasFib_local k (xv_mem_HL q) xv_mem_H0

theorem norm_xk (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    ‖xk q k‖ = Real.sqrt 2 := by
  rw [Submodule.coe_norm, coe_xk, norm_smul, norm_ph, one_mul]
  unfold xa
  rw [LinearIsometryEquiv.norm_map, norm_xv hqH hq0 hq]

lemma ev_mem_Kf (hq : trace q = 0) : ev q ∈ Kf d := by
  refine mem_Kf_of ?_ fun w hw => ?_
  · unfold ev
    exact Submodule.smul_mem _ _ (HL_mono (fun x hx => by
      simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢; push_cast at hx; omega) (qv_mem 0))
  · unfold ev at hw
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hw
    have h1 : (qv q 0 : Word d → ℂ) w ≠ 0 := fun h => hw (by rw [h, mul_zero])
    have h2 := qv_support hq h1
    have h3 : (0 : ℤ) ∈ w.support := by rw [h2]; exact Finset.mem_singleton_self 0
    exact Finsupp.mem_support_iff.1 h3

lemma coe_ek (hq : trace q = 0) (k : ℝ) : ((ek q k : Kf d) : Hs d) = ev q := by
  unfold ek; rw [coe_fibK, fib_of_Kf k (ev_mem_Kf hq)]

lemma hasFib_ev (hq : trace q = 0) (k : ℝ) : HasFib k (ev q) (ek q k : Kf d) := by
  rw [coe_ek hq]; exact hasFib_self k (ev_mem_Kf hq)

theorem norm_ek (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) : ‖ek q k‖ = 1 := by
  rw [Submodule.coe_norm, coe_ek hq, norm_ev hqH hq0]

/-! ### The field `overlap` -/

lemma tendsto_zk (k : ℝ) :
    Tendsto (fun r : ℝ => zk k r) (𝓝[<] 1) (𝓝 (Complex.exp (-(k : ℂ) * Complex.I))) := by
  have hcont : Continuous fun r : ℝ => zk k r := by unfold zk; fun_prop
  have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have e : zk k 1 = Complex.exp (-(k : ℂ) * Complex.I) := by unfold zk; simp
  rwa [e] at h

/-- **Field `overlap`** (proof of thm:floor; eq:fiber-anchored with
lem:charge-row (i),(iii)), at every `k` and every real rapidity. -/
theorem overlap_fib (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ}
    (hs : 1 ≤ s) (u k : ℝ) :
    ⟪xk q k, (symGate s u).Tf k (ek q k)⟫_ℂ
      = ∑' m : ℤ, Complex.exp (-(k : ℂ) * Complex.I) ^ m
          * (ovj d s u (m - 1) - ovj d s u m) := by
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(k : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun m => ovj d s u (m - 1) - ovj d s u m := ⟨_, rfl⟩
  have hcm : ∀ m : ℤ, ⟪xv q, (symGate s u).Trow (Sh m (ev q))⟫_ℂ = c m := fun m => by
    rw [hc]; exact inner_xv_Trow_Sh_ev hd hqH hq0 hq u m
  have hc0 : ∀ m : ℤ, m ≤ 0 → c m = 0 := fun m hm => by
    rw [hc]; simp only
    rw [ovj_nonpos d s u (by omega), ovj_nonpos d s u hm, sub_zero]
  have hz1 : ‖z‖ = 1 := hz ▸ norm_z k
  have hS : Summable (fun m : ℤ => z ^ m * c m) := by
    rw [hz, hc]; exact (hasSum_overlap d s u k hs).summable
  rw [← hz]
  show ⟪xk q k, (symGate s u).Tf k (ek q k)⟫_ℂ = ∑' m : ℤ, z ^ m * (ovj d s u (m - 1) - ovj d s u m)
  have hgoal : (fun m : ℤ => z ^ m * (ovj d s u (m - 1) - ovj d s u m))
      = fun m : ℤ => z ^ m * c m := by rw [hc]
  rw [hgoal]
  have hsn : Summable fun n : ℕ => ‖c (n : ℤ)‖ := by
    have h1 : Summable fun m : ℤ => ‖z ^ m * c m‖ := summable_norm_iff.2 hS
    have h2 : Summable fun n : ℕ => ‖z ^ (n : ℤ) * c (n : ℤ)‖ :=
      h1.comp_injective Nat.cast_injective
    refine h2.congr fun n => ?_
    rw [norm_mul, norm_zpow, hz1, _root_.one_zpow, one_mul]
  have hJ : ∀ r : ℝ, 0 < r → r < 1 →
      ⟪Jz k r (xv q), (symGate s u).Trow (Jz k r (ev q))⟫_ℂ = ∑' n : ℕ, zk k r ^ n * c (n : ℤ) := by
    intro r h0 h1
    have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0.le]; exact h1
    rw [inner_Jz_abel (symGate s u).shComm_Trow k h0.le h1]
    have e1 : ⟪xv q, (symGate s u).Trow (ev q)⟫_ℂ = 0 := by
      have := hcm 0
      rw [Sh_zero] at this
      rw [this, hc0 0 le_rfl]
    have e2 : ⟪Rz (zk k r) (xv q), (symGate s u).Trow (ev q)⟫_ℂ = 0 := by
      have h := hasSum_inner_Rz_left hζ (xv q) ((symGate s u).Trow (ev q))
      have hz' : ∀ n : ℕ, conj (zk k r ^ n) * ⟪Sh (n : ℤ) (xv q), (symGate s u).Trow (ev q)⟫_ℂ = 0 := by
        intro n
        have := inner_Sh (-(n : ℤ)) (xv q) ((symGate s u).Trow (ev q))
        rw [neg_neg] at this
        rw [← this, ← Kpz.Rows.Gate.Trow_Sh, hcm, hc0 _ (by omega), mul_zero]
      simp only [hz'] at h
      exact h.unique hasSum_zero
    have e3 := (hasSum_inner_Rz_right hζ ((symGate s u).Trow) (xv q) (ev q)).tsum_eq
    simp only [hcm] at e3
    rw [e1, e2, ← e3]; ring
  have hlim : Tendsto (fun r : ℝ => ∑' n : ℕ, zk k r ^ n * c (n : ℤ)) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, z ^ n * c (n : ℤ))) := by
    refine tendsto_tsum_of_dominated_convergence hsn (fun n => ?_) ?_
    · have := ((tendsto_zk k).pow n).mul_const (c (n : ℤ))
      rwa [← hz] at this
    · filter_upwards [ev_unit] with r hr n
      rw [norm_mul, norm_pow, norm_zk k hr.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  have hval : ⟪xk q k, (symGate s u).Tf k (ek q k)⟫_ℂ = ∑' n : ℕ, z ^ n * c (n : ℤ) := by
    show ⟪xk q k, fibOp ((symGate s u).Trow) k (ek q k)⟫_ℂ = _
    refine inner_fibOp_of_hasFib (hasFib_xv k) (hasFib_ev hq k) (hlim.congr' ?_)
    filter_upwards [ev_unit] with r hr
    exact (hJ r hr.1 hr.2).symm
  rw [hval]
  have hpos : HasSum (fun n : ℕ => z ^ (n : ℤ) * c (n : ℤ)) (∑' n : ℕ, z ^ n * c (n : ℤ)) := by
    have h3 : Summable fun n : ℕ => z ^ n * c (n : ℤ) :=
      Summable.of_norm (hsn.congr fun n => by rw [norm_mul, norm_pow, hz1, one_pow, one_mul])
    simpa only [zpow_natCast] using h3.hasSum
  have hneg : HasSum (fun n : ℕ => z ^ (-((n : ℤ) + 1)) * c (-((n : ℤ) + 1))) 0 := by
    convert hasSum_zero with n
    rw [hc0 _ (by omega), mul_zero]
  have h4 := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => z ^ m * c m) hpos hneg
  rw [add_zero] at h4
  exact h4.tsum_eq.symm

/-! ### prop:window, first bound -/

lemma ovq_neg (d s : ℕ) (u : ℝ) {n : ℤ} (hn : n < 0) : ovq d s u n = 0 := by
  unfold ovq; rw [if_neg (by omega)]

lemma ovq_nat (d s : ℕ) (u : ℝ) (n : ℕ) :
    ovq d s u (n : ℤ) = ((gam d s / Kpz.Wu s u * (1 - 1 / Kpz.Wu s u) ^ n : ℝ) : ℂ) := by
  unfold ovq; rw [if_pos (by omega)]; simp

/-- `⟨e_k, T_s(k) e_k⟩ = 1 + (γ_s/W)(z-1)/(1-λz)`, `z = e^{-ik}` (proof of prop:window), for
every `k` and every real rapidity. -/
theorem inner_ek_Tuf (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ}
    (hs : 1 ≤ s) (u k : ℝ) :
    ⟪ek q k, (symGate s u).Tf k (ek q k)⟫_ℂ
      = 1 + ((gam d s / Wu s u : ℝ) : ℂ) * ((Complex.exp (-(k : ℂ) * Complex.I) - 1)
          / (1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))) := by
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(k : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gam d s / Wu s u := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  rw [← hz, ← hg, ← hl]
  have hW := one_le_Wu hs u
  have hl0 : 0 ≤ l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s u := by positivity
    linarith
  have hz1 : ‖z‖ = 1 := hz ▸ norm_z k
  have hne : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (1 : ℂ) - l * ζ ≠ 0 := by
    intro ζ hζ h
    have h1 : (l : ℂ) * ζ = 1 := by linear_combination -h
    have h2 : ‖(l : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      calc l * ‖ζ‖ ≤ l * 1 := mul_le_mul_of_nonneg_left hζ hl0
        _ < 1 := by linarith
    rw [h1] at h2; simp at h2
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℂ, a = fun m =>
      (if m = 0 then 1 else 0) + ovq d s u (m - 1) - ovq d s u m := ⟨_, rfl⟩
  have ham : ∀ m : ℤ, ⟪ev q, (symGate s u).Trow (Sh m (ev q))⟫_ℂ = a m := fun m => by
    rw [ha]; exact inner_ev_Trow_Sh_ev hd hqH hq0 hq u m
  have ha_neg : ∀ m : ℤ, m < 0 → a m = 0 := fun m hm => by
    rw [ha]; simp only
    rw [if_neg (by omega), ovq_neg d s u (by omega), ovq_neg d s u hm]; ring
  have ha0 : a 0 = 1 - (g : ℂ) := by
    have h00 : ovq d s u 0 = (g : ℂ) := by
      have := ovq_nat d s u 0
      rw [pow_zero, mul_one, ← hg] at this
      exact_mod_cast this
    rw [ha]; simp only
    rw [if_pos trivial, ovq_neg d s u (by norm_num), h00]; ring
  have ha_succ : ∀ n : ℕ, a ((n + 1 : ℕ) : ℤ) = (g : ℂ) * (1 - l) * (l : ℂ) ^ n := fun n => by
    rw [ha]; simp only
    rw [if_neg (by omega), show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ovq_nat,
      ovq_nat, hg, hl]
    push_cast; ring
  have hJ : ∀ r : ℝ, 0 < r → r < 1 →
      ⟪Jz k r (ev q), (symGate s u).Trow (Jz k r (ev q))⟫_ℂ
        = 1 + (g : ℂ) * ((zk k r - 1) / (1 - (l : ℂ) * zk k r)) := by
    intro r h0 h1
    have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0.le]; exact h1
    have hd' := hne (zk k r) hζ.le
    rw [inner_Jz_abel (symGate s u).shComm_Trow k h0.le h1]
    have e1 : ⟪ev q, (symGate s u).Trow (ev q)⟫_ℂ = a 0 := by
      have := ham 0
      rwa [Sh_zero] at this
    have e2 : ⟪Rz (zk k r) (ev q), (symGate s u).Trow (ev q)⟫_ℂ = a 0 := by
      have h := hasSum_inner_Rz_left hζ (ev q) ((symGate s u).Trow (ev q))
      have hz' : ∀ n : ℕ, conj (zk k r ^ n) * ⟪Sh (n : ℤ) (ev q), (symGate s u).Trow (ev q)⟫_ℂ
          = if n = 0 then a 0 else 0 := by
        intro n
        have := inner_Sh (-(n : ℤ)) (ev q) ((symGate s u).Trow (ev q))
        rw [neg_neg] at this
        rw [← this, ← Kpz.Rows.Gate.Trow_Sh, ham]
        split_ifs with hn
        · subst hn; simp
        · rw [ha_neg _ (by omega), mul_zero]
      simp only [hz'] at h
      exact h.unique (hasSum_ite_eq 0 (a 0))
    have e3 : HasSum (fun n : ℕ => zk k r ^ n * a (n : ℤ))
        (1 + (g : ℂ) * ((zk k r - 1) / (1 - (l : ℂ) * zk k r))) := by
      rw [← hasSum_nat_add_iff' 1]
      have hlz : ‖(l : ℂ) * zk k r‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
        calc l * ‖zk k r‖ ≤ 1 * ‖zk k r‖ := mul_le_mul_of_nonneg_right hl1.le (norm_nonneg _)
          _ < 1 := by linarith
      have hgeo := (hasSum_geometric_of_norm_lt_one hlz).mul_left
        ((g : ℂ) * (1 - l) * zk k r)
      convert hgeo using 1
      · funext n
        rw [ha_succ]; ring
      · simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, one_mul]
        rw [ha0]
        rw [div_eq_mul_inv]
        linear_combination -(g : ℂ) * mul_inv_cancel₀ hd'
    have e4 := (hasSum_inner_Rz_right hζ ((symGate s u).Trow) (ev q) (ev q)).unique
      (by simpa only [ham] using e3)
    rw [e1, e2, e4]; ring
  have hlim : Tendsto (fun r : ℝ => 1 + (g : ℂ) * ((zk k r - 1) / (1 - (l : ℂ) * zk k r)))
      (𝓝[<] 1) (𝓝 (1 + (g : ℂ) * ((z - 1) / (1 - (l : ℂ) * z)))) := by
    have hzk := tendsto_zk k
    rw [← hz] at hzk
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((hzk.sub tendsto_const_nhds).div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hzk))
        (hne z hz1.le)))
  show ⟪ek q k, fibOp ((symGate s u).Trow) k (ek q k)⟫_ℂ = _
  refine inner_fibOp_of_hasFib (hasFib_ev hq k) (hasFib_ev hq k) (hlim.congr' ?_)
  filter_upwards [ev_unit] with r hr
  exact (hJ r hr.1 hr.2).symm

lemma re_frac (l cs sn : ℝ) (h : sn ^ 2 + cs ^ 2 = 1) (hden : 0 < 1 - 2 * l * cs + l ^ 2) :
    ((((cs : ℂ) - (sn : ℂ) * Complex.I) - 1)
        / (1 - (l : ℂ) * ((cs : ℂ) - (sn : ℂ) * Complex.I))).re
      = -((1 + l) * (1 - cs)) / (1 - 2 * l * cs + l ^ 2) := by
  have hbre : (1 - (l : ℂ) * ((cs : ℂ) - (sn : ℂ) * Complex.I)).re = 1 - l * cs := by simp
  have hbim : (1 - (l : ℂ) * ((cs : ℂ) - (sn : ℂ) * Complex.I)).im = l * sn := by simp
  have hare : (((cs : ℂ) - (sn : ℂ) * Complex.I) - 1).re = cs - 1 := by simp
  have haim : (((cs : ℂ) - (sn : ℂ) * Complex.I) - 1).im = -sn := by simp
  rw [Complex.div_re, Complex.normSq_apply, hbre, hbim, hare, haim]
  have hN : (1 - l * cs) * (1 - l * cs) + l * sn * (l * sn) = 1 - 2 * l * cs + l ^ 2 := by
    linear_combination l ^ 2 * h
  rw [hN, ← add_div, div_left_inj' hden.ne']
  linear_combination (-l) * h

/-- **prop:window, first bound**, at every `k`: `‖(1 - T_s(k)) e_k‖² ≤ 2 γ_s W_0 D_k²`. -/
theorem window_e (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ}
    (hs : 1 ≤ s) (k : ℝ) :
    ‖ek q k - (symGate s 0).Tf k (ek q k)‖ ^ 2 ≤ 2 * gam d s * Wu s 0 * Dk k ^ 2 := by
  have hin := inner_ek_Tuf hd hqH hq0 hq hs 0 k
  have hW := one_le_Wu hs 0
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s 0 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s 0 := by positivity
    linarith
  have hcs := Real.sin_sq_add_cos_sq k
  have hc1 : Real.cos k ≤ 1 := Real.cos_le_one k
  have hNge : (1 - l) ^ 2 ≤ 1 - 2 * l * Real.cos k + l ^ 2 := by nlinarith
  have hNpos : 0 < 1 - 2 * l * Real.cos k + l ^ 2 := lt_of_lt_of_le (by nlinarith) hNge
  have hre : (⟪ek q k, (symGate s 0).Tf k (ek q k)⟫_ℂ).re
      = 1 - gam d s / Wu s 0 * ((1 + l) * (1 - Real.cos k)
          / (1 - 2 * l * Real.cos k + l ^ 2)) := by
    rw [hin, ← hl, z_eq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      re_frac l _ _ hcs hNpos]
    ring
  have hT : ‖(symGate s 0).Tf k (ek q k)‖ ≤ 1 := by
    have := ((symGate s 0).Tf k).le_opNorm (ek q k)
    rw [norm_ek hqH hq0 hq, mul_one] at this
    exact this.trans ((symGate s 0).norm_Tf_le k)
  have hsq := norm_sub_sq (𝕜 := ℂ) (ek q k) ((symGate s 0).Tf k (ek q k))
  rw [norm_ek hqH hq0 hq] at hsq
  have hre' : RCLike.re ⟪ek q k, (symGate s 0).Tf k (ek q k)⟫_ℂ = (⟪ek q k, (symGate s 0).Tf k (ek q k)⟫_ℂ).re := rfl
  rw [hre', hre] at hsq
  have hT2 : ‖(symGate s 0).Tf k (ek q k)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((symGate s 0).Tf k (ek q k))]
  have hg0 : 0 ≤ gam d s / Wu s 0 := div_nonneg (gam_nonneg d s) (by linarith)
  -- the fraction is at most `2 (1 - cos k) W²`
  have hWl : (1 - l) * Wu s 0 = 1 := by
    rw [hl, sub_sub_cancel, one_div, inv_mul_cancel₀ (by linarith)]
  have hfrac : (1 + l) * (1 - Real.cos k) / (1 - 2 * l * Real.cos k + l ^ 2)
      ≤ 2 * (1 - Real.cos k) * Wu s 0 ^ 2 := by
    rw [div_le_iff₀ hNpos]
    have h1 : 1 ≤ Wu s 0 ^ 2 * (1 - 2 * l * Real.cos k + l ^ 2) := by
      calc (1 : ℝ) = ((1 - l) * Wu s 0) ^ 2 := by rw [hWl]; norm_num
        _ = Wu s 0 ^ 2 * (1 - l) ^ 2 := by ring
        _ ≤ Wu s 0 ^ 2 * (1 - 2 * l * Real.cos k + l ^ 2) :=
            mul_le_mul_of_nonneg_left hNge (by positivity)
    have h2 : 0 ≤ 1 - Real.cos k := by linarith
    calc (1 + l) * (1 - Real.cos k) ≤ 2 * (1 - Real.cos k) * 1 := by nlinarith
      _ ≤ 2 * (1 - Real.cos k) * (Wu s 0 ^ 2 * (1 - 2 * l * Real.cos k + l ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hfrac hg0
  have hW0 : Wu s 0 ≠ 0 := by linarith
  have e : gam d s / Wu s 0 * (2 * (1 - Real.cos k) * Wu s 0 ^ 2)
      = gam d s * Wu s 0 * Dk k ^ 2 := by
    rw [Dk_sq]; field_simp
  rw [e] at hmul
  rw [hsq]
  linarith

/-- `√(2 γ_s W_0) ≤ √2 s²` for `s ≥ 1` (prop:window). -/
lemma sqrt_gam_Wu_le {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    Real.sqrt (2 * gam d s * Wu s 0) ≤ Real.sqrt 2 * (s : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hg : gam d s ≤ (s : ℝ) ^ 2 := by
    unfold gam
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ s - 1), mul_nonneg (by linarith : (0:ℝ) ≤ s)
      (mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ s - 1))]
  have hw : Wu s 0 ≤ (s : ℝ) ^ 2 := by unfold Wu; nlinarith
  have hw0 : 0 ≤ Wu s 0 := by unfold Wu; positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have := mul_le_mul hg hw hw0 (by positivity)
  nlinarith [gam_nonneg d s]

/-- **prop:window, second bound, from the Ward part.**  `X` stands for
`‖E_v(k)(1 - T_s(k)) x_k‖`; the hypothesis `hward` is what `ward_fib` supplies
(`K(k)e_k = c_k x_k`, `|c_k| = D_k`; `T_s(k)` and `E_v(k)` commute with `K(k)`;
`‖K(k)E_v(k)‖ ≤ v`). -/
theorem window_of_ward (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ}
    (hs : 1 ≤ s) {k v X : ℝ} (hk : Dk k ≠ 0) (hv : 0 ≤ v)
    (hward : Dk k * X ≤ v * ‖ek q k - (symGate s 0).Tf k (ek q k)‖) :
    X ≤ Real.sqrt 2 * (s : ℝ) ^ 2 * v := by
  have hD : 0 < Dk k := lt_of_le_of_ne (Dk_nonneg k) (Ne.symm hk)
  have h1 := window_e hd hqH hq0 hq hs k
  have h2 : ‖ek q k - (symGate s 0).Tf k (ek q k)‖ ≤ Real.sqrt (2 * gam d s * Wu s 0) * Dk k := by
    have h3 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hD.le] at h3
    exact h3
  have h4 : Dk k * X ≤ Dk k * (Real.sqrt 2 * (s : ℝ) ^ 2 * v) := by
    calc Dk k * X ≤ v * ‖ek q k - (symGate s 0).Tf k (ek q k)‖ := hward
      _ ≤ v * (Real.sqrt (2 * gam d s * Wu s 0) * Dk k) := mul_le_mul_of_nonneg_left h2 hv
      _ ≤ v * ((Real.sqrt 2 * (s : ℝ) ^ 2) * Dk k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (sqrt_gam_Wu_le hs d) hD.le) hv
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 hD

end Kpz.Fibre
