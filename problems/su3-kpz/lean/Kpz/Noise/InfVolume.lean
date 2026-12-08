import Kpz.Noise.Locality
import Kpz.Noise.GaussianDefs

/-! The infinite-volume correlation (thm:noise-diffusion (ii), "Locality").

Summing the Duhamel steps of `Kpz.Noise.Locality`, the ring evolution of `q_x` differs from the
box evolution `A_m(t)` by at most `‖q_x‖ e^{ρt} (ρt)^{m+1} / (m+1)!`, `ρ = 4(|J| + |r|)`,
uniformly in the ring length (`norm_evolution_sub_boxEvol`). Hence, by Cauchy--Schwarz:

* the ring correlation `τ(q_0 e^{t𝓛} q_x) / χ` is within `tailB (ρt) m` of the `L`-independent
  value `τ(q_0 A_m(t)) / χ` once `L > |x| + 2m + 1`, so it converges as `L → ∞`
  (`tendsto_infCorr`);
* `|τ(q_0 e^{t𝓛} q_x) / χ| ≤ e^{ρt} (ρt)^{|x|} / |x|!` for `2|x| ≤ L` (`norm_corrL_le_bnd`), and
  the same bound holds for the limit (`norm_infCorr_le`); it is summable over `x ∈ ℤ`. -/

noncomputable section
open Matrix Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Summing the Duhamel steps -/

/-- The tail bound `e^λ λ^{m+1} / (m+1)!`. -/
def tailB (lam : ℝ) (m : ℕ) : ℝ := Real.exp lam * lam ^ (m + 1) / (m + 1).factorial

theorem tailB_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) : 0 ≤ tailB lam m := by
  unfold tailB; positivity

theorem sum_tail_le {lam : ℝ} (hlam : 0 ≤ lam) (m k : ℕ) :
    ∑ i ∈ Finset.range k, lam ^ (m + 1 + i) / (m + 1 + i).factorial ≤ tailB lam m := by
  have h : ∀ i, lam ^ (m + 1 + i) / (m + 1 + i).factorial ≤
      lam ^ (m + 1) / (m + 1).factorial * (lam ^ i / i.factorial) := by
    intro i
    rw [pow_add, div_mul_div_comm]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  calc ∑ i ∈ Finset.range k, lam ^ (m + 1 + i) / (m + 1 + i).factorial
      ≤ ∑ i ∈ Finset.range k, lam ^ (m + 1) / (m + 1).factorial * (lam ^ i / i.factorial) :=
        Finset.sum_le_sum fun i _ => h i
    _ = lam ^ (m + 1) / (m + 1).factorial * ∑ i ∈ Finset.range k, lam ^ i / i.factorial := by
        rw [Finset.mul_sum]
    _ ≤ lam ^ (m + 1) / (m + 1).factorial * Real.exp lam :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hlam k) (by positivity)
    _ = tailB lam m := by unfold tailB; ring

section Tele

variable [NeZero L] (J r : ℝ) (q : Matrix (Fin d) (Fin d) ℂ)

theorem norm_boxEvol_add_sub (hr : 0 ≤ r) (x : ℤ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ k : ℕ, 2 * (m + k) ≤ L + 1 →
      ‖opEquiv (boxEvol J r q L x (m + k) u - boxEvol J r q L x m u)‖ ≤
        ‖opEquiv (siteOp (site L x) q : Op d L)‖ *
          ∑ i ∈ Finset.range k, (lrRate J r * u) ^ (m + 1 + i) / (m + 1 + i).factorial := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := norm_boxEvol_succ_sub (L := L) J r q hr x (m + k) (by omega) u hu
    have e : m + k + 1 = m + 1 + k := by omega
    rw [e] at h2
    rw [Finset.sum_range_succ, mul_add]
    have hsplit : boxEvol J r q L x (m + (k + 1)) u - boxEvol J r q L x m u =
        (boxEvol J r q L x (m + 1 + k) u - boxEvol J r q L x (m + k) u) +
          (boxEvol J r q L x (m + k) u - boxEvol J r q L x m u) := by
      rw [show m + (k + 1) = m + 1 + k by omega]
      abel
    rw [hsplit, map_add]
    refine (norm_add_le _ _).trans ?_
    have h2' : ‖opEquiv (boxEvol J r q L x (m + 1 + k) u - boxEvol J r q L x (m + k) u)‖ ≤
        ‖opEquiv (siteOp (site L x) q : Op d L)‖ *
          ((lrRate J r * u) ^ (m + 1 + k) / (m + 1 + k).factorial) := by
      rw [← mul_div_assoc]
      exact h2
    linarith

/-- **Locality**: `‖e^{u𝓛} q_x - A_m(u)‖ ≤ ‖q_x‖ e^{ρu} (ρu)^{m+1} / (m+1)!`, uniformly in the
ring length (proof of thm:noise-diffusion). -/
theorem norm_evolution_sub_boxEvol (hr : 0 ≤ r) (x : ℤ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖opEquiv (evolution J r u (siteOp (site L x) q) - boxEvol J r q L x m u)‖ ≤
      ‖opEquiv (siteOp (site L x) q : Op d L)‖ * tailB (lrRate J r * u) m := by
  set M := (L + 1) / 2 with hMdef
  have hM : L ≤ 2 * M := by omega
  have hlam : 0 ≤ lrRate J r * u := mul_nonneg (lrRate_nonneg J r) hu
  have hev : evolution J r u (siteOp (site L x) q) = boxEvol J r q L x M u := by
    rw [boxEvol, boxBonds_eq_univ x hM, evolS_univ]
  by_cases hm : M ≤ m
  · have : boxEvol J r q L x m u = evolution J r u (siteOp (site L x) q) := by
      rw [boxEvol, boxBonds_eq_univ x (by omega), evolS_univ]
    rw [this, sub_self, map_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (tailB_nonneg hlam m)
  · push Not at hm
    obtain ⟨k, hk⟩ : ∃ k, M = m + k := ⟨M - m, by omega⟩
    rw [hev, hk]
    refine (norm_boxEvol_add_sub J r q hr x m hu k (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_tail_le hlam m k) (norm_nonneg _)

end Tele

/-! ### Norms of charges and the Cauchy--Schwarz inequality -/

theorem re_trace_mul_self {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) :
    (trace (q * q)).re = ∑ i, ∑ j, Complex.normSq (q i j) := by
  unfold trace
  simp only [diag_apply, Matrix.mul_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (congrFun hq j) i
  rw [conjTranspose_apply] at h
  rw [← h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem susceptibility_pos {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0) :
    0 < susceptibility q := by
  obtain ⟨i, j, hij⟩ : ∃ i j, q i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hq0 (Matrix.ext fun i j => h i j)
  unfold susceptibility
  have hd : (0 : ℝ) < d := by exact_mod_cast i.pos
  refine div_pos ?_ hd
  rw [re_trace_mul_self hq]
  calc (0 : ℝ) < Complex.normSq (q i j) := Complex.normSq_pos.2 hij
    _ ≤ ∑ j', Complex.normSq (q i j') :=
        Finset.single_le_sum (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', Complex.normSq (q i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq (q i' j'))
          (fun i' _ => Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem neZero_of_ne_zero {q : Matrix (Fin d) (Fin d) ℂ} (hq0 : q ≠ 0) : NeZero d := by
  refine ⟨fun hd => hq0 ?_⟩
  subst hd
  exact Subsingleton.elim _ _

theorem norm_ip_le (X Y : Op d L) : (d : ℝ) ^ L * ‖ip X Y‖ ≤ ‖opEquiv X‖ * ‖opEquiv Y‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (opEquiv X) (opEquiv Y)
  rwa [inner_opEquiv, norm_mul, norm_pow, Complex.norm_natCast] at h

theorem norm_opEquiv_siteOp [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (y : Fin L) :
    ‖opEquiv (siteOp y q : Op d L)‖ = √((d : ℝ) ^ L * susceptibility q) := by
  rw [← Real.sqrt_sq (norm_nonneg (opEquiv (siteOp y q : Op d L)))]
  congr 1
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_opEquiv]
  unfold ip
  rw [siteOp_conjTranspose, hq, siteOp_mul_siteOp_same, ntrace_siteOp]
  have : ((d : ℂ) ^ L) = (((d : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
  rw [this, RCLike.re_to_complex, Complex.re_ofReal_mul]
  unfold susceptibility
  congr 1
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

theorem norm_opEquiv_evolution_le {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (X : Op d L) :
    ‖opEquiv (evolution J r t X)‖ ≤ ‖opEquiv X‖ := by
  rw [opEquiv_evolution]
  exact norm_semi_le J r hr ht _

/-! ### The ring correlation -/

/-- The ring correlation `τ(q_0 e^{t𝓛} q_x) / χ` on a ring with at least one site. -/
def corrL (L : ℕ) [NeZero L] (q : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) (x : ℤ) : ℂ :=
  ntrace (siteOp (0 : Fin L) q * evolution J r t (siteOp (site L x) q : Op d L)) /
    (susceptibility q : ℂ)

theorem site_zero [NeZero L] : site L 0 = (0 : Fin L) := by
  have := site_natCast_val (L := L) 0
  simpa using this

theorem ringCorr_eq_corrL [NeZero L] (q : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) (x : ℤ) :
    ringCorr d L q J r t x = corrL L q J r t x := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h0 : (⟨0, hL⟩ : Fin L) = 0 := Fin.ext (Fin.val_zero L).symm
  unfold ringCorr corrL
  rw [dite_eq_left hL, h0]
  rfl

section Corr

variable [NeZero L] [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {J r : ℝ}

omit [NeZero L] [NeZero d] in
theorem ntrace_siteOp_mul_eq_ip (hq : qᴴ = q) (y : Fin L) (Y : Op d L) :
    ntrace (siteOp y q * Y) = ip (siteOp y q) Y := by
  unfold ip
  rw [siteOp_conjTranspose, hq]

omit [NeZero L] [NeZero d] in
/-- `|τ(q_y Y)| ≤ ‖q_y‖ ‖Y‖ / d^L`. -/
theorem norm_ntrace_siteOp_mul_le (hq : qᴴ = q) (y : Fin L) (Y : Op d L) :
    (d : ℝ) ^ L * ‖ntrace (siteOp y q * Y)‖ ≤ ‖opEquiv (siteOp y q : Op d L)‖ * ‖opEquiv Y‖ := by
  rw [ntrace_siteOp_mul_eq_ip hq]
  exact norm_ip_le _ _

theorem norm_ntrace_div_le (hq : qᴴ = q) (hq0 : q ≠ 0) (x : ℤ) (Y : Op d L) {B : ℝ}
    (hY : ‖opEquiv Y‖ ≤ ‖opEquiv (siteOp (site L x) q : Op d L)‖ * B) :
    ‖ntrace (siteOp (0 : Fin L) q * Y) / (susceptibility q : ℂ)‖ ≤ B := by
  have hχ := susceptibility_pos hq hq0
  have hdL : (0 : ℝ) < (d : ℝ) ^ L := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  have h1 := norm_ntrace_siteOp_mul_le hq (0 : Fin L) Y
  rw [norm_opEquiv_siteOp hq] at h1 hY
  set s := √((d : ℝ) ^ L * susceptibility q) with hs
  have hs2 : s * s = (d : ℝ) ^ L * susceptibility q := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hχ, div_le_iff₀ hχ]
  have h2 : (d : ℝ) ^ L * ‖ntrace (siteOp (0 : Fin L) q * Y)‖ ≤ (d : ℝ) ^ L * susceptibility q * B
    := by
    calc (d : ℝ) ^ L * ‖ntrace (siteOp (0 : Fin L) q * Y)‖ ≤ s * ‖opEquiv Y‖ := h1
      _ ≤ s * (s * B) := mul_le_mul_of_nonneg_left hY hs0
      _ = (d : ℝ) ^ L * susceptibility q * B := by rw [← mul_assoc, hs2]
  have h3 := le_of_mul_le_mul_left (a := (d : ℝ) ^ L)
    (by linarith : (d : ℝ) ^ L * ‖ntrace (siteOp (0 : Fin L) q * Y)‖ ≤
      (d : ℝ) ^ L * (susceptibility q * B)) hdL
  linarith

theorem norm_corrL_le_one (hq : qᴴ = q) (hq0 : q ≠ 0) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (x : ℤ) : ‖corrL L q J r t x‖ ≤ 1 := by
  unfold corrL
  refine norm_ntrace_div_le hq hq0 x _ ?_
  rw [mul_one]
  exact norm_opEquiv_evolution_le hr ht _

theorem norm_corrL_sub_box_le (hq : qᴴ = q) (hq0 : q ≠ 0) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (x : ℤ) (m : ℕ) :
    ‖corrL L q J r t x - ntrace (siteOp (0 : Fin L) q * boxEvol J r q L x m t) /
      (susceptibility q : ℂ)‖ ≤ tailB (lrRate J r * t) m := by
  unfold corrL
  rw [← sub_div, ← ntrace_sub, ← Matrix.mul_sub]
  exact norm_ntrace_div_le hq hq0 x _ (norm_evolution_sub_boxEvol J r q hr.le x m ht)

theorem ntrace_box_eq_zero (hqt : trace q = 0) {x : ℤ} {m : ℕ} (h2m : 2 * m + 1 ≤ L)
    (hm : (m : ℤ) < |x|) (hL : |x| + m < L) (t : ℝ) :
    ntrace (siteOp (0 : Fin L) q * boxEvol J r q L x m t) = 0 := by
  rw [boxEvol_eq_emb J r q h2m, ← site_zero]
  exact ntrace_siteOp_mul_emb (boxEmb_injective h2m) (site_zero_notMem_boxEmb hm hL) q hqt _

end Corr

/-- The `L`-independent value `τ(q_0 A_m(t))`, computed on the open chain of `2m+1` sites. -/
def chainVal (d : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) (x : ℤ) (m : ℕ) : ℂ :=
  if h : |x| ≤ m then
    ntrace (siteOp (⟨((m : ℤ) - x).toNat, by rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ :
        Fin (2 * m + 1)) q *
      evolS J r (chainBonds (2 * m + 1)) t (siteOp ⟨m, by omega⟩ q : Op d (2 * m + 1)))
  else 0

theorem ntrace_box_eq_chainVal [NeZero L] [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    (hqt : trace q = 0) (J r : ℝ) {x : ℤ} {m : ℕ} (hL : |x| + 2 * m + 1 < L) (t : ℝ) :
    ntrace (siteOp (0 : Fin L) q * boxEvol J r q L x m t) = chainVal d q J r t x m := by
  have h2m : 2 * m + 1 ≤ L := by
    have := abs_nonneg x
    omega
  unfold chainVal
  by_cases hx : |x| ≤ m
  · rw [dite_eq_left hx, boxEvol_eq_emb J r q h2m, ← site_zero, ← boxEmb_of_abs_le hx,
      ← emb_siteOp (boxEmb_injective h2m), ← emb_mul (boxEmb_injective h2m),
      ntrace_emb (boxEmb_injective h2m)]
  · rw [dite_eq_right hx]
    push Not at hx
    exact ntrace_box_eq_zero hqt h2m hx (by omega) t

/-! ### The infinite-volume limit -/

/-- The bound `e^λ λ^{|x|} / |x|!` on the correlations. -/
def bnd (lam : ℝ) (x : ℤ) : ℝ := Real.exp lam * lam ^ x.natAbs / x.natAbs.factorial

theorem bnd_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : ℤ) : 0 ≤ bnd lam x := by
  unfold bnd; positivity

theorem summable_bnd (lam : ℝ) : Summable (bnd lam) := by
  have h : Summable fun n : ℕ => Real.exp lam * (lam ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial lam).mul_left _
  refine Summable.of_nat_of_neg ?_ ?_
  · convert h using 1
    funext n
    unfold bnd
    rw [Int.natAbs_natCast, mul_div_assoc]
  · convert h using 1
    funext n
    unfold bnd
    rw [Int.natAbs_neg, Int.natAbs_natCast, mul_div_assoc]

/-- `|τ(q_0 e^{t𝓛} q_x) / χ| ≤ e^{ρt} (ρt)^{|x|} / |x|!` when `2|x| ≤ L`. -/
theorem norm_corrL_le_bnd [NeZero L] {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {x : ℤ}
    (hx : 2 * |x| ≤ L) : ‖corrL L q J r t x‖ ≤ bnd (lrRate J r * t) x := by
  have : NeZero d := neZero_of_ne_zero hq0
  have hlam : 0 ≤ lrRate J r * t := mul_nonneg (lrRate_nonneg J r) ht
  by_cases h0 : x = 0
  · subst h0
    refine (norm_corrL_le_one (L := L) (J := J) hq hq0 hr ht 0).trans ?_
    unfold bnd
    simp only [Int.natAbs_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact Real.one_le_exp hlam
  · set m := x.natAbs - 1 with hm
    have hxm : x.natAbs = m + 1 := by have := Int.natAbs_pos.2 h0; omega
    have habs : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
    have hz := ntrace_box_eq_zero (J := J) (r := r) hqt (L := L) (x := x) (m := m) (by omega)
      (by omega) (by omega) t
    have h1 := norm_corrL_sub_box_le (L := L) (J := J) hq hq0 hr ht x m
    rw [hz, zero_div, sub_zero] at h1
    refine h1.trans (le_of_eq ?_)
    unfold tailB bnd
    rw [hxm]

theorem tendsto_tailB (lam : ℝ) : Tendsto (fun m : ℕ => tailB lam m) atTop (𝓝 0) := by
  have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop lam).comp
    (tendsto_add_atTop_nat 1)).const_mul (Real.exp lam)
  rw [mul_zero] at h
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, tailB, mul_div_assoc]

/-- **The infinite-volume correlation exists** (thm:noise-diffusion (ii)). -/
theorem exists_tendsto_ringCorr {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    ∃ c : ℂ, Tendsto (fun L : ℕ => ringCorr d L q J r t x) atTop (𝓝 c) := by
  have : NeZero d := neZero_of_ne_zero hq0
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_tailB (lrRate J r * t)).eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨(|x| + 2 * m + 2).toNat, fun n hn => ?_⟩
  have hx0 := abs_nonneg x
  set N := (|x| + 2 * m + 2).toNat with hN
  have hn' : |x| + 2 * m + 1 < (n : ℤ) := by omega
  have hN' : |x| + 2 * m + 1 < (N : ℤ) := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  rw [ringCorr_eq_corrL, ringCorr_eq_corrL, dist_eq_norm]
  have h1 := norm_corrL_sub_box_le (L := n) (J := J) hq hq0 hr ht x m
  have h2 := norm_corrL_sub_box_le (L := N) (J := J) hq hq0 hr ht x m
  rw [ntrace_box_eq_chainVal hqt J r (by exact_mod_cast hn') t] at h1
  rw [ntrace_box_eq_chainVal hqt J r (by exact_mod_cast hN') t] at h2
  calc ‖corrL n q J r t x - corrL N q J r t x‖
      = ‖(corrL n q J r t x - chainVal d q J r t x m / (susceptibility q : ℂ)) -
          (corrL N q J r t x - chainVal d q J r t x m / (susceptibility q : ℂ))‖ := by
        congr 1; ring
    _ ≤ ‖corrL n q J r t x - chainVal d q J r t x m / (susceptibility q : ℂ)‖ +
          ‖corrL N q J r t x - chainVal d q J r t x m / (susceptibility q : ℂ)‖ :=
        norm_sub_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- The infinite-volume correlation `c_t(x) = lim_{L→∞} τ(q_0 e^{t𝓛_L} q_x) / χ`. -/
def infCorr (d : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) (x : ℤ) : ℂ :=
  limUnder atTop fun L : ℕ => ringCorr d L q J r t x

theorem tendsto_infCorr {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    Tendsto (fun L : ℕ => ringCorr d L q J r t x) atTop (𝓝 (infCorr d q J r t x)) :=
  tendsto_nhds_limUnder (exists_tendsto_ringCorr hq hq0 hqt hr ht x)

theorem eventually_norm_ringCorr_le {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    ∀ L : ℕ, 2 * |x| + 1 ≤ L → ‖ringCorr d L q J r t x‖ ≤ bnd (lrRate J r * t) x := by
  intro L hL
  have : NeZero L := ⟨by have := abs_nonneg x; omega⟩
  rw [ringCorr_eq_corrL]
  exact norm_corrL_le_bnd hq hq0 hqt hr ht (by omega)

theorem norm_infCorr_le {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    ‖infCorr d q J r t x‖ ≤ bnd (lrRate J r * t) x := by
  refine le_of_tendsto (tendsto_infCorr hq hq0 hqt hr ht x).norm ?_
  rw [eventually_atTop]
  refine ⟨(2 * |x| + 1).toNat, fun L hL => ?_⟩
  exact eventually_norm_ringCorr_le hq hq0 hqt hr ht x L (by omega)

theorem summable_norm_infCorr {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun x : ℤ => ‖infCorr d q J r t x‖ :=
  (summable_bnd _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_infCorr_le hq hq0 hqt hr ht)

end Kpz.Noise
