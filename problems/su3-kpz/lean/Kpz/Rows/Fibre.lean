import Kpz.Fibre.Op
import Kpz.Rows.SwapCommute

/-!
# Fibre rows

The fibres of the rows (sec:rows, after lem:row-K), cor:localize-step, prop:rows-commute, cor:row-unitary.

* `hasFib_geom_tail`: if the conditional expectations of `V ∈ ℋ₀` on a nested family of
  intervals of lengths `N + i` converge to `V` geometrically, `‖V - E_i V‖ ≤ K x^i`, then
  `V - E_0 V` has a fibre at every `k`, of norm `≤ √(N+1) K / (1-x)^2`: the increments
  `E_{i+1} V - E_i V` are local, so their fibres are finite sums and
  `‖(E_{i+1}V - E_iV)[k]‖ ≤ √(N+i+1) K x^i` is summable.
* For a gate with absorption (`Gate.Absorbs`, prop:absorption) this applies to
  `V = T Y` and `V = T^* Y` for local `Y` (`Gate.localize_step`, `Gate.localize_step_adj`), so
  the zero-rapidity rows and their adjoints are **fibred at every `k`** (`Gate.fibred_Trow`,
  `Gate.fibred_TrowA`), with the quantitative fibre form of cor:localize-step
  (`Gate.fibOp_Trow_step`, `Gate.fibOp_TrowA_step`), and the fibre rows are unitary
  (`Gate.Tf_unitary`, cor:row-unitary).
* For the permutation family (absorption from ext:endsym): the fibre rows
  `(symGate s u).Tf k = T_{s,u}(k)` (`T_s(k)` at `u = 0`), the field `T_comm` (`Tf_comm`),
  `fibred_row`, `hasFib_row`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Kpz.Rows

open Kpz.Fibre Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### Geometric tails have fibres -/

lemma EL_EL_of_subset {Λ Λ' : Set ℤ} (h : Λ ⊆ Λ') (v : Hs d) : EL Λ' (EL Λ v) = EL Λ v :=
  EL_of_mem (HL_mono h (EL_mem Λ v))

lemma hasSum_succ_mul_geometric {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun i : ℕ => ((i : ℝ) + 1) * x ^ i) (1 / (1 - x) ^ 2) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := x)
    (by rwa [Real.norm_of_nonneg hx0])
  have h2 := hasSum_geometric_of_lt_one hx0 hx1
  have h3 := h1.add h2
  have hne : (1 - x) ≠ 0 := by linarith
  convert h3 using 1
  · funext i; ring
  · field_simp; ring

/-- A telescoping series of local vectors with summable fibre bounds. -/
theorem hasFib_tail {k : ℝ} {V : Hs d} {P : ℕ → Hs d} {a : ℕ → ℤ} {n : ℕ → ℕ} {m : ℕ → ℝ}
    (hD : ∀ i, P (i + 1) - P i ∈ HL (Iv (a i) (n i))) (hD0 : ∀ i, P (i + 1) - P i ∈ H0)
    (hn : ∀ i, 1 ≤ n i) (hm : Summable m)
    (hb : ∀ i, Real.sqrt (n i) * ‖P (i + 1) - P i‖ ≤ m i)
    (hlim : Tendsto P atTop (𝓝 V)) :
    ∃ c, HasFib k (V - P 0) c ∧ ‖c‖ ≤ ∑' i, m i := by
  have hDn : ∀ i, ‖P (i + 1) - P i‖ ≤ m i := fun i => by
    refine le_trans ?_ (hb i)
    have h1 : (1 : ℝ) ≤ Real.sqrt (n i) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hn i
    nlinarith [norm_nonneg (P (i + 1) - P i)]
  have hs : Summable fun i => P (i + 1) - P i := Summable.of_norm_bounded hm hDn
  have hsum : HasSum (fun i => P (i + 1) - P i) (V - P 0) := by
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ∑ i ∈ Finset.range N, (P (i + 1) - P i)) atTop
        (𝓝 (V - P 0)) := by
      simp_rw [Finset.sum_range_sub]
      exact hlim.sub_const _
    have h3 := hs.hasSum
    rwa [tendsto_nhds_unique h1 h2] at h3
  obtain ⟨h1, h2⟩ := HasFib.tsum (k := k) (fun i => hasFib_local k (hD i) (hD0 i)) hm
    (fun i r h0 h1 => (norm_Jz_local_le' k h0.le h1 (hD i) (hD0 i)).trans (hb i)) hsum
  exact ⟨_, h1, h2⟩

/-- **Geometric tails have fibres at every `k`.** -/
theorem hasFib_geom_tail (k : ℝ) {V : Hs d} (hV : V ∈ H0) {a : ℕ → ℤ} {N : ℕ}
    (hsub : ∀ i, Iv (a i) (N + i) ⊆ Iv (a (i + 1)) (N + (i + 1)))
    {K x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hbd : ∀ i, ‖V - EL (Iv (a i) (N + i)) V‖ ≤ K * x ^ i) :
    ∃ e, HasFib k (V - EL (Iv (a 0) (N + 0)) V) e
      ∧ ‖e‖ ≤ Real.sqrt (N + 1) * K / (1 - x) ^ 2 := by
  set P : ℕ → Hs d := fun i => EL (Iv (a i) (N + i)) V with hP
  have hDeq : ∀ i, P (i + 1) - P i = EL (Iv (a (i + 1)) (N + (i + 1))) (V - P i) := fun i => by
    rw [map_sub, hP]; simp only; rw [EL_EL_of_subset (hsub i)]
  have hD : ∀ i, P (i + 1) - P i ∈ HL (Iv (a (i + 1)) (N + (i + 1))) := fun i => by
    rw [hDeq]; exact EL_mem _ _
  have hD0 : ∀ i, P (i + 1) - P i ∈ H0 := fun i =>
    Submodule.sub_mem _ (EL_mem_H0 _ hV) (EL_mem_H0 _ hV)
  have hDn : ∀ i, ‖P (i + 1) - P i‖ ≤ K * x ^ i := fun i => by
    rw [hDeq]; exact (norm_EL_le _ _).trans (hbd i)
  have hgs := hasSum_succ_mul_geometric hx0 hx1
  have hms : HasSum (fun i : ℕ => Real.sqrt (N + 1) * K * (((i : ℝ) + 1) * x ^ i))
      (Real.sqrt (N + 1) * K * (1 / (1 - x) ^ 2)) := hgs.mul_left _
  have hsq : ∀ i : ℕ, Real.sqrt ((N + (i + 1) : ℕ) : ℝ) ≤ Real.sqrt (N + 1) * ((i : ℝ) + 1) := by
    intro i
    have hi : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hi, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_nonneg hN hi', mul_nonneg hi' hi', mul_nonneg (mul_nonneg hN hi') hi']
  have hb : ∀ i, Real.sqrt ((N + (i + 1) : ℕ) : ℝ) * ‖P (i + 1) - P i‖
      ≤ Real.sqrt (N + 1) * K * (((i : ℝ) + 1) * x ^ i) := fun i => by
    have h1 := mul_le_mul (hsq i) (hDn i) (norm_nonneg _) (by positivity)
    refine h1.trans (le_of_eq ?_)
    ring
  have hlim : Tendsto P atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun i : ℕ => K * x ^ i) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul K
      rwa [mul_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h0
    rw [norm_sub_rev]; exact hbd i
  obtain ⟨c, hc1, hc2⟩ := hasFib_tail (k := k) hD hD0 (fun i => by omega) hms.summable hb hlim
  refine ⟨c, hc1, hc2.trans (le_of_eq ?_)⟩
  rw [hms.tsum_eq]; ring

/-! ### The rows at zero rapidity are fibred -/

/-- The error of one fibre localization step: `C √(b+n+1) (1 + L/c)^2 e^{-cb/L}`. -/
def etaR (C c L : ℝ) (b n : ℕ) : ℝ :=
  C * Real.sqrt ((b : ℝ) + n + 1) * (1 + L / c) ^ 2 * Real.exp (-(c * b / L))

lemma etaR_nonneg {C c L : ℝ} (hC : 0 ≤ C) (b n : ℕ) : 0 ≤ etaR C c L b n := by
  unfold etaR; positivity

/-- `1/(1 - e^{-y}) ≤ 1 + 1/y`. -/
lemma inv_one_sub_exp_le {y : ℝ} (hy : 0 < y) : 1 / (1 - Real.exp (-y)) ≤ 1 + 1 / y := by
  have h1 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h2 : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp <;> ring
    rw [this]; linarith
  have h3 : 0 < y / (1 + y) := by positivity
  calc 1 / (1 - Real.exp (-y)) ≤ 1 / (y / (1 + y)) := one_div_le_one_div_of_le h3 h2
    _ = 1 + 1 / y := by field_simp; ring

/-- The numerical form of the geometric tail bound. -/
lemma geom_const_le {C c L : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hL : 0 < L) (b N : ℕ) (y : ℝ)
    (hy : 0 ≤ y) :
    Real.sqrt (N + 1) * (C * Real.exp (-(c * b / L)) * y) / (1 - Real.exp (-(c / L))) ^ 2
      ≤ C * Real.sqrt ((N : ℝ) + 1) * (1 + L / c) ^ 2 * Real.exp (-(c * b / L)) * y := by
  have hy' : 0 < c / L := by positivity
  have h1 := inv_one_sub_exp_le hy'
  have h2 : 1 + 1 / (c / L) = 1 + L / c := by rw [one_div_div]
  rw [h2] at h1
  have hpos : 0 < 1 - Real.exp (-(c / L)) := by
    have : Real.exp (-(c / L)) < 1 := by
      have := Real.exp_lt_exp.2 (show -(c / L) < 0 by linarith)
      rwa [Real.exp_zero] at this
    linarith
  have h3 : 1 / (1 - Real.exp (-(c / L))) ^ 2 ≤ (1 + L / c) ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h4 : 0 ≤ Real.sqrt (N + 1) * (C * Real.exp (-(c * b / L)) * y) := by positivity
  calc Real.sqrt (N + 1) * (C * Real.exp (-(c * b / L)) * y) / (1 - Real.exp (-(c / L))) ^ 2
      = Real.sqrt (N + 1) * (C * Real.exp (-(c * b / L)) * y)
          * (1 / (1 - Real.exp (-(c / L))) ^ 2) := by ring
    _ ≤ Real.sqrt (N + 1) * (C * Real.exp (-(c * b / L)) * y) * (1 + L / c) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

lemma exp_split (c L : ℝ) (b i : ℕ) :
    Real.exp (-(c * ((b + i : ℕ) : ℝ) / L)) = Real.exp (-(c * b / L)) * Real.exp (-(c / L)) ^ i := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

/-- Every basis word is local. -/
lemma ew_mem_HL_box (w : Word d) : ew w ∈ HL (Iv (-(Kpz.Setting.bd w : ℤ)) (2 * Kpz.Setting.bd w + 1)) :=
  single_mem_HL (suppIn_box w le_rfl) _

lemma ew_mem_H0 {w : Word d} (hw : w ≠ 0) : ew w ∈ H0 := by
  rw [mem_H0, ew_apply, if_neg (Ne.symm hw)]

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)

/-- **cor:localize-step in fibre form** (tail of `T Y`): for local `Y ∈ ℋ₀`, the vector
`T Y - E_{I_b} T Y` has a fibre at every `k`, of norm
`≤ C √(b+n+1) (1 + L/c)^2 e^{-cb/L} ‖Y‖`. -/
theorem hasFib_Trow_sub {C c L : ℝ} (hA : G.Absorbs C c L) (hC : 0 ≤ C) (hc : 0 < c)
    (hL : 0 < L) (k : ℝ) {a : ℤ} {n : ℕ} {Y : Hs d} (hY : Y ∈ HL (Iv a n)) (hY0 : Y ∈ H0)
    (b : ℕ) :
    ∃ e, HasFib k (G.Trow Y - EL (Iv (a - b) (b + n)) (G.Trow Y)) e
      ∧ ‖e‖ ≤ etaR C c L b n * ‖Y‖ := by
  have hbd : ∀ i : ℕ, ‖G.Trow Y - EL (Iv (a - b - i) (b + n + i)) (G.Trow Y)‖
      ≤ C * Real.exp (-(c * b / L)) * ‖Y‖ * Real.exp (-(c / L)) ^ i := by
    intro i
    have hl := G.localize_step hA hC a n (b + i) (toMat a n Y)
    rw [emb_eq_of_mem hY, exp_split] at hl
    have e : Iv (a - ((b + i : ℕ) : ℤ)) (b + i + n) = Iv (a - b - i) (b + n + i) := by
      rw [show a - ((b + i : ℕ) : ℤ) = a - b - i by push_cast; ring,
        show b + i + n = b + n + i by omega]
    rw [e] at hl
    refine hl.trans (le_of_eq ?_)
    ring
  have hx1 : Real.exp (-(c / L)) < 1 := by
    have h0 : 0 < c / L := by positivity
    have := Real.exp_lt_exp.2 (show -(c / L) < 0 by linarith)
    rwa [Real.exp_zero] at this
  obtain ⟨e, he1, he2⟩ := hasFib_geom_tail k (G.Trow_mem_H0 hY0) (a := fun i => a - b - i)
    (N := b + n) (fun i => Iv_subset (by push_cast; linarith) (by push_cast; linarith))
    (K := C * Real.exp (-(c * b / L)) * ‖Y‖) (Real.exp_pos _).le hx1 hbd
  refine ⟨e, ?_, ?_⟩
  · simpa using he1
  · refine he2.trans ?_
    have := geom_const_le hC hc hL b (b + n) ‖Y‖ (norm_nonneg _)
    unfold etaR
    push_cast at this ⊢
    exact this

/-- The adjoint version (for a gate with `R^* = -R`). -/
theorem hasFib_TrowA_sub {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hC : 0 ≤ C)
    (hc : 0 < c) (hL : 0 < L) (k : ℝ) {a : ℤ} {n : ℕ} {Y : Hs d} (hY : Y ∈ HL (Iv a n))
    (hY0 : Y ∈ H0) (b : ℕ) :
    ∃ e, HasFib k (G.TrowA Y - EL (Iv a (n + b)) (G.TrowA Y)) e
      ∧ ‖e‖ ≤ etaR C c L b n * ‖Y‖ := by
  have hbd : ∀ i : ℕ, ‖G.TrowA Y - EL (Iv a (n + b + i)) (G.TrowA Y)‖
      ≤ C * Real.exp (-(c * b / L)) * ‖Y‖ * Real.exp (-(c / L)) ^ i := by
    intro i
    have hl := G.localize_step_adj hA hR hC a n (b + i) (toMat a n Y)
    rw [emb_eq_of_mem hY, exp_split] at hl
    have e : Iv a (n + (b + i)) = Iv a (n + b + i) := by rw [Nat.add_assoc]
    rw [e] at hl
    refine hl.trans (le_of_eq ?_)
    ring
  have hx1 : Real.exp (-(c / L)) < 1 := by
    have h0 : 0 < c / L := by positivity
    have := Real.exp_lt_exp.2 (show -(c / L) < 0 by linarith)
    rwa [Real.exp_zero] at this
  obtain ⟨e, he1, he2⟩ := hasFib_geom_tail k (G.TrowA_mem_H0 hY0) (a := fun _ => a)
    (N := n + b) (fun i => Iv_subset le_rfl (by push_cast; linarith))
    (K := C * Real.exp (-(c * b / L)) * ‖Y‖) (Real.exp_pos _).le hx1 hbd
  refine ⟨e, ?_, ?_⟩
  · simpa using he1
  · refine he2.trans ?_
    have := geom_const_le hC hc hL b (n + b) ‖Y‖ (norm_nonneg _)
    unfold etaR
    push_cast at this ⊢
    refine this.trans (le_of_eq ?_)
    rw [add_comm (n : ℝ) (b : ℝ)]

/-- **The zero-rapidity row `T` is fibred at every `k`** (from prop:absorption). -/
theorem fibred_Trow {C c L : ℝ} (hA : G.Absorbs C c L) (hC : 0 ≤ C) (hc : 0 < c) (hL : 0 < L)
    (k : ℝ) : Fibred k G.Trow := by
  refine Fibred.of_basis G.shComm_Trow k fun w hw => ?_
  have h0 := ew_mem_H0 hw.ne_zero
  obtain ⟨e, he, -⟩ := G.hasFib_Trow_sub hA hC hc hL k (ew_mem_HL_box w) h0 0
  have h1 := hasFib_local k (EL_mem (Iv (-(Kpz.Setting.bd w : ℤ) - (0 : ℕ)) (0 + (2 * Kpz.Setting.bd w + 1)))
    (G.Trow (ew w))) (EL_mem_H0 _ (G.Trow_mem_H0 h0))
  have h2 := he.add h1
  rw [sub_add_cancel] at h2
  exact ⟨_, h2⟩

/-- **The adjoint row `T^*` is fibred at every `k`.** -/
theorem fibred_TrowA {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hC : 0 ≤ C)
    (hc : 0 < c) (hL : 0 < L) (k : ℝ) : Fibred k G.TrowA := by
  refine Fibred.of_basis G.shComm_TrowA k fun w hw => ?_
  have h0 := ew_mem_H0 hw.ne_zero
  obtain ⟨e, he, -⟩ := G.hasFib_TrowA_sub hA hR hC hc hL k (ew_mem_HL_box w) h0 0
  have h1 := hasFib_local k (EL_mem (Iv (-(Kpz.Setting.bd w : ℤ)) (2 * Kpz.Setting.bd w + 1 + 0))
    (G.TrowA (ew w))) (EL_mem_H0 _ (G.TrowA_mem_H0 h0))
  have h2 := he.add h1
  rw [sub_add_cancel] at h2
  exact ⟨_, h2⟩

/-- **cor:localize-step in fibre form**: for local `Y ∈ ℋ₀` and every `k`,
`‖T(k) Y[k] - (E_{I_b} T Y)[k]‖ ≤ C √(b+n+1) (1 + L/c)^2 e^{-cb/L} ‖Y‖`. -/
theorem fibOp_Trow_step {C c L : ℝ} (hA : G.Absorbs C c L) (hC : 0 ≤ C) (hc : 0 < c)
    (hL : 0 < L) (k : ℝ) {a : ℤ} {n : ℕ} {Y : Hs d} (hY : Y ∈ HL (Iv a n)) (hY0 : Y ∈ H0)
    (b : ℕ) :
    ‖fibOp G.Trow k (fibK k Y) - fibK k (EL (Iv (a - b) (b + n)) (G.Trow Y))‖
      ≤ etaR C c L b n * ‖Y‖ := by
  obtain ⟨e, he, hb⟩ := G.hasFib_Trow_sub hA hC hc hL k hY hY0 b
  have h1 : HasFib k (G.Trow Y) (fibOp G.Trow k (fibK k Y) : Kf d) :=
    (G.fibred_Trow hA hC hc hL k).hasFib_apply (hasFib_local k hY hY0)
  have h2 := hasFib_local k (EL_mem (Iv (a - b) (b + n)) (G.Trow Y))
    (EL_mem_H0 _ (G.Trow_mem_H0 hY0))
  have h3 := (h1.sub h2).unique he
  rw [Submodule.coe_norm, Submodule.coe_sub, coe_fibK, h3]
  exact hb

/-- The adjoint version. -/
theorem fibOp_TrowA_step {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hC : 0 ≤ C)
    (hc : 0 < c) (hL : 0 < L) (k : ℝ) {a : ℤ} {n : ℕ} {Y : Hs d} (hY : Y ∈ HL (Iv a n))
    (hY0 : Y ∈ H0) (b : ℕ) :
    ‖fibOp G.TrowA k (fibK k Y) - fibK k (EL (Iv a (n + b)) (G.TrowA Y))‖
      ≤ etaR C c L b n * ‖Y‖ := by
  obtain ⟨e, he, hb⟩ := G.hasFib_TrowA_sub hA hR hC hc hL k hY hY0 b
  have h1 : HasFib k (G.TrowA Y) (fibOp G.TrowA k (fibK k Y) : Kf d) :=
    (G.fibred_TrowA hA hR hC hc hL k).hasFib_apply (hasFib_local k hY hY0)
  have h2 := hasFib_local k (EL_mem (Iv a (n + b)) (G.TrowA Y))
    (EL_mem_H0 _ (G.TrowA_mem_H0 hY0))
  have h3 := (h1.sub h2).unique he
  rw [Submodule.coe_norm, Submodule.coe_sub, coe_fibK, h3]
  exact hb

/-- **cor:row-unitary in the fibre**: under prop:absorption the fibre row `T(k)` of a gate with
`R^* = -R` is unitary for every `k`. -/
theorem Tf_unitary {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hC : 0 ≤ C)
    (hc : 0 < c) (hL : 0 < L) (k : ℝ) : G.Tf k ∈ unitary (Kf d →L[ℂ] Kf d) := by
  have hu := G.Trow_unitary hA hR hc hL
  have h1 := G.fibred_Trow hA hC hc hL k
  have h2 := G.fibred_TrowA hA hR hC hc hL k
  rw [Unitary.mem_iff] at hu ⊢
  rw [ContinuousLinearMap.star_eq_adjoint] at hu ⊢
  constructor
  · exact fibOp_isometry h1 h2 hu.1
  · have := fibOp_mul h1 h2
    unfold Tf
    rw [← fibOp_adjoint]
    show fibOp G.Trow k * fibOp G.TrowA k = 1
    rw [← this]
    show fibOp (G.Trow * ContinuousLinearMap.adjoint G.Trow) k = 1
    rw [hu.2, fibOp_one]

end Gate

/-! ### The permutation family: fibre rows and the interface field `T_comm`

The fibre of the row `T_{s,u}` at `k` is `(symGate s u).Tf k` (sec:rows, after lem:row-K), with
`‖T_{s,u}(k)‖ ≤ 1` (`Kpz.Rows.Gate.norm_Tf_le`, fields `T_norm`, `Tu_norm`). -/

section published

variable (hd : 2 ≤ d)
include hd

/-- The zero-rapidity rows are fibred at every `k` (ext:endsym). -/
theorem fibred_row {t : ℕ} (ht : 1 ≤ t) (k : ℝ) : Fibred k ((symGate (d := d) t 0).Trow) := by
  obtain ⟨C, c, hC, hc, hA⟩ := Kpz.Rows.absorption hd
  exact (symGate t 0).fibred_Trow (hA t ht) hC.le hc (Lsec_pos t) k

theorem fibred_rowA {t : ℕ} (ht : 1 ≤ t) (k : ℝ) : Fibred k ((symGate (d := d) t 0).TrowA) := by
  obtain ⟨C, c, hC, hc, hA⟩ := Kpz.Rows.absorption hd
  exact (symGate t 0).fibred_TrowA (hA t ht) (symGate_R_star t) hC.le hc (Lsec_pos t) k

/-- `(T_t B)[k] = T_t(k) B[k]` whenever `B` has a fibre at `k`. -/
theorem hasFib_row {t : ℕ} (ht : 1 ≤ t) {k : ℝ} {B : Hs d} {b : Kf d}
    (hB : HasFib k B (b : Hs d)) : HasFib k ((symGate t 0).Trow B) ((symGate t 0).Tf k b : Kf d) :=
  (fibred_row hd ht k).hasFib_apply hB

/-- `T_t^*(k) = T_t(k)^*` and `(T_t^* B)[k] = T_t(k)^* B[k]`. -/
theorem hasFib_rowA {t : ℕ} (ht : 1 ≤ t) {k : ℝ} {B : Hs d} {b : Kf d}
    (hB : HasFib k B (b : Hs d)) :
    HasFib k ((symGate t 0).TrowA B) (ContinuousLinearMap.adjoint ((symGate t 0).Tf k) b : Kf d) := by
  have h := (fibred_rowA hd ht k).hasFib_apply hB
  rwa [Kpz.Rows.Gate.TrowA, fibOp_adjoint] at h

/-- **Field `T_comm`** (prop:rows-commute in the fibre), at every `k`. -/
theorem Tf_comm {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (k : ℝ) : (symGate (d := d) s 0).Tf k * (symGate t 0).Tf k = (symGate t 0).Tf k * (symGate s 0).Tf k := by
  unfold Kpz.Rows.Gate.Tf
  rw [← fibOp_mul (fibred_row hd hs k) (fibred_row hd ht k),
    ← fibOp_mul (fibred_row hd ht k) (fibred_row hd hs k),
    Kpz.Rows.rows_commute s t 0 0]

/-- The zero-rapidity fibre rows commute with the fibre rows at every rapidity. -/
theorem Tf_Tuf_comm {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (u : ℝ) (k : ℝ) :
    (symGate (d := d) s u).Tf k * (symGate t 0).Tf k = (symGate t 0).Tf k * (symGate s u).Tf k :=
  fibOp_comm (fibred_row hd ht k) (fibred_rowA hd ht k)
    (Kpz.Rows.rows_commute s t u 0)

/-- The fibre of a product of Fejér averages of rows is the product of the fibre averages. -/
theorem fibOp_prodOp_rows (G : List (ℕ × ℕ)) (hG : Kpz.Valid G) (k : ℝ) :
    fibOp (Kpz.prodOp (fun s => (symGate (d := d) s 0).Trow) G) k = Kpz.prodOp (fun s => (symGate s 0).Tf k) G :=
  fibOp_prodOp G fun p hp => fibred_row hd (hG p hp).1 k

end published

end Kpz.Rows
