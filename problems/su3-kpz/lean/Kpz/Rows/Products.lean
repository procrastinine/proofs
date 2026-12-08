import Kpz.LaxChain.FibreBasic
import Kpz.Rows.Absorb
import Kpz.Rows.SwapCharge

/-!
# Localization of products of rows in `ℋ` (prop:localize-products)

**prop:localize-products**, `ℋ` part.  For `G = F_{s_p,N_p} ⋯ F_{s_1,N_1}`
(`Kpz.prodOp`, `F_{s,N} = N^{-1} Σ_{n<N} T_s^n`, `T_s` the zero-rapidity row), `β ≥ 1`,
`Υ ≥ 3` with `B(G) ≤ Υ` and `s_i ≤ Υ`, and a vector `x ∈ ℋ_{[0,1]}` with `‖x‖ ≤ √2` (e.g. `𝗑`),
there is a local `O`, supported in an interval of length
`R ≤ max 2 (C_loc β (log Υ)² (1 + B(G)))`, with `‖G^*G x - O‖ ≤ Υ^{-β}` (`localize_products`).

The proof follows the manuscript: every row step `w_r` is followed by the conditional
expectation onto the support interval enlarged by `b_r = ⌈K β L_{t_r} log Υ⌉` sites on the side
to which `w_r` grows support, and cor:localize-step bounds each error.  Instead of expanding
`G^*G` into a convex combination of words, the bookkeeping is done compositionally with the
predicate `Apx S v ε M a n` (`v` is `ε`-close to a vector of `S` of norm `≤ M` in
`ℋ_{[a,a+n-1]}`), which is stable under row steps (`Apx.step`, `Apx.stepAdj`), powers, Fejér
averages (convexity) and products (`Apx.prod`, `Apx.prodAdj`).  The set `S` is any set stable
under `E_Λ T_t`, `E_Λ T_t^*` and averages (`RowStable`); `localize_products_S` keeps the
approximant in `S`, `localize_products` is the case `S = ℋ`, and `Kpz/Rows/Reality.lean` applies it
to `S = ℛ'` (lem:reality).

**Departures.**  Only the `ℋ` norm is controlled; the fibre statement (for almost every `k`,
with the factors `√(|J_r| + L_t)`) and the properties of `O[k]` are in `Kpz.Fibre`.  The statement
`O ∈ ℛ'` is `localize_products_R` in `Kpz/Rows/Reality.lean`.  The error bound
needs no `√(|J_r|+L)` factor in `ℋ`, so `b_r` is chosen with that simplification.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix Finset Complex Kpz.Lax Filter Topology
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-- A set of vectors stable under `E_Λ T_t`, `E_Λ T_t^*` (the rows of the gates of `Fm`) and
averages. -/
def RowStable (Fm : GateFam d) (S : Set (Hs d)) : Prop :=
  (∀ (t : ℕ) (Λ : Set ℤ) (Y : Hs d), Y ∈ S → EL Λ ((Fm.G t).Trow Y) ∈ S) ∧
  (∀ (t : ℕ) (Λ : Set ℤ) (Y : Hs d), Y ∈ S → EL Λ ((Fm.G t).TrowA Y) ∈ S) ∧
  (∀ (N : ℕ) (f : ℕ → Hs d), (∀ m ∈ range N, f m ∈ S) → ((N : ℂ)⁻¹) • ∑ m ∈ range N, f m ∈ S)

lemma RowStable.zero_mem {Fm : GateFam d} {S : Set (Hs d)} (hS : RowStable Fm S) : (0 : Hs d) ∈ S := by
  simpa using hS.2.2 0 (fun _ => 0) (by simp)

lemma rowStable_univ (Fm : GateFam d) : RowStable Fm (Set.univ : Set (Hs d)) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- `v` is within `ε` of a vector of `S` of norm at most `M` supported in `[a, a+n-1]`. -/
def Apx (S : Set (Hs d)) (v : Hs d) (ε M : ℝ) (a : ℤ) (n : ℕ) : Prop :=
  ∃ Y : Hs d, Y ∈ S ∧ Y ∈ HL (Iv a n) ∧ ‖v - Y‖ ≤ ε ∧ ‖Y‖ ≤ M

variable {S : Set (Hs d)} {Fm : GateFam d}

lemma Apx.nonneg {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) : 0 ≤ ε ∧ 0 ≤ M := by
  obtain ⟨Y, -, -, h1, h2⟩ := h
  exact ⟨(norm_nonneg _).trans h1, (norm_nonneg _).trans h2⟩

lemma Apx.mono {v : Hs d} {ε ε' M : ℝ} {a a' : ℤ} {n n' : ℕ} (h : Apx S v ε M a n)
    (hI : Iv a n ⊆ Iv a' n') (hε : ε ≤ ε') : Apx S v ε' M a' n' := by
  obtain ⟨Y, hYS, hY, h1, h2⟩ := h
  exact ⟨Y, hYS, HL_mono hI hY, h1.trans hε, h2⟩

/-- One forward row step followed by `E_{[a-b, a+n-1]}` (cor:localize-step). -/
theorem Apx.step (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C) {t : ℕ}
    (ht : 1 ≤ t) (b : ℕ) {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) :
    Apx S ((Fm.G t).Trow v) (ε + C * Real.exp (-(c * b / Lsec t)) * M) M (a - b) (b + n) := by
  obtain ⟨Y, hYS, hY, h1, h2⟩ := h
  refine ⟨EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y), hS.1 t _ Y hYS, EL_mem _ _, ?_,
    (norm_EL_le _ _).trans (((Fm.G _).norm_Trow_apply_le _).trans h2)⟩
  have hl := (Fm.G t).localize_step (hA t ht) hC a n b (toMat a n Y)
  rw [emb_eq_of_mem hY] at hl
  have hK : 0 ≤ C * Real.exp (-(c * b / Lsec t)) := mul_nonneg hC (Real.exp_pos _).le
  calc ‖(Fm.G t).Trow v - EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y)‖
      = ‖(Fm.G t).Trow (v - Y) + ((Fm.G t).Trow Y - EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y))‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖(Fm.G t).Trow (v - Y)‖ + ‖(Fm.G t).Trow Y - EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y)‖ :=
        norm_add_le _ _
    _ ≤ ε + C * Real.exp (-(c * b / Lsec t)) * M :=
        add_le_add (((Fm.G _).norm_Trow_apply_le _).trans h1) (hl.trans (mul_le_mul_of_nonneg_left h2 hK))

/-- One adjoint row step followed by `E_{[a, a+n-1+b]}`. -/
theorem Apx.stepAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C) {t : ℕ}
    (ht : 1 ≤ t) (b : ℕ) {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) :
    Apx S ((Fm.G t).TrowA v) (ε + C * Real.exp (-(c * b / Lsec t)) * M) M a (n + b) := by
  obtain ⟨Y, hYS, hY, h1, h2⟩ := h
  refine ⟨EL (Iv a (n + b)) ((Fm.G t).TrowA Y), hS.2.1 t _ Y hYS, EL_mem _ _, ?_,
    (norm_EL_le _ _).trans (((Fm.G _).norm_TrowA_apply_le _).trans h2)⟩
  have hl := (Fm.G t).localize_step_adj (hA t ht) (hR t ht) hC a n b (toMat a n Y)
  rw [emb_eq_of_mem hY] at hl
  have hK : 0 ≤ C * Real.exp (-(c * b / Lsec t)) := mul_nonneg hC (Real.exp_pos _).le
  calc ‖(Fm.G t).TrowA v - EL (Iv a (n + b)) ((Fm.G t).TrowA Y)‖
      = ‖(Fm.G t).TrowA (v - Y) + ((Fm.G t).TrowA Y - EL (Iv a (n + b)) ((Fm.G t).TrowA Y))‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖(Fm.G t).TrowA (v - Y)‖ + ‖(Fm.G t).TrowA Y - EL (Iv a (n + b)) ((Fm.G t).TrowA Y)‖ :=
        norm_add_le _ _
    _ ≤ ε + C * Real.exp (-(c * b / Lsec t)) * M :=
        add_le_add (((Fm.G _).norm_TrowA_apply_le _).trans h1) (hl.trans (mul_le_mul_of_nonneg_left h2 hK))

theorem Apx.pow (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C) {t : ℕ}
    (ht : 1 ≤ t) (b : ℕ) {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) : ∀ m : ℕ,
    Apx S (((Fm.G t).Trow ^ m) v) (ε + m * (C * Real.exp (-(c * b / Lsec t)) * M)) M
      (a - ((m * b : ℕ) : ℤ)) (m * b + n)
  | 0 => by simpa using h
  | m + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    refine ((Apx.pow hS hA hC ht b h m).step hS hA hC ht b).mono (fun y hy => ?_) (le_of_eq ?_)
    · rw [Nat.succ_mul]
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · push_cast; ring

theorem Apx.powAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C) {t : ℕ}
    (ht : 1 ≤ t) (b : ℕ) {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) : ∀ m : ℕ,
    Apx S (((Fm.G t).TrowA ^ m) v) (ε + m * (C * Real.exp (-(c * b / Lsec t)) * M)) M a (n + m * b)
  | 0 => by simpa using h
  | m + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    refine ((Apx.powAdj hS hA hR hC ht b h m).stepAdj hS hA hR hC ht b).mono (fun y hy => ?_)
      (le_of_eq ?_)
    · rw [Nat.succ_mul]
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · push_cast; ring

/-- Convex combinations of approximable vectors. -/
lemma Apx.avg (hS : RowStable Fm S) {N : ℕ} (hN : 0 < N) {f : ℕ → Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ}
    (h : ∀ m ∈ range N, Apx S (f m) ε M a n) :
    Apx S (((N : ℂ)⁻¹) • ∑ m ∈ range N, f m) ε M a n := by
  have h' : ∀ m ∈ range N, ∃ Y : Hs d, Y ∈ S ∧ Y ∈ HL (Iv a n) ∧ ‖f m - Y‖ ≤ ε ∧ ‖Y‖ ≤ M := h
  choose! Y hY using h'
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnorm : ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  refine ⟨((N : ℂ)⁻¹) • ∑ m ∈ range N, Y m, hS.2.2 N Y fun m hm => (hY m hm).1,
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm => (hY m hm).2.1), ?_, ?_⟩
  · rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, hnorm]
    calc (N : ℝ)⁻¹ * ‖∑ m ∈ range N, (f m - Y m)‖
        ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N, ‖f m - Y m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNr.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _m ∈ range N, ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hY m hm).2.2.1)
            (inv_nonneg.2 hNr.le)
      _ = ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  · rw [norm_smul, hnorm]
    calc (N : ℝ)⁻¹ * ‖∑ m ∈ range N, Y m‖ ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N, ‖Y m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNr.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _m ∈ range N, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hY m hm).2.2.2)
            (inv_nonneg.2 hNr.le)
      _ = M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

lemma fejer_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (N : ℕ) (v : H) : fejer T N v = ((N : ℂ)⁻¹) • ∑ m ∈ range N, (T ^ m) v := by
  rw [fejer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]

lemma adjoint_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ∀ m : ℕ,
    ContinuousLinearMap.adjoint (T ^ m) = (ContinuousLinearMap.adjoint T) ^ m
  | 0 => by rw [pow_zero, pow_zero]; exact ContinuousLinearMap.adjoint_id
  | m + 1 => by
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_pow T m]; rfl

lemma adjoint_fejer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (N : ℕ) :
    ContinuousLinearMap.adjoint (fejer T N) = fejer (ContinuousLinearMap.adjoint T) N := by
  unfold fejer
  rw [LinearIsometryEquiv.map_smulₛₗ, map_sum]
  simp only [adjoint_pow]
  congr 1
  rw [map_inv₀, Complex.conj_natCast]

/-- A Fejér average of forward rows. -/
theorem Apx.favg (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C) {t : ℕ}
    (ht : 1 ≤ t) (b : ℕ) (N : ℕ) {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) :
    Apx S (Kpz.fejer ((Fm.G t).Trow) N v) (ε + ((N - 1 : ℕ) : ℝ) * (C * Real.exp (-(c * b / Lsec t)) * M)) M
      (a - (((N - 1) * b : ℕ) : ℤ)) ((N - 1) * b + n) := by
  obtain ⟨hε, hM⟩ := h.nonneg
  have hK : 0 ≤ C * Real.exp (-(c * b / Lsec t)) * M :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hM
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, hS.zero_mem, Submodule.zero_mem _, ?_, by simpa using hM⟩
    rw [fejer_apply]; simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero,
      norm_zero]
    positivity
  · rw [fejer_apply]
    refine Apx.avg hS hN fun m hm => ?_
    have hmN : m ≤ N - 1 := by have := Finset.mem_range.1 hm; omega
    have hmb : m * b ≤ (N - 1) * b := Nat.mul_le_mul_right b hmN
    refine (Apx.pow hS hA hC ht b h m).mono (fun y hy => ?_) ?_
    · simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · have : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.2 hmN
      nlinarith

/-- A Fejér average of adjoint rows. -/
theorem Apx.favgAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C) {t : ℕ}
    (ht : 1 ≤ t) (b : ℕ) (N : ℕ) {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : Apx S v ε M a n) :
    Apx S (ContinuousLinearMap.adjoint (Kpz.fejer ((Fm.G t).Trow) N) v)
      (ε + ((N - 1 : ℕ) : ℝ) * (C * Real.exp (-(c * b / Lsec t)) * M)) M
      a (n + (N - 1) * b) := by
  obtain ⟨hε, hM⟩ := h.nonneg
  have hK : 0 ≤ C * Real.exp (-(c * b / Lsec t)) * M :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hM
  rw [adjoint_fejer]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, hS.zero_mem, Submodule.zero_mem _, ?_, by simpa using hM⟩
    rw [fejer_apply]; simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero,
      norm_zero]
    positivity
  · rw [fejer_apply]
    refine Apx.avg hS hN fun m hm => ?_
    have hmN : m ≤ N - 1 := by have := Finset.mem_range.1 hm; omega
    have hmb : m * b ≤ (N - 1) * b := Nat.mul_le_mul_right b hmN
    refine (Apx.powAdj hS hA hR hC ht b h m).mono (fun y hy => ?_) ?_
    · simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · have : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.2 hmN
      nlinarith

/-- The total left (or right) growth `Σ_i (N_i - 1) b(s_i)`. -/
def grow (b : ℕ → ℕ) (G : List (ℕ × ℕ)) : ℕ := (G.map fun p => (p.2 - 1) * b p.1).sum

/-- The total error per unit norm `Σ_i (N_i - 1) C e^{-c b(s_i)/L_{s_i}}`. -/
def errG (C c : ℝ) (b : ℕ → ℕ) (G : List (ℕ × ℕ)) : ℝ :=
  (G.map fun p => ((p.2 - 1 : ℕ) : ℝ) * (C * Real.exp (-(c * b p.1 / Lsec p.1)))).sum

/-- A product of Fejér averages of forward rows. -/
theorem Apx.prod (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C)
    (b : ℕ → ℕ) :
    ∀ (G : List (ℕ × ℕ)), (∀ p ∈ G, 1 ≤ p.1) → ∀ {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ},
    Apx S v ε M a n →
    Apx S (prodOp (fun s => (Fm.G s).Trow) G v) (ε + errG C c b G * M) M (a - grow b G) (grow b G + n)
  | [], _, v, ε, M, a, n, h => by simpa [prodOp, errG, grow] using h
  | p :: G, hG, v, ε, M, a, n, h => by
    have ih := Apx.prod hS hA hC b G (fun q hq => hG q (List.mem_cons_of_mem _ hq)) h
    have := ih.favg hS hA hC (hG p List.mem_cons_self) (b p.1) p.2
    rw [prodOp, ContinuousLinearMap.mul_apply]
    refine this.mono (fun y hy => ?_) (le_of_eq ?_)
    · simp only [grow, List.map_cons, List.sum_cons] at hy ⊢
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · simp only [errG, List.map_cons, List.sum_cons]; ring

/-- The adjoint of a product of Fejér averages. -/
theorem Apx.prodAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C)
    (b : ℕ → ℕ) :
    ∀ (G : List (ℕ × ℕ)), (∀ p ∈ G, 1 ≤ p.1) → ∀ {v : Hs d} {ε M : ℝ} {a : ℤ} {n : ℕ},
    Apx S v ε M a n →
    Apx S (ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Trow) G) v) (ε + errG C c b G * M) M
      a (n + grow b G)
  | [], _, v, ε, M, a, n, h => by
    show Apx S (ContinuousLinearMap.adjoint (1 : Hs d →L[ℂ] Hs d) v) _ _ _ _
    rw [show ContinuousLinearMap.adjoint (1 : Hs d →L[ℂ] Hs d) = 1 from
      ContinuousLinearMap.adjoint_id]
    simpa [errG, grow] using h
  | p :: G, hG, v, ε, M, a, n, h => by
    have h1 := h.favgAdj hS hA hR hC (hG p List.mem_cons_self) (b p.1) p.2
    have h2 := Apx.prodAdj hS hA hR hC b G (fun q hq => hG q (List.mem_cons_of_mem _ hq)) h1
    rw [prodOp, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply]
    refine h2.mono (fun y hy => ?_) (le_of_eq ?_)
    · simp only [grow, List.map_cons, List.sum_cons] at hy ⊢
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · simp only [errG, List.map_cons, List.sum_cons]; ring

/-! ### The choice of `b` and the final bounds -/

lemma list_sum_le_mul {G : List (ℕ × ℕ)} {f : ℕ × ℕ → ℝ} {g : ℕ × ℕ → ℕ} {k : ℝ}
    (h : ∀ p ∈ G, f p ≤ k * g p) : (G.map f).sum ≤ k * ((G.map g).sum : ℝ) := by
  induction G with
  | nil => simp
  | cons p G ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

lemma Lsec_le {s Υ : ℕ} (hs : 1 ≤ s) (hsΥ : s ≤ Υ) (hΥ : 3 ≤ Υ) :
    Lsec s ≤ 8 * (s : ℝ) ^ 2 * Real.log Υ := by
  unfold Lsec
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hΥ' : (3 : ℝ) ≤ Υ := by exact_mod_cast hΥ
  have hsΥ' : (s : ℝ) ≤ Υ := by exact_mod_cast hsΥ
  have h1 : ((s : ℝ) + 1) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by nlinarith
  have h2 : Real.log (2 + s) ≤ 2 * Real.log Υ := by
    rw [← Real.log_rpow (by linarith), show ((Υ : ℝ) ^ (2 : ℝ)) = (Υ : ℝ) ^ 2 by norm_cast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h3 : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ ((s : ℝ) + 1) ^ 2 := by positivity
  nlinarith

lemma len_term {K β l s L bb : ℝ} (hK : 0 ≤ K) (hβ : 1 ≤ β) (hl : 1 ≤ l) (hs : 1 ≤ s)
    (hL : L ≤ 8 * s ^ 2 * l) (hb : bb ≤ K * β * L * l + 1) :
    bb ≤ (8 * K + 1) * β * l ^ 2 * s ^ 2 := by
  have h1 : K * β * L * l ≤ 8 * K * β * l ^ 2 * s ^ 2 := by
    have hKβ : 0 ≤ K * β := by positivity
    have := mul_le_mul_of_nonneg_left hL hKβ
    have hl0 : 0 ≤ l := by linarith
    have := mul_le_mul_of_nonneg_right this hl0
    nlinarith
  have h2 : 1 ≤ β * l ^ 2 * s ^ 2 := by
    have : (1 : ℝ) ≤ l ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ β * l ^ 2 * s ^ 2 := by gcongr
  nlinarith

lemma len_final {K β l g cst : ℝ} (hK : 0 ≤ K) (hβ : 1 ≤ β) (hl : 1 ≤ l) (hc : 0 ≤ cst)
    (hg : g ≤ (8 * K + 1) * β * l ^ 2 * cst) :
    g + 2 + g ≤ (16 * K + 4) * β * l ^ 2 * (1 + cst) := by
  have hbl : 1 ≤ β * l ^ 2 := by nlinarith
  nlinarith

lemma err_final {A C β l Υ : ℝ} (hA0 : 0 ≤ A) (hC : 0 < C)
    (hA1 : Real.log (2 * Real.sqrt 2 * C) ≤ A) (hβ : 1 ≤ β) (hl : 1 ≤ l) (hΥ : 0 < Υ)
    (hlΥ : l = Real.log Υ) :
    2 * Real.sqrt 2 * C * Real.exp (-((2 + A) * β * l)) * Υ ≤ Real.exp (-(β * l)) := by
  have h22 : (0 : ℝ) < 2 * Real.sqrt 2 * C := by positivity
  have hβl : 1 ≤ β * l := one_le_mul_of_one_le_of_one_le hβ hl
  rw [← Real.exp_log h22, ← Real.exp_log hΥ, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [← hlΥ]
  have : A ≤ A * (β * l) := le_mul_of_one_le_right hA0 hβl
  nlinarith

/-- **prop:localize-products**, `ℋ` part, with the approximant in a row-stable set
`S`, for a family `Fm` of skew gates with absorption.  There is `C_loc` such that for every product `G` of Fejér
averages of zero-rapidity rows with `B(G) ≤ Υ`, `s_i ≤ Υ`, `β ≥ 1`, `Υ ≥ 3`, and every
`x ∈ S ∩ ℋ_{[0,1]}` with `‖x‖ ≤ √2`, there is `O ∈ S ∩ ℋ_{[a, a+R-1]}`,
`2 ≤ R ≤ max 2 (C_loc β (log Υ)² (1 + B(G)))`, with `‖G^*G x - O‖ ≤ Υ^{-β}`. -/
theorem localize_products_S (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew)
    (hC : 0 < C)
    (hc : 0 < c) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) → ∀ x : Hs d, x ∈ HL (Iv 0 2) → ‖x‖ ≤ Real.sqrt 2 →
      x ∈ S →
      ∃ (a : ℤ) (R : ℕ) (O : Hs d), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧ O ∈ S ∧
        ‖ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Trow) G)
            (prodOp (fun s => (Fm.G s).Trow) G x) - O‖ ≤ ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max 0 (Real.log (2 * Real.sqrt 2 * C)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hAdef ▸ le_max_left _ _
  have hA1 : Real.log (2 * Real.sqrt 2 * C) ≤ A := hAdef ▸ le_max_right _ _
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 + A) / c := ⟨_, rfl⟩
  have hK : 0 < K := hKdef ▸ div_pos (by linarith) hc
  have hcK : c * K = 2 + A := by rw [hKdef]; field_simp
  refine ⟨16 * K + 4, by positivity, ?_⟩
  intro G β Υ hG hβ hΥ hcost hsΥ x hx hxn hxS
  have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hΥ' : (3 : ℝ) ≤ Υ := by exact_mod_cast hΥ
  obtain ⟨l, hlΥ⟩ : ∃ l : ℝ, l = Real.log Υ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := hlΥ ▸ (one_lt_log_three).le.trans (Real.log_le_log (by norm_num) hΥ')
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, b = fun t => ⌈K * β * Lsec t * l⌉₊ := ⟨_, rfl⟩
  have hb_ge : ∀ t, K * β * Lsec t * l ≤ (b t : ℝ) := fun t => by rw [hbdef]; exact Nat.le_ceil _
  have hb_le : ∀ t, (b t : ℝ) ≤ K * β * Lsec t * l + 1 := fun t => by
    rw [hbdef]
    have := Lsec_pos t
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hG1 : ∀ p ∈ G, 1 ≤ p.1 := fun p hp => (hG p hp).1
  have h0 : Apx S x 0 (Real.sqrt 2) 0 2 := ⟨x, hxS, hx, by simp, hxn⟩
  have h2 := (Apx.prod hS hA hC.le b G hG1 h0).prodAdj hS hA hR hC.le b G hG1
  obtain ⟨O, hOS, hO, herr, -⟩ := h2
  refine ⟨0 - grow b G, grow b G + 2 + grow b G, O, by omega, ?_, hO, hOS, herr.trans ?_⟩
  · -- the length bound
    have hcostR : (cost G : ℝ) = (((G.map fun p : ℕ × ℕ => p.2 * p.1 ^ 2).sum : ℕ) : ℝ) := rfl
    have hgrow : (grow b G : ℝ) ≤ (8 * K + 1) * β * l ^ 2 * cost G := by
      have e : (grow b G : ℝ) = (G.map fun p => (((p.2 - 1) * b p.1 : ℕ) : ℝ)).sum := by
        unfold grow; rw [Nat.cast_list_sum, List.map_map]; rfl
      rw [e, hcostR]
      refine list_sum_le_mul fun p hp => ?_
      have hs : (1 : ℝ) ≤ p.1 := by exact_mod_cast (hG p hp).1
      have hb2 := len_term hK.le hβ' hl1 hs
        (hlΥ ▸ Lsec_le (hG p hp).1 (hsΥ p hp) hΥ) (hb_le p.1)
      have hN : (((p.2 - 1 : ℕ)) : ℝ) ≤ p.2 := Nat.cast_le.2 (Nat.sub_le _ _)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      calc ((p.2 - 1 : ℕ) : ℝ) * (b p.1 : ℝ)
          ≤ (p.2 : ℝ) * ((8 * K + 1) * β * l ^ 2 * (p.1 : ℝ) ^ 2) :=
            mul_le_mul hN hb2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (8 * K + 1) * β * l ^ 2 * ((p.2 : ℝ) * (p.1 : ℝ) ^ 2) := by ring
    have hfin := len_final hK.le hβ' hl1 (Nat.cast_nonneg _) hgrow
    refine le_max_of_le_right ?_
    rw [← hlΥ]
    have e2 : ((grow b G + 2 + grow b G : ℕ) : ℝ) = (grow b G : ℝ) + 2 + grow b G := by push_cast; ring
    rw [e2]; exact hfin
  · -- the error bound
    have hl0 : (0 : ℝ) < Υ := by linarith
    have hterm : ∀ p ∈ G, ((p.2 - 1 : ℕ) : ℝ) * (C * Real.exp (-(c * b p.1 / Lsec p.1)))
        ≤ (C * Real.exp (-((2 + A) * β * l))) * (p.2 : ℝ) := fun p hp => by
      have hLp := Lsec_pos p.1
      have hexp : -(c * b p.1 / Lsec p.1) ≤ -((2 + A) * β * l) := by
        rw [neg_le_neg_iff, le_div_iff₀ hLp]
        have := mul_le_mul_of_nonneg_left (hb_ge p.1) hc.le
        rw [← hcK]; nlinarith
      have h1 := Real.exp_le_exp.2 hexp
      have hN : (((p.2 - 1 : ℕ)) : ℝ) ≤ p.2 := Nat.cast_le.2 (Nat.sub_le _ _)
      have hC1 : 0 ≤ C * Real.exp (-(c * b p.1 / Lsec p.1)) := by positivity
      calc ((p.2 - 1 : ℕ) : ℝ) * (C * Real.exp (-(c * b p.1 / Lsec p.1)))
          ≤ (p.2 : ℝ) * (C * Real.exp (-((2 + A) * β * l))) :=
            mul_le_mul hN (mul_le_mul_of_nonneg_left h1 hC.le) hC1 (Nat.cast_nonneg _)
        _ = _ := by ring
    have hsumN : (G.map Prod.snd).sum ≤ Υ := by
      refine le_trans ?_ hcost
      unfold cost
      refine List.sum_le_sum fun p hp => ?_
      have := (hG p hp).1
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hE : errG C c b G ≤ C * Real.exp (-((2 + A) * β * l)) * Υ := by
      unfold errG
      refine (list_sum_le_mul (g := Prod.snd) hterm).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsumN) (by positivity)
    have hpow : ((Υ : ℝ) ^ β)⁻¹ = Real.exp (-(β * l)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, hlΥ, Real.exp_log hl0]
    have hfin := err_final hA0 hC hA1 hβ' hl1 hl0 hlΥ
    rw [hpow]
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hE2 := mul_le_mul_of_nonneg_right hE hs2
    nlinarith

/-- **prop:localize-products**, `ℋ` part, for a family `Fm` of skew gates with absorption.
There is
`C_loc` such that for every product `G` of Fejér averages of zero-rapidity rows with
`B(G) ≤ Υ`, `s_i ≤ Υ`, `β ≥ 1`, `Υ ≥ 3`, and every `x ∈ ℋ_{[0,1]}` with `‖x‖ ≤ √2`, there is
`O ∈ ℋ_{[a, a+R-1]}`, `2 ≤ R ≤ max 2 (C_loc β (log Υ)² (1 + B(G)))`, with
`‖G^*G x - O‖ ≤ Υ^{-β}`. -/
theorem localize_products (Fm : GateFam d) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) → ∀ x : Hs d, x ∈ HL (Iv 0 2) → ‖x‖ ≤ Real.sqrt 2 →
      ∃ (a : ℤ) (R : ℕ) (O : Hs d), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧
        ‖ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Trow) G)
            (prodOp (fun s => (Fm.G s).Trow) G x) - O‖ ≤ ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨Cloc, hCloc, h⟩ := localize_products_S (rowStable_univ Fm) hA hR hC hc
  refine ⟨Cloc, hCloc, fun G β Υ hG hβ hΥ hcost hs x hx hxn => ?_⟩
  obtain ⟨a, R, O, h1, h2, h3, -, h4⟩ := h G β Υ hG hβ hΥ hcost hs x hx hxn trivial
  exact ⟨a, R, O, h1, h2, h3, h4⟩

/-- **prop:localize-products** for `𝗑` under the hypothesis prop:absorption. -/
theorem localize_products_x (hd : 2 ≤ d) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) → ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 →
      trace q = 0 →
      ∃ (a : ℤ) (R : ℕ) (O : Hs d), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧
        ‖ContinuousLinearMap.adjoint (prodOp (fun s => (symGate s 0).Trow) G)
            (prodOp (fun s => (symGate s 0).Trow) G (xv q)) - O‖ ≤ ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨C, c, hC, hc, hB⟩ := absorption hd
  obtain ⟨Cloc, hCloc, h⟩ := localize_products (symFam d) hB symFam_skew hC hc
  exact ⟨Cloc, hCloc, fun G β Υ hG hβ hΥ hcost hs q hqH hq0 hq =>
    h G β Υ hG hβ hΥ hcost hs (xv q) (emb_mem 0 _) (norm_xv hqH hq0 hq).le⟩

end Kpz.Rows
