import Kpz.CurrentBound.OneRow

/-!
# prop:localize-products in the fibre and the field `localize_mixed`

prop:localize-products (fibre statement), cor:mixed, rem:uniform-null.

The compositional bookkeeping of `Kpz/Rows/Products.lean` is repeated in the fibre norm.
`FApx k S v ε M a n`: the fibre vector `v ∈ 𝒦_f` is within `ε` (in `𝒦_f`) of `Y[k]` for some
`Y ∈ S ∩ ℋ_0 ∩ ℋ_{[a,a+n-1]}` with `‖Y‖ ≤ M`.  One row step costs
`C √(Λ+1) (1 + L_t/c)² e^{-cb/L_t} M` (`fibOp_Trow_step`: the fibre form of cor:localize-step;
`Λ` is a cap for the lengths of all intervals that occur), and the calculus is stable under
powers, Fejér averages and products.  Since the fibre rows are fibred at every `k`, everything
holds at **every** `k`: the manuscript's "for almost every `k`" and the uniform null set of
rem:uniform-null are not needed.

* `localize_fib`: prop:localize-products in the fibre, with `O ∈ S ∩ ℋ_0` local.
* `localize_mixed_fib`: **field `localize_mixed`** at every `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.Setting

open Kpz.Lax

variable {d : ℕ} [NeZero d] {S : Set (Hs d)} {Fm : GateFam d}

/-! ### The error of one step, with a cap `Λ` on the lengths -/

/-- `C √(Λ+1) (1 + L_t/c)² e^{-cb/L_t}`. -/
def eC (C c : ℝ) (Λ t b : ℕ) : ℝ :=
  C * Real.sqrt ((Λ : ℝ) + 1) * (1 + Lsec t / c) ^ 2 * Real.exp (-(c * b / Lsec t))

lemma eC_nonneg {C c : ℝ} (hC : 0 ≤ C) (Λ t b : ℕ) : 0 ≤ eC C c Λ t b :=
  mul_nonneg (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (sq_nonneg _)) (Real.exp_pos _).le

lemma etaR_le_eC {C c : ℝ} (hC : 0 ≤ C) {Λ t b n : ℕ} (h : b + n ≤ Λ) :
    etaR C c (Lsec t) b n ≤ eC C c Λ t b := by
  have h0 : ((b + n : ℕ) : ℝ) ≤ Λ := by exact_mod_cast h
  have h1 : Real.sqrt ((b : ℝ) + n + 1) ≤ Real.sqrt ((Λ : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by push_cast at h0; linarith)
  unfold etaR eC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 hC) (sq_nonneg _)) (Real.exp_pos _).le

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)

/-- The fibre of the adjoint row. -/
def TfA (k : ℝ) : Kf d →L[ℂ] Kf d := fibOp G.TrowA k

lemma adjoint_Tf (k : ℝ) : ContinuousLinearMap.adjoint (G.Tf k) = G.TfA k :=
  (fibOp_adjoint G.Trow k).symm

lemma TfA_norm (k : ℝ) : ‖G.TfA k‖ ≤ 1 :=
  (norm_fibOp_le _ k).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact G.norm_TrowA_apply_le v)

end Gate

lemma fibK_zero (k : ℝ) : fibK k (0 : Hs d) = 0 :=
  Subtype.ext (by rw [coe_fibK, fib_of_Kf k (Submodule.zero_mem _)]; rfl)

/-! ### The calculus -/

/-- `v ∈ 𝒦_f` is within `ε` of the fibre `Y[k]` of a vector `Y ∈ S ∩ ℋ_0` of norm at most `M`
supported in `[a, a+n-1]`. -/
def FApx (k : ℝ) (S : Set (Hs d)) (v : Kf d) (ε M : ℝ) (a : ℤ) (n : ℕ) : Prop :=
  ∃ Y : Hs d, Y ∈ S ∧ Y ∈ HL (Iv a n) ∧ Y ∈ H0 ∧ ‖v - fibK k Y‖ ≤ ε ∧ ‖Y‖ ≤ M

variable {k : ℝ}

lemma FApx.nonneg {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ} (h : FApx k S v ε M a n) :
    0 ≤ ε ∧ 0 ≤ M := by
  obtain ⟨Y, -, -, -, h1, h2⟩ := h
  exact ⟨(norm_nonneg _).trans h1, (norm_nonneg _).trans h2⟩

lemma FApx.mono {v : Kf d} {ε ε' M : ℝ} {a a' : ℤ} {n n' : ℕ} (h : FApx k S v ε M a n)
    (hI : Iv a n ⊆ Iv a' n') (hε : ε ≤ ε') : FApx k S v ε' M a' n' := by
  obtain ⟨Y, hYS, hY, hY0, h1, h2⟩ := h
  exact ⟨Y, hYS, HL_mono hI hY, hY0, h1.trans hε, h2⟩

/-- One forward fibre row step (cor:localize-step in the fibre). -/
theorem FApx.step (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C)
    (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) {Λ : ℕ} {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ}
    (h : FApx k S v ε M a n) (hΛ : b + n ≤ Λ) :
    FApx k S ((Fm.G t).Tf k v) (ε + eC C c Λ t b * M) M (a - b) (b + n) := by
  obtain ⟨Y, hYS, hY, hY0, h1, h2⟩ := h
  refine ⟨EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y), hS.1 t _ Y hYS, EL_mem _ _,
    EL_mem_H0 _ ((Fm.G _).Trow_mem_H0 hY0), ?_,
    (norm_EL_le _ _).trans (((Fm.G _).norm_Trow_apply_le _).trans h2)⟩
  have hl : ‖(Fm.G t).Tf k (fibK k Y) - fibK k (EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y))‖
      ≤ etaR C c (Lsec t) b n * ‖Y‖ :=
        (Fm.G t).fibOp_Trow_step (hA t ht) hC hc (Lsec_pos t) k hY hY0 b
  have hK : 0 ≤ eC C c Λ t b := eC_nonneg hC Λ t b
  have hT : ‖(Fm.G t).Tf k (v - fibK k Y)‖ ≤ ε := by
    refine (((Fm.G t).Tf k).le_opNorm _).trans (le_trans ?_ h1)
    exact mul_le_of_le_one_left (norm_nonneg _) ((Fm.G t).norm_Tf_le k)
  calc ‖(Fm.G t).Tf k v - fibK k (EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y))‖
      = ‖(Fm.G t).Tf k (v - fibK k Y)
          + ((Fm.G t).Tf k (fibK k Y) - fibK k (EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y)))‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖(Fm.G t).Tf k (v - fibK k Y)‖
          + ‖(Fm.G t).Tf k (fibK k Y) - fibK k (EL (Iv (a - b) (b + n)) ((Fm.G t).Trow Y))‖ :=
        norm_add_le _ _
    _ ≤ ε + eC C c Λ t b * M :=
        add_le_add hT (hl.trans ((mul_le_mul_of_nonneg_right (etaR_le_eC hC hΛ)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left h2 hK)))

/-- One adjoint fibre row step. -/
theorem FApx.stepAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C)
    (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) {Λ : ℕ} {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ}
    (h : FApx k S v ε M a n) (hΛ : b + n ≤ Λ) :
    FApx k S ((Fm.G t).TfA k v) (ε + eC C c Λ t b * M) M a (n + b) := by
  obtain ⟨Y, hYS, hY, hY0, h1, h2⟩ := h
  refine ⟨EL (Iv a (n + b)) ((Fm.G t).TrowA Y), hS.2.1 t _ Y hYS, EL_mem _ _,
    EL_mem_H0 _ ((Fm.G _).TrowA_mem_H0 hY0), ?_,
    (norm_EL_le _ _).trans (((Fm.G _).norm_TrowA_apply_le _).trans h2)⟩
  have hl : ‖(Fm.G t).TfA k (fibK k Y) - fibK k (EL (Iv a (n + b)) ((Fm.G t).TrowA Y))‖
      ≤ etaR C c (Lsec t) b n * ‖Y‖ :=
        (Fm.G t).fibOp_TrowA_step (hA t ht) (hR t ht) hC hc (Lsec_pos t) k hY hY0 b
  have hK : 0 ≤ eC C c Λ t b := eC_nonneg hC Λ t b
  have hT : ‖(Fm.G t).TfA k (v - fibK k Y)‖ ≤ ε := by
    refine (((Fm.G t).TfA k).le_opNorm _).trans (le_trans ?_ h1)
    exact mul_le_of_le_one_left (norm_nonneg _) ((Fm.G t).TfA_norm k)
  calc ‖(Fm.G t).TfA k v - fibK k (EL (Iv a (n + b)) ((Fm.G t).TrowA Y))‖
      = ‖(Fm.G t).TfA k (v - fibK k Y)
          + ((Fm.G t).TfA k (fibK k Y) - fibK k (EL (Iv a (n + b)) ((Fm.G t).TrowA Y)))‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖(Fm.G t).TfA k (v - fibK k Y)‖
          + ‖(Fm.G t).TfA k (fibK k Y) - fibK k (EL (Iv a (n + b)) ((Fm.G t).TrowA Y))‖ :=
        norm_add_le _ _
    _ ≤ ε + eC C c Λ t b * M :=
        add_le_add hT (hl.trans ((mul_le_mul_of_nonneg_right (etaR_le_eC hC hΛ)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left h2 hK)))

theorem FApx.pow (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C)
    (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) {Λ : ℕ} {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ}
    (h : FApx k S v ε M a n) : ∀ m : ℕ, m * b + n ≤ Λ →
    FApx k S (((Fm.G t).Tf k ^ m) v) (ε + m * (eC C c Λ t b * M)) M
      (a - ((m * b : ℕ) : ℤ)) (m * b + n)
  | 0, _ => by simpa using h
  | m + 1, hm => by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [Nat.succ_mul] at hm
    refine ((FApx.pow hS hA hC hc ht b (Λ := Λ) h m (by omega)).step hS hA hC hc ht b
      (Λ := Λ) (by omega)).mono (fun y hy => ?_) (le_of_eq ?_)
    · rw [Nat.succ_mul]
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · push_cast; ring

theorem FApx.powAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C)
    (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) {Λ : ℕ} {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ}
    (h : FApx k S v ε M a n) : ∀ m : ℕ, m * b + n ≤ Λ →
    FApx k S (((Fm.G t).TfA k ^ m) v) (ε + m * (eC C c Λ t b * M)) M a (n + m * b)
  | 0, _ => by simpa using h
  | m + 1, hm => by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [Nat.succ_mul] at hm
    refine ((FApx.powAdj hS hA hR hC hc ht b (Λ := Λ) h m (by omega)).stepAdj hS hA hR hC hc ht b
      (Λ := Λ) (by omega)).mono (fun y hy => ?_) (le_of_eq ?_)
    · rw [Nat.succ_mul]
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · push_cast; ring

/-- Convex combinations. -/
lemma FApx.avg (hS : RowStable Fm S) {N : ℕ} (hN : 0 < N) {f : ℕ → Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ}
    (h : ∀ m ∈ Finset.range N, FApx k S (f m) ε M a n) :
    FApx k S (((N : ℂ)⁻¹) • ∑ m ∈ Finset.range N, f m) ε M a n := by
  have h' : ∀ m ∈ Finset.range N, ∃ Y : Hs d, Y ∈ S ∧ Y ∈ HL (Iv a n) ∧ Y ∈ H0
      ∧ ‖f m - fibK k Y‖ ≤ ε ∧ ‖Y‖ ≤ M := h
  choose! Y hY using h'
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnorm : ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have hfib : fibK k (((N : ℂ)⁻¹) • ∑ m ∈ Finset.range N, Y m)
      = ((N : ℂ)⁻¹) • ∑ m ∈ Finset.range N, fibK k (Y m) := by
    refine Subtype.ext ?_
    rw [coe_fibK, fib_smul, fib_sum k _ fun m hm => (hY m hm).2.1, Submodule.coe_smul,
      Submodule.coe_sum]
    rfl
  refine ⟨((N : ℂ)⁻¹) • ∑ m ∈ Finset.range N, Y m, hS.2.2 N Y fun m hm => (hY m hm).1,
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm => (hY m hm).2.1),
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm => (hY m hm).2.2.1), ?_, ?_⟩
  · rw [hfib, ← smul_sub ((N : ℂ)⁻¹) (∑ m ∈ Finset.range N, f m)
        (∑ m ∈ Finset.range N, fibK k (Y m)), ← Finset.sum_sub_distrib, norm_smul, hnorm]
    calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, (f m - fibK k (Y m))‖
        ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ‖f m - fibK k (Y m)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNr.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _m ∈ Finset.range N, ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hY m hm).2.2.2.1)
            (inv_nonneg.2 hNr.le)
      _ = ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  · rw [norm_smul, hnorm]
    calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, Y m‖ ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ‖Y m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNr.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _m ∈ Finset.range N, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hY m hm).2.2.2.2)
            (inv_nonneg.2 hNr.le)
      _ = M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- A Fejér average of fibre rows. -/
theorem FApx.favg (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C)
    (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) (N : ℕ) {Λ : ℕ} {v : Kf d} {ε M : ℝ} {a : ℤ}
    {n : ℕ} (h : FApx k S v ε M a n) (hΛ : (N - 1) * b + n ≤ Λ) :
    FApx k S (Kpz.fejer ((Fm.G t).Tf k) N v) (ε + ((N - 1 : ℕ) : ℝ) * (eC C c Λ t b * M)) M
      (a - (((N - 1) * b : ℕ) : ℤ)) ((N - 1) * b + n) := by
  obtain ⟨hε, hM⟩ := h.nonneg
  have hK : 0 ≤ eC C c Λ t b * M := mul_nonneg (eC_nonneg hC Λ t b) hM
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, hS.zero_mem, Submodule.zero_mem _, Submodule.zero_mem _, ?_, by simpa using hM⟩
    rw [fejer_apply, fibK_zero]
    simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero, norm_zero]
    positivity
  · rw [fejer_apply]
    refine FApx.avg hS hN fun m hm => ?_
    have hmN : m ≤ N - 1 := by have := Finset.mem_range.1 hm; omega
    have hmb : m * b ≤ (N - 1) * b := Nat.mul_le_mul_right b hmN
    refine (FApx.pow hS hA hC hc ht b (Λ := Λ) h m (by omega)).mono (fun y hy => ?_) ?_
    · simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · have : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.2 hmN
      nlinarith

/-- A Fejér average of adjoint fibre rows. -/
theorem FApx.favgAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C)
    (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) (N : ℕ) {Λ : ℕ} {v : Kf d} {ε M : ℝ} {a : ℤ}
    {n : ℕ} (h : FApx k S v ε M a n) (hΛ : (N - 1) * b + n ≤ Λ) :
    FApx k S (ContinuousLinearMap.adjoint (Kpz.fejer ((Fm.G t).Tf k) N) v)
      (ε + ((N - 1 : ℕ) : ℝ) * (eC C c Λ t b * M)) M a (n + (N - 1) * b) := by
  obtain ⟨hε, hM⟩ := h.nonneg
  have hK : 0 ≤ eC C c Λ t b * M := mul_nonneg (eC_nonneg hC Λ t b) hM
  rw [adjoint_fejer, Gate.adjoint_Tf]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, hS.zero_mem, Submodule.zero_mem _, Submodule.zero_mem _, ?_, by simpa using hM⟩
    rw [fejer_apply, fibK_zero]
    simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero, norm_zero]
    positivity
  · rw [fejer_apply]
    refine FApx.avg hS hN fun m hm => ?_
    have hmN : m ≤ N - 1 := by have := Finset.mem_range.1 hm; omega
    have hmb : m * b ≤ (N - 1) * b := Nat.mul_le_mul_right b hmN
    refine (FApx.powAdj hS hA hR hC hc ht b (Λ := Λ) h m (by omega)).mono (fun y hy => ?_) ?_
    · simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · have : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.2 hmN
      nlinarith

/-- The total error per unit norm, with the cap `Λ`. -/
def errF (C c : ℝ) (Λ : ℕ) (b : ℕ → ℕ) (G : List (ℕ × ℕ)) : ℝ :=
  (G.map fun p => ((p.2 - 1 : ℕ) : ℝ) * eC C c Λ p.1 (b p.1)).sum

lemma grow_cons (b : ℕ → ℕ) (p : ℕ × ℕ) (G : List (ℕ × ℕ)) :
    grow b (p :: G) = (p.2 - 1) * b p.1 + grow b G := by
  simp only [grow, List.map_cons, List.sum_cons]

/-- A product of Fejér averages of fibre rows. -/
theorem FApx.prod (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hC : 0 ≤ C)
    (hc : 0 < c) (b : ℕ → ℕ) {Λ : ℕ} :
    ∀ (G : List (ℕ × ℕ)), (∀ p ∈ G, 1 ≤ p.1) → ∀ {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ},
    FApx k S v ε M a n → grow b G + n ≤ Λ →
    FApx k S (prodOp (fun s => (Fm.G s).Tf k) G v) (ε + errF C c Λ b G * M) M
      (a - grow b G) (grow b G + n)
  | [], _, v, ε, M, a, n, h, _ => by simpa [prodOp, errF, grow] using h
  | p :: G, hG, v, ε, M, a, n, h, hΛ => by
    rw [grow_cons] at hΛ
    have ih := FApx.prod hS hA hC hc b (Λ := Λ) G (fun q hq => hG q (List.mem_cons_of_mem _ hq))
      h (by omega)
    have := ih.favg hS hA hC hc (hG p List.mem_cons_self) (b p.1) p.2 (Λ := Λ) (by omega)
    rw [prodOp, ContinuousLinearMap.mul_apply]
    refine this.mono (fun y hy => ?_) (le_of_eq ?_)
    · rw [grow_cons]
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · simp only [errF, List.map_cons, List.sum_cons]; ring

set_option maxHeartbeats 1600000 in
/-- The adjoint of a product of Fejér averages of fibre rows. -/
theorem FApx.prodAdj (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 ≤ C)
    (hc : 0 < c) (b : ℕ → ℕ) {Λ : ℕ} :
    ∀ (G : List (ℕ × ℕ)), (∀ p ∈ G, 1 ≤ p.1) → ∀ {v : Kf d} {ε M : ℝ} {a : ℤ} {n : ℕ},
    FApx k S v ε M a n → n + grow b G ≤ Λ →
    FApx k S (ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Tf k) G) v)
      (ε + errF C c Λ b G * M) M a (n + grow b G)
  | [], _, v, ε, M, a, n, h, _ => by
    show FApx k S (ContinuousLinearMap.adjoint (1 : Kf d →L[ℂ] Kf d) v) _ _ _ _
    rw [show ContinuousLinearMap.adjoint (1 : Kf d →L[ℂ] Kf d) = 1 from
      ContinuousLinearMap.adjoint_id]
    simpa [errF, grow] using h
  | p :: G, hG, v, ε, M, a, n, h, hΛ => by
    rw [grow_cons] at hΛ
    have h1 := h.favgAdj hS hA hR hC hc (hG p List.mem_cons_self) (b p.1) p.2 (Λ := Λ) (by omega)
    have h2 := FApx.prodAdj hS hA hR hC hc b (Λ := Λ) G
      (fun q hq => hG q (List.mem_cons_of_mem _ hq)) h1 (by omega)
    rw [prodOp, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply]
    refine h2.mono (fun y hy => ?_) (le_of_eq ?_)
    · rw [grow_cons]
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega
    · simp only [errF, List.map_cons, List.sum_cons]; ring

/-! ### The numerics -/

/-- The choice of the constants `A`, `K` (`b_t = ⌈K β L_t log Υ⌉`). -/
lemma num_A {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 < K ∧ c * K = 11 + A
      ∧ 2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 * Real.sqrt (16 * K + 5) ≤ Real.exp A := by
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℝ, Q0 = 2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 := ⟨_, rfl⟩
  have hQ0pos : 0 < Q0 := by rw [hQ0]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 176 / c + 5 := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max 0 (2 * Real.log (Q0 * Real.sqrt D)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hAdef ▸ le_max_left _ _
  have hA1 : 2 * Real.log (Q0 * Real.sqrt D) ≤ A := hAdef ▸ le_max_right _ _
  refine ⟨A, (11 + A) / c, hA0, by positivity, by field_simp, ?_⟩
  rw [← hQ0]
  have h16 : 16 * ((11 + A) / c) + 5 ≤ D * (1 + A) := by
    have e : 16 * ((11 + A) / c) + 5 = D + 16 / c * A := by rw [hD]; field_simp; ring
    rw [e]
    have h1 : 16 / c ≤ D := by
      rw [hD]
      have : 16 / c ≤ 176 / c := div_le_div_of_nonneg_right (by norm_num) hc.le
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hA0]
  have hs : Real.sqrt (16 * ((11 + A) / c) + 5) ≤ Real.sqrt D * Real.exp (A / 2) := by
    calc Real.sqrt (16 * ((11 + A) / c) + 5) ≤ Real.sqrt (D * (1 + A)) := Real.sqrt_le_sqrt h16
      _ = Real.sqrt D * Real.sqrt (1 + A) := Real.sqrt_mul hDpos.le _
      _ ≤ Real.sqrt D * Real.exp (A / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_iff]
        refine ⟨(Real.exp_pos _).le, ?_⟩
        rw [← Real.exp_nat_mul]
        have h2 := Real.add_one_le_exp A
        have e2 : ((2 : ℕ) : ℝ) * (A / 2) = A := by push_cast; ring
        rw [e2]; linarith
  have hq : Q0 * Real.sqrt D ≤ Real.exp (A / 2) := by
    have hpos : 0 < Q0 * Real.sqrt D := mul_pos hQ0pos (Real.sqrt_pos.2 hDpos)
    calc Q0 * Real.sqrt D = Real.exp (Real.log (Q0 * Real.sqrt D)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (A / 2) := Real.exp_le_exp.2 (by linarith)
  calc Q0 * Real.sqrt (16 * ((11 + A) / c) + 5)
      ≤ Q0 * (Real.sqrt D * Real.exp (A / 2)) := mul_le_mul_of_nonneg_left hs hQ0pos.le
    _ = (Q0 * Real.sqrt D) * Real.exp (A / 2) := by ring
    _ ≤ Real.exp (A / 2) * Real.exp (A / 2) := mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
    _ = Real.exp A := by rw [← Real.exp_add]; congr 1; ring

/-- The final error bound. -/
lemma err_fib {C c A K β l Υ Lam E : ℝ} (hC : 0 < C) (hc : 0 < c) (hA0 : 0 ≤ A) (hK : 0 < K)
    (hQ : 2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 * Real.sqrt (16 * K + 5) ≤ Real.exp A)
    (hβ : 1 ≤ β) (hl : 1 ≤ l) (hΥ : 3 ≤ Υ) (hlΥ : l = Real.log Υ)
    (hLam : Lam + 1 ≤ (16 * K + 5) * β * Υ ^ 3)
    (hE : E ≤ C * Real.sqrt (Lam + 1) * ((1 + 8 / c) * Υ ^ 3) ^ 2
      * Real.exp (-((11 + A) * β * l)) * Υ) :
    2 * Real.sqrt 2 * E ≤ Real.exp (-(β * l)) := by
  have hΥ0 : 0 < Υ := by linarith
  have hβ0 : 0 < β := by linarith
  have hΥe : Υ = Real.exp l := by rw [hlΥ, Real.exp_log hΥ0]
  have hβl : 1 ≤ β * l := one_le_mul_of_one_le_of_one_le hβ hl
  have hK5 : 0 ≤ 16 * K + 5 := by linarith
  have hs1 : Real.sqrt (Lam + 1) ≤ Real.sqrt (16 * K + 5) * (β * Υ ^ 2) := by
    have h1 : Lam + 1 ≤ (16 * K + 5) * (β * Υ ^ 2) ^ 2 := by
      refine hLam.trans ?_
      have h2 : β * Υ ^ 3 ≤ (β * Υ ^ 2) ^ 2 := by
        have h3 : Υ ^ 3 ≤ Υ ^ 4 := by
          have : Υ ^ 4 = Υ ^ 3 * Υ := by ring
          rw [this]; nlinarith [pow_pos hΥ0 3]
        have hb2 : β ≤ β ^ 2 := by nlinarith
        calc β * Υ ^ 3 ≤ β ^ 2 * Υ ^ 4 := mul_le_mul hb2 h3 (by positivity) (by positivity)
          _ = (β * Υ ^ 2) ^ 2 := by ring
      calc (16 * K + 5) * β * Υ ^ 3 = (16 * K + 5) * (β * Υ ^ 3) := by ring
        _ ≤ (16 * K + 5) * (β * Υ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h2 hK5
    calc Real.sqrt (Lam + 1) ≤ Real.sqrt ((16 * K + 5) * (β * Υ ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (16 * K + 5) * (β * Υ ^ 2) := by
        rw [Real.sqrt_mul hK5, Real.sqrt_sq (by positivity)]
  have hb : β ≤ Real.exp (β * l) := by
    have := Real.add_one_le_exp (β * l); nlinarith
  have hΥ9 : Υ ^ 9 ≤ Real.exp (9 * (β * l)) := by
    rw [hΥe, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  have hAe : Real.exp A ≤ Real.exp (A * (β * l)) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_right hA0 hβl)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 * Real.sqrt (16 * K + 5) :=
    ⟨_, rfl⟩
  rw [← hP] at hQ
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨ex, hex⟩ : ∃ ex : ℝ, ex = Real.exp (-((11 + A) * β * l)) := ⟨_, rfl⟩
  rw [← hex] at hE
  have hex0 : 0 < ex := hex ▸ Real.exp_pos _
  have step1 : 2 * Real.sqrt 2 * E ≤ P * (β * Υ ^ 9) * ex := by
    have h22 : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
    have h23 : 0 ≤ 2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 * Υ ^ 7 * ex := by positivity
    calc 2 * Real.sqrt 2 * E
        ≤ 2 * Real.sqrt 2 * (C * Real.sqrt (Lam + 1) * ((1 + 8 / c) * Υ ^ 3) ^ 2 * ex * Υ) :=
          mul_le_mul_of_nonneg_left hE h22
      _ = (2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 * Υ ^ 7 * ex) * Real.sqrt (Lam + 1) := by ring
      _ ≤ (2 * Real.sqrt 2 * C * (1 + 8 / c) ^ 2 * Υ ^ 7 * ex)
            * (Real.sqrt (16 * K + 5) * (β * Υ ^ 2)) := mul_le_mul_of_nonneg_left hs1 h23
      _ = P * (β * Υ ^ 9) * ex := by rw [hP]; ring
  have step2 : P * (β * Υ ^ 9) * ex
      ≤ Real.exp (A * (β * l)) * (Real.exp (β * l) * Real.exp (9 * (β * l))) * ex := by
    have h1 : P ≤ Real.exp (A * (β * l)) := hQ.trans hAe
    have h2 : β * Υ ^ 9 ≤ Real.exp (β * l) * Real.exp (9 * (β * l)) :=
      mul_le_mul hb hΥ9 (by positivity) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)
      hex0.le
  refine (step1.trans step2).trans (le_of_eq ?_)
  rw [hex, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-! ### prop:localize-products in the fibre -/

set_option maxHeartbeats 1600000 in
/-- prop:localize-products in the fibre for `‖x‖ ≤ √2` (the general norm bound is
`localize_fib`). -/
theorem localize_fib_core (hS : RowStable Fm S) {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew)
    (hC : 0 < C)
    (hc : 0 < c) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (k : ℝ) (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) → ∀ x : Hs d, x ∈ HL (Iv 0 2) → x ∈ H0 →
      ‖x‖ ≤ Real.sqrt 2 → x ∈ S →
      ∃ (a : ℤ) (R : ℕ) (O : Hs d), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧
        O ∈ H0 ∧ O ∈ S ∧
        ‖ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Tf k) G)
            (prodOp (fun s => (Fm.G s).Tf k) G (fibK k x)) - fibK k O‖ ≤ ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨A, K, hA0, hK, hcK, hQ⟩ := num_A hC hc
  refine ⟨16 * K + 4, by positivity, ?_⟩
  intro k G β Υ hG hβ hΥ hcost hsΥ x hx hx0 hxn hxS
  have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hΥ' : (3 : ℝ) ≤ Υ := by exact_mod_cast hΥ
  have hΥ0 : (0 : ℝ) < Υ := by linarith
  obtain ⟨l, hlΥ⟩ : ∃ l : ℝ, l = Real.log Υ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := hlΥ ▸ (one_lt_log_three).le.trans (Real.log_le_log (by norm_num) hΥ')
  have hlΥle : l ≤ Υ := by
    rw [hlΥ]; have := Real.log_le_sub_one_of_pos hΥ0; linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, b = fun t => ⌈K * β * Lsec t * l⌉₊ := ⟨_, rfl⟩
  have hb_ge : ∀ t, K * β * Lsec t * l ≤ (b t : ℝ) := fun t => by rw [hbdef]; exact Nat.le_ceil _
  have hb_le : ∀ t, (b t : ℝ) ≤ K * β * Lsec t * l + 1 := fun t => by
    rw [hbdef]
    have := Lsec_pos t
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hG1 : ∀ p ∈ G, 1 ≤ p.1 := fun p hp => (hG p hp).1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = grow b G + 2 + grow b G := ⟨_, rfl⟩
  have h0 : FApx k S (fibK k x) 0 (Real.sqrt 2) 0 2 := ⟨x, hxS, hx, hx0, by simp, hxn⟩
  have h1 := FApx.prod hS hA hC.le hc b (Λ := Λ) G hG1 h0 (by omega)
  have h2 := h1.prodAdj hS hA hR hC.le hc b (Λ := Λ) G hG1 (by omega)
  obtain ⟨O, hOS, hO, hO0, herr, -⟩ := h2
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
  refine ⟨0 - grow b G, grow b G + 2 + grow b G, O, by omega, ?_, hO, hO0, hOS, herr.trans ?_⟩
  · -- the length bound
    have hfin := len_final hK.le hβ' hl1 (Nat.cast_nonneg _) hgrow
    refine le_max_of_le_right ?_
    rw [← hlΥ]
    have e2 : ((grow b G + 2 + grow b G : ℕ) : ℝ) = (grow b G : ℝ) + 2 + grow b G := by
      push_cast; ring
    rw [e2]; exact hfin
  · -- the error bound
    have hcostΥ : (cost G : ℝ) ≤ Υ := by exact_mod_cast hcost
    have hΥ3 : (1 : ℝ) ≤ (Υ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hLam : (Λ : ℝ) + 1 ≤ (16 * K + 5) * β * (Υ : ℝ) ^ 3 := by
      have e2 : (Λ : ℝ) = (grow b G : ℝ) + 2 + grow b G := by rw [hΛ]; push_cast; ring
      have hg3 : (grow b G : ℝ) ≤ (8 * K + 1) * β * (Υ : ℝ) ^ 3 := by
        refine hgrow.trans ?_
        have h1 : l ^ 2 * (cost G : ℝ) ≤ (Υ : ℝ) ^ 2 * Υ :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hlΥle 2) hcostΥ (Nat.cast_nonneg _)
            (by positivity)
        have h2 : 0 ≤ (8 * K + 1) * β := by positivity
        calc (8 * K + 1) * β * l ^ 2 * cost G = (8 * K + 1) * β * (l ^ 2 * cost G) := by ring
          _ ≤ (8 * K + 1) * β * ((Υ : ℝ) ^ 2 * Υ) := mul_le_mul_of_nonneg_left h1 h2
          _ = _ := by ring
      have h3 : (3 : ℝ) ≤ 3 * (β * (Υ : ℝ) ^ 3) := by nlinarith
      rw [e2]; nlinarith
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = C * Real.sqrt ((Λ : ℝ) + 1) * ((1 + 8 / c) * (Υ : ℝ) ^ 3) ^ 2
        * Real.exp (-((11 + A) * β * l)) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hterm : ∀ p ∈ G, ((p.2 - 1 : ℕ) : ℝ) * eC C c Λ p.1 (b p.1) ≤ X * (p.2 : ℝ) :=
      fun p hp => by
      have hLp := Lsec_pos p.1
      have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast (hG p hp).1
      have hpΥ : (p.1 : ℝ) ≤ Υ := by exact_mod_cast hsΥ p hp
      have hexp : -(c * b p.1 / Lsec p.1) ≤ -((11 + A) * β * l) := by
        rw [neg_le_neg_iff, le_div_iff₀ hLp]
        have := mul_le_mul_of_nonneg_left (hb_ge p.1) hc.le
        rw [← hcK]; nlinarith
      have h1 := Real.exp_le_exp.2 hexp
      have hL8 : Lsec p.1 ≤ 8 * (Υ : ℝ) ^ 3 := by
        have h3 := Lsec_le (hG p hp).1 (hsΥ p hp) hΥ
        rw [← hlΥ] at h3
        have h4 : (p.1 : ℝ) ^ 2 * l ≤ (Υ : ℝ) ^ 2 * Υ :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hpΥ 2) hlΥle (by linarith) (by positivity)
        nlinarith
      have hfac : 1 + Lsec p.1 / c ≤ (1 + 8 / c) * (Υ : ℝ) ^ 3 := by
        have h5 : Lsec p.1 / c ≤ 8 * (Υ : ℝ) ^ 3 / c := div_le_div_of_nonneg_right hL8 hc.le
        have e5 : (1 + 8 / c) * (Υ : ℝ) ^ 3 = (Υ : ℝ) ^ 3 + 8 * (Υ : ℝ) ^ 3 / c := by ring
        rw [e5]; linarith
      have hfac0 : 0 ≤ 1 + Lsec p.1 / c := by positivity
      have hsq := pow_le_pow_left₀ hfac0 hfac 2
      have heC : eC C c Λ p.1 (b p.1) ≤ X := by
        unfold eC; rw [hX]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) h1 (Real.exp_pos _).le
          (by positivity)
      have hN : (((p.2 - 1 : ℕ)) : ℝ) ≤ p.2 := Nat.cast_le.2 (Nat.sub_le _ _)
      calc ((p.2 - 1 : ℕ) : ℝ) * eC C c Λ p.1 (b p.1)
          ≤ (p.2 : ℝ) * X := mul_le_mul hN heC (eC_nonneg hC.le _ _ _) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hsumN : (G.map Prod.snd).sum ≤ Υ := by
      refine le_trans ?_ hcost
      unfold cost
      refine List.sum_le_sum fun p hp => ?_
      have := (hG p hp).1
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hE : errF C c Λ b G ≤ X * Υ := by
      unfold errF
      refine (list_sum_le_mul (g := Prod.snd) hterm).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsumN) hX0
    have hpow : ((Υ : ℝ) ^ β)⁻¹ = Real.exp (-(β * l)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, hlΥ, Real.exp_log hΥ0]
    rw [hX] at hE
    have hfin := err_fib hC hc hA0 hK hQ hβ' hl1 hΥ' hlΥ hLam hE
    rw [hpow]
    linarith

lemma fibK_smul' (k : ℝ) (c : ℂ) (B : Hs d) : fibK k (c • B) = c • fibK k B :=
  Subtype.ext (fib_smul k c B)

/-- **prop:localize-products**, fibre statement, at every `k`, with the approximant
`O ∈ S ∩ ℋ_0` for a row-stable set `S` that is stable under real multiples.  For every
`M > 0` there is `C_loc` such that for every product `G` of Fejér averages of zero-rapidity rows
with `B(G) ≤ Υ`, `s_i ≤ Υ`, `β ≥ 1`, `Υ ≥ 3`, and every `x ∈ S ∩ ℋ_0 ∩ ℋ_{[0,1]}` with
`‖x‖ ≤ M`, there is `O ∈ S ∩ ℋ_0 ∩ ℋ_{[a, a+R-1]}`,
`2 ≤ R ≤ max 2 (C_loc β (log Υ)² (1 + B(G)))`, with
`‖G(k)^* G(k) x[k] - O[k]‖ ≤ Υ^{-β}` for every real `k`. -/
theorem localize_fib (hS : RowStable Fm S) (hSr : ∀ (t : ℝ) (Y : Hs d), Y ∈ S → (t : ℂ) • Y ∈ S)
    {C c : ℝ} (hA : Fm.Absorbs C c) (hR : Fm.Skew) (hC : 0 < C) (hc : 0 < c) {M : ℝ}
    (hM : 0 < M) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (k : ℝ) (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) → ∀ x : Hs d, x ∈ HL (Iv 0 2) → x ∈ H0 →
      ‖x‖ ≤ M → x ∈ S →
      ∃ (a : ℤ) (R : ℕ) (O : Hs d), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧
        O ∈ H0 ∧ O ∈ S ∧
        ‖ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Tf k) G)
            (prodOp (fun s => (Fm.G s).Tf k) G (fibK k x)) - fibK k O‖ ≤ ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨Cloc, hCloc, h⟩ := localize_fib_core hS hA hR hC hc
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = max M (Real.sqrt 2) := ⟨_, rfl⟩
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hM₁pos : 0 < M₁ := hM₁ ▸ lt_of_lt_of_le hs2 (le_max_right _ _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M₁ / Real.sqrt 2 ≤ m := ⟨⌈M₁ / Real.sqrt 2⌉₊, Nat.le_ceil _⟩
  refine ⟨Cloc * (1 + m), by positivity, ?_⟩
  intro k G β Υ hG hβ hΥ hcost hsΥ x hx hx0 hxn hxS
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = Real.sqrt 2 / M₁ := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := hc₀d ▸ div_pos hs2 hM₁pos
  have hx' : ‖(c₀ : ℂ) • x‖ ≤ Real.sqrt 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
    calc c₀ * ‖x‖ ≤ c₀ * M₁ :=
          mul_le_mul_of_nonneg_left (hxn.trans (hM₁ ▸ le_max_left _ _)) hc₀.le
      _ = Real.sqrt 2 := by rw [hc₀d]; field_simp
  obtain ⟨a, R, O, hR2, hRle, hO, hO0, hOS, herr⟩ := h k G (β + m) Υ hG (by omega) hΥ hcost hsΥ
    ((c₀ : ℂ) • x) (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx0) hx' (hSr c₀ x hxS)
  refine ⟨a, R, ((c₀⁻¹ : ℝ) : ℂ) • O, hR2, ?_, Submodule.smul_mem _ _ hO,
    Submodule.smul_mem _ _ hO0, hSr _ O hOS, ?_⟩
  · refine hRle.trans (max_le_max le_rfl ?_)
    have hβ1 : (1 : ℝ) ≤ β := by exact_mod_cast hβ
    have hl : 0 ≤ Real.log Υ ^ 2 * (1 + (cost G : ℝ)) := by positivity
    have hbm : ((β + m : ℕ) : ℝ) ≤ (1 + m) * β := by
      push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc Cloc * ((β + m : ℕ) : ℝ) * Real.log Υ ^ 2 * (1 + cost G)
        = Cloc * ((β + m : ℕ) : ℝ) * (Real.log Υ ^ 2 * (1 + cost G)) := by ring
      _ ≤ Cloc * ((1 + m) * β) * (Real.log Υ ^ 2 * (1 + cost G)) := by gcongr
      _ = Cloc * (1 + m) * β * Real.log Υ ^ 2 * (1 + cost G) := by ring
  · obtain ⟨Q, hQ⟩ : ∃ Q : Kf d →L[ℂ] Kf d, Q = ContinuousLinearMap.adjoint
        (prodOp (fun s => (Fm.G s).Tf k) G) * prodOp (fun s => (Fm.G s).Tf k) G := ⟨_, rfl⟩
    have hQx : ∀ v : Kf d, ContinuousLinearMap.adjoint (prodOp (fun s => (Fm.G s).Tf k) G)
        (prodOp (fun s => (Fm.G s).Tf k) G v) = Q v := fun v => by rw [hQ]; rfl
    rw [hQx] at herr ⊢
    have hlin : Q (fibK k x) - fibK k (((c₀⁻¹ : ℝ) : ℂ) • O)
        = ((c₀⁻¹ : ℝ) : ℂ) • (Q (fibK k ((c₀ : ℂ) • x)) - fibK k O) := by
      rw [fibK_smul', fibK_smul', Q.map_smul, smul_sub, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc₀.ne', Complex.ofReal_one, one_smul]
    rw [hlin, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc₀.le)]
    have hΥ1 : (3 : ℝ) ≤ Υ := by exact_mod_cast hΥ
    have hpow : c₀⁻¹ ≤ (Υ : ℝ) ^ m := by
      have h1 : c₀⁻¹ = M₁ / Real.sqrt 2 := by rw [hc₀d, inv_div]
      rw [h1]
      refine hm.trans ?_
      have h3 : (m : ℝ) < 3 ^ m := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
      exact h3.le.trans (pow_le_pow_left₀ (by norm_num) hΥ1 m)
    have hΥ0 : (0 : ℝ) < Υ := by linarith
    calc c₀⁻¹ * ‖Q (fibK k ((c₀ : ℂ) • x)) - fibK k O‖
        ≤ c₀⁻¹ * ((Υ : ℝ) ^ (β + m))⁻¹ :=
          mul_le_mul_of_nonneg_left herr (inv_nonneg.2 hc₀.le)
      _ ≤ (Υ : ℝ) ^ m * ((Υ : ℝ) ^ (β + m))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((Υ : ℝ) ^ β)⁻¹ := by rw [pow_add]; field_simp

section published

variable (hd : 2 ≤ d)
include hd

set_option maxHeartbeats 1600000 in
/-- **Field `localize_mixed`** (prop:localize-products with cor:mixed; rem:uniform-null is not
needed), at every `k`, for `q` real diagonal, traceless and nonzero (lem:reality).  Here
`λ = lamB d (R₀+1) s J = C_⋆ (J+1)^{3/2} √(R₀+1) / s`. -/
theorem localize_mixed_fib :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (q : Matrix (Fin d) (Fin d) ℂ), q.IsDiag → cj q = q → q ≠ 0 →
      trace q = 0 → ∀ (k : ℝ) (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) →
      ∃ R₀ : ℕ, 2 ≤ R₀ ∧
        (R₀ : ℝ) ≤ max 2 (Cloc * β * (Real.log Υ) ^ 2 * (1 + (cost G : ℝ))) ∧
        ∃ o : Kf d,
          ‖ContinuousLinearMap.adjoint (prodOp (fun s => (symGate s 0).Tf k) G)
              (prodOp (fun s => (symGate s 0).Tf k) G (xk q k)) - o‖ ≤ ((Υ : ℝ) ^ β)⁻¹ ∧
          ∀ s J n : ℕ, 1 ≤ s → 2 ≤ J → lamB d (R₀ + 1) s J ≤ eps0B d →
            ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d → 1 ≤ n →
            ‖⟪o, ((symGate s 0).Tf k ^ n) (xk q k)⟫_ℂ‖ ≤ ‖o‖ * (2 * Real.sqrt 2 * rho d ^ n
              + 2 * Real.sqrt 2 * CblkB d * Real.sqrt ((R₀ : ℝ) + 1)
                * lamB d (R₀ + 1) s J ^ ((J : ℝ) / 2)
              + 2 * Real.sqrt (2 * R₀) * alpha d s n) := by
  obtain ⟨C, c, hC, hc, hA⟩ := Kpz.Rows.absorption hd
  obtain ⟨Cloc, hCloc, h⟩ := localize_fib (rowStable_Rset (d := d))
    (fun t Y hY => smul_mem_Rset hY t) hA symFam_skew hC hc (M := Real.sqrt 2) (by positivity)
  refine ⟨Cloc, hCloc, fun q hqd hqr hq0 hq k G β Υ hG hβ hΥ hcost hsΥ => ?_⟩
  have hqH : qᴴ = q := conjTranspose_of_diag_real hqd hqr
  obtain ⟨a, R, O, hR2, hRle, hO, hO0, hOS, herr⟩ := h k G β Υ hG hβ hΥ hcost hsΥ (xv q)
    (xv_mem_HL q) xv_mem_H0 (norm_xv hqH hq0 hq).le (xv_mem_Rset hqd hqr)
  obtain ⟨R', rfl⟩ : ∃ R' : ℕ, R = R' + 1 := ⟨R - 1, by omega⟩
  refine ⟨R' + 1, hR2, hRle, fibK k O, herr, fun s J n hs hJ hlam hJs _ => ?_⟩
  have ho : ((fibK k O : Kf d) : Hs d) ∈ HL (Iv (-(R' : ℤ)) (R' + 1)) := by
    have := fib_mem_HL k hO
    have e : -(((R' + 1 : ℕ)) : ℤ) + 1 = -(R' : ℤ) := by push_cast; ring
    rwa [e] at this
  have h1 : NoOneSite 0 ((fibK k O : Kf d) : Hs d) :=
    fib_noOneSite k hO (fun x => noOneSite_of_Rset hOS x)
  have hm := mixed_fib hd hqH hq0 hq hs hJ (by omega : 1 ≤ R') hlam hJs ho h1 n k
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hα := alpha_nonneg d s n hs
  have e1 : Real.sqrt ((R' + 2 : ℕ) : ℝ) = Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) := by
    congr 1; push_cast; ring
  have h2 : Real.sqrt (2 * (R' : ℝ)) ≤ Real.sqrt (2 * ((R' + 1 : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  rw [e1]
  have h3 : 2 * Real.sqrt (2 * (R' : ℝ)) * alpha d s n
      ≤ 2 * Real.sqrt (2 * ((R' + 1 : ℕ) : ℝ)) * alpha d s n :=
    mul_le_mul_of_nonneg_right (by linarith) hα
  linarith

end published

end Kpz.Rows
