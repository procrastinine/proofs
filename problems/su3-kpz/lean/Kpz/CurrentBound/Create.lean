import Kpz.Lax.HS
import Kpz.Lax.Lax

/-!
# Creation and erasure (lem:create)

Setting: `A = M_m(ℂ)` with the (unnormalized) Hilbert–Schmidt norm `hn M = ‖M‖_HS`
(all statements are homogeneous, so the normalization of the traces in sec:lax is immaterial), generators
`L : GlRel A d s` with `G_ab^* = G_ba`, and one fresh site `U : MU A (Fin d)` with `E_ab^* = E_ba`
on which the generators act trivially. `R = R(0)`. `U.ptr` is the normalized partial trace over
the site (projection onto identity site letters), `M - U.ptr M` the traceless-site-letter part.

* `create_a`: for `Y ∈ 𝒟_D` acting trivially on the site,
  `‖(R^*YR)_traceless‖² ≤ 2c(D)/(dW₀) ‖Y‖²` (lem:create(a), with `c(D) ≤ c(D+2)`);
* `create_c`: `τ_site(R^*YR) = Y - 𝒞Y/(dW₀)` and `‖𝒞Y/(dW₀)‖ ≤ c(D)/(dW₀)‖Y‖`;
* `create_deg`: degrees rise by at most two.

These are the fields of the frame `Fc` (`Kpz/CurrentBound/Concrete.lean`); erasure, lem:create(b),
follows from (a) for every frame (`Frame.erase`).
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped InnerProductSpace

namespace Kpz.CurrentBound

open Kpz.Lax

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Hilbert–Schmidt norm -/

/-- The Hilbert–Schmidt norm `‖M‖ = Tr(M^*M)^{1/2}`. -/
def hn (M : Matrix m m ℂ) : ℝ := ‖hsEquiv M‖

lemma hn_sq (M : Matrix m m ℂ) : hn M ^ 2 = (trace (Mᴴ * M)).re := norm_hsEquiv_sq M

lemma hn_nonneg (M : Matrix m m ℂ) : 0 ≤ hn M := norm_nonneg _

lemma hn_eq_zero {X : Matrix m m ℂ} (h : hn X = 0) : X = 0 := by
  unfold hn at h
  rw [norm_eq_zero] at h
  exact hsEquiv.injective (by rw [h, map_zero])

lemma hn_smul (c : ℂ) (M : Matrix m m ℂ) : hn (c • M) = ‖c‖ * hn M := by
  unfold hn; rw [map_smul, norm_smul]

lemma hn_neg (M : Matrix m m ℂ) : hn (-M) = hn M := by
  unfold hn; rw [map_neg, norm_neg]

lemma hn_add_le (M N : Matrix m m ℂ) : hn (M + N) ≤ hn M + hn N := by
  unfold hn; rw [map_add]; exact norm_add_le _ _

lemma re_trace_le (M N : Matrix m m ℂ) : (trace (Mᴴ * N)).re ≤ hn M * hn N := by
  rw [← inner_hsEquiv, ← RCLike.re_to_complex]
  exact re_inner_le_norm _ _

lemma hn_le_of_sq_le {M N : Matrix m m ℂ} {c : ℝ} (hc : 0 ≤ c) (h : hn M ^ 2 ≤ c ^ 2 * hn N ^ 2) :
    hn M ≤ c * hn N := by
  have h2 : hn M ^ 2 ≤ (c * hn N) ^ 2 := by rw [mul_pow]; exact h
  have := hn_nonneg N
  exact (pow_le_pow_iff_left₀ (hn_nonneg M) (by positivity) two_ne_zero).mp h2

lemma hn_mul_unitary_left {R N : Matrix m m ℂ} (h : R * Rᴴ = 1) : hn (Rᴴ * N) = hn N := by
  have : hn (Rᴴ * N) ^ 2 = hn N ^ 2 := by
    rw [hn_sq, hn_sq, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc R, h, Matrix.one_mul]
  exact (pow_left_inj₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp this

lemma hn_mul_unitary_right {R N : Matrix m m ℂ} (h : R * Rᴴ = 1) : hn (N * R) = hn N := by
  have : hn (N * R) ^ 2 = hn N ^ 2 := by
    rw [hn_sq, hn_sq, conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  exact (pow_left_inj₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp this

/-! ### The partial trace over a site is an orthogonal projection -/

lemma trace_ptr_cross {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : MU (Matrix m m ℂ) n) (hU : U.Star)
    (M : Matrix m m ℂ) : trace ((U.ptr M)ᴴ * (M - U.ptr M)) = 0 := by
  rw [Matrix.mul_sub, trace_sub, ← U.trace_conjTranspose_ptr hU,
    ← U.trace_conjTranspose_ptr hU M (U.ptr M), U.ptr_ptr, sub_self]

lemma hn_sq_ptr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : MU (Matrix m m ℂ) n) (hU : U.Star) (M : Matrix m m ℂ) :
    hn M ^ 2 = hn (U.ptr M) ^ 2 + hn (M - U.ptr M) ^ 2 := by
  rw [hn_sq, hn_sq, hn_sq]
  have h1 := trace_ptr_cross U hU M
  have h2 : trace ((M - U.ptr M)ᴴ * U.ptr M) = 0 := by
    have := congrArg star h1
    rw [star_zero, ← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      at this
    exact this
  have e : M = U.ptr M + (M - U.ptr M) := by abel
  conv_lhs => rw [e]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    trace_add, h1, h2]
  simp

lemma hn_ptr_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : MU (Matrix m m ℂ) n) (hU : U.Star) (M : Matrix m m ℂ) :
    hn (U.ptr M) ≤ hn M := by
  have h := hn_sq_ptr U hU M
  have : hn (U.ptr M) ^ 2 ≤ hn M ^ 2 := by rw [h]; nlinarith [sq_nonneg (hn (M - U.ptr M))]
  exact (pow_le_pow_iff_left₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp this

lemma hn_sub_ptr_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : MU (Matrix m m ℂ) n) (hU : U.Star) (M : Matrix m m ℂ) :
    hn (M - U.ptr M) ≤ hn M := by
  have h := hn_sq_ptr U hU M
  have : hn (M - U.ptr M) ^ 2 ≤ hn M ^ 2 := by rw [h]; nlinarith [sq_nonneg (hn (U.ptr M))]
  exact (pow_le_pow_iff_left₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp this

/-- `‖Σ F_xy E_xy‖² = d⁻¹ Σ ‖F_xy‖²` for entries acting trivially on the site. -/
lemma trace_blk (U : MU (Matrix m m ℂ) (Fin d)) [NeZero d] (hU : U.Star)
    {F : Fin d → Fin d → Matrix m m ℂ} (hF : U.CommF F) :
    trace ((U.blk F)ᴴ * U.blk F) = ((d : ℂ))⁻¹ * ∑ x, ∑ y, trace ((F x y)ᴴ * F x y) := by
  have hFs : ∀ x y, U.Comm (F x y)ᴴ := by
    intro x y a b
    have := congrArg conjTranspose (hF x y b a)
    rw [conjTranspose_mul, conjTranspose_mul, hU] at this
    exact this.symm
  have h2 : ∀ x y z w, trace ((F x y * U.E x y)ᴴ * (F z w * U.E z w))
      = if w = y then (if z = x then ((d : ℂ))⁻¹ * trace ((F x y)ᴴ * F x y) else 0) else 0 := by
    intro x y z w
    rw [conjTranspose_mul, hU]
    have e : U.E y x * (F x y)ᴴ * (F z w * U.E z w)
        = U.E y x * (((F x y)ᴴ * F z w) * U.E z w) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, U.mul_E]
    by_cases hwy : w = y
    · rw [if_pos hwy, U.trace_mul_E (U.comm_mul (hFs x y) (hF z w)), Fintype.card_fin]
      subst hwy
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    · rw [if_neg hwy, Matrix.mul_zero, trace_zero]; simp [hwy]
  unfold MU.blk
  simp_rw [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum, h2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]

/-! ### lem:create -/

section Create

variable {d s : ℕ} {L : GlRel (Matrix m m ℂ) d s} {U : MU (Matrix m m ℂ) (Fin d)}

lemma star_U (hU : StarU U) : U.Star := fun a b => by rw [← star_eq_conjTranspose]; exact hU a b

lemma star_G (hg : StarG L) : ∀ a b, (L.g a b)ᴴ = L.g b a :=
  fun a b => by rw [← star_eq_conjTranspose]; exact hg a b

/-- `κ(D) = √(2c(D+2)/(dW₀))` (`= (2/(s+1))√(2c(D+2)/d)`, before lem:create). -/
def kap (d s D : ℕ) : ℝ := Real.sqrt (2 * (GlRel.cD d (D + 2) : ℝ) / ((d : ℝ) * W0 s))

lemma kap_eq (d s D : ℕ) :
    kap d s D = 2 / ((s : ℝ) + 1) * Real.sqrt (2 * (GlRel.cD d (D + 2) : ℝ) / d) := by
  unfold kap W0
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [show 2 * (GlRel.cD d (D + 2) : ℝ) / ((d : ℝ) * (((s : ℝ) + 1) ^ 2 / 4))
      = (2 / ((s : ℝ) + 1)) ^ 2 * (2 * (GlRel.cD d (D + 2) : ℝ) / d) by field_simp <;> ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma R0_unitary (hg : StarG L) (hU : StarU U) (hc : CommU L U) :
    (Rop L U 0)ᴴ * Rop L U 0 = 1 ∧ Rop L U 0 * (Rop L U 0)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact ⟨star_R_mul_R hg hU hc 0, R_mul_star_R hg hU hc 0⟩

lemma cent_mul_deg {B : Matrix m m ℂ} (hB : B ∈ L.cent) :
    ∀ (D : ℕ) {Y : Matrix m m ℂ}, Y ∈ L.deg D → B * Y ∈ L.deg D ∧ Y * B ∈ L.deg D := by
  intro D
  induction D with
  | zero =>
    intro Y hY
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [← Matrix.mul_assoc, hB a b, Matrix.mul_assoc, hY a b, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hY a b, Matrix.mul_assoc, hB a b, Matrix.mul_assoc]
  | succ D ih =>
    intro Y hY
    refine GlRel.deg_succ_induction (P := fun Y => B * Y ∈ L.deg (D + 1) ∧ Y * B ∈ L.deg (D + 1))
      (by simp) ?_ ?_ ?_ ?_ Y hY
    · intro x y hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
    · intro c x hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2⟩
    · intro x hx
      exact ⟨GlRel.deg_le_succ D (ih hx).1, GlRel.deg_le_succ D (ih hx).2⟩
    · intro a b x hx
      refine ⟨?_, ?_⟩
      · rw [← Matrix.mul_assoc, ← hB a b, Matrix.mul_assoc]
        exact GlRel.g_mul_mem a b (ih hx).1
      · rw [Matrix.mul_assoc]
        exact GlRel.g_mul_mem a b (ih hx).2

lemma mul_g_mem {D : ℕ} (a b : Fin d) {Y : Matrix m m ℂ} (hY : Y ∈ L.deg D) :
    Y * L.g a b ∈ L.deg (D + 1) := by
  have : Y * L.g a b = L.g a b * Y - (L.g a b * Y - Y * L.g a b) := by abel
  rw [this]
  exact Submodule.sub_mem _ (GlRel.g_mul_mem a b hY)
    (GlRel.deg_le_succ D (GlRel.comm_mem_deg a b D hY))

lemma E_mem_cent (hc : CommU L U) (x y : Fin d) : U.E x y ∈ L.cent := fun a b => (hc a b x y)

lemma X_mul_mem (hc : CommU L U) {D : ℕ} {Y : Matrix m m ℂ} (hY : Y ∈ L.deg D) :
    Xop L U * Y ∈ L.deg (D + 1) ∧ Y * Xop L U ∈ L.deg (D + 1) := by
  unfold Xop MU.blk
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine ⟨Submodule.sum_mem _ (fun x _ => ?_), Submodule.sum_mem _ (fun x _ => ?_)⟩
  · rw [Matrix.sum_mul]
    refine Submodule.sum_mem _ (fun y _ => ?_)
    rw [Matrix.mul_assoc]
    exact GlRel.g_mul_mem _ _ (cent_mul_deg (E_mem_cent hc x y) D hY).1
  · rw [Matrix.mul_sum]
    refine Submodule.sum_mem _ (fun y _ => ?_)
    rw [← Matrix.mul_assoc]
    exact (cent_mul_deg (E_mem_cent hc x y) (D + 1) (mul_g_mem _ _ hY)).2

/-- lem:create(c), degrees: `R^*YR ∈ 𝒟_{D+2}` for `Y ∈ 𝒟_D`. -/
theorem create_deg (hg : StarG L) (hU : StarU U) (hc : CommU L U) {D : ℕ} {Y : Matrix m m ℂ}
    (hY : Y ∈ L.deg D) : (Rop L U 0)ᴴ * Y * Rop L U 0 ∈ L.deg (D + 2) := by
  rw [← star_eq_conjTranspose, star_R0 hg hU hc, R0_eq]
  have hZ : Zop L U * Y * Zop L U ∈ L.deg (D + 2) := by
    unfold Zop
    have h1 := X_mul_mem hc hY
    have h2 := X_mul_mem hc h1.1
    have h3 : (Xop L U - (((s : ℂ) - 1) / 2) • 1) * Y * (Xop L U - (((s : ℂ) - 1) / 2) • 1)
        = Xop L U * Y * Xop L U - (((s : ℂ) - 1) / 2) • (Xop L U * Y)
          - (((s : ℂ) - 1) / 2) • (Y * Xop L U) + ((((s : ℂ) - 1) / 2) * (((s : ℂ) - 1) / 2)) • Y := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_sub, smul_smul]
      abel
    rw [h3]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h2.2 ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (GlRel.deg_le_succ _ h1.1)
    · exact Submodule.smul_mem _ _ (GlRel.deg_le_succ _ h1.2)
    · exact Submodule.smul_mem _ _ (GlRel.deg_mono (by omega) hY)
  have e : -((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop L U)) * Y
      * ((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) • (Complex.I • Zop L U))
      = (-((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) * Complex.I * ((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ)
          * Complex.I))) • (Zop L U * Y * Zop L U) := by
    simp only [neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul]
  rw [e]
  exact Submodule.smul_mem _ _ hZ

/-- The site partial trace preserves `𝒟_D`. -/
lemma ptr_mem_deg [NeZero d] (hc : CommU L U) :
    ∀ (D : ℕ) {Y : Matrix m m ℂ}, Y ∈ L.deg D → U.ptr Y ∈ L.deg D := by
  intro D
  induction D with
  | zero =>
    intro Y hY a b
    unfold MU.ptr
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro y _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc a b x y, Matrix.mul_assoc (U.E x y) (L.g a b) Y,
      hY a b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (L.g a b), hc a b y x, ← Matrix.mul_assoc]
  | succ D ih =>
    intro Y hY
    refine GlRel.deg_succ_induction (P := fun Y => U.ptr Y ∈ L.deg (D + 1))
      (by show U.ptr 0 ∈ L.deg (D + 1); rw [U.ptr_zero]; exact Submodule.zero_mem _) ?_ ?_ ?_ ?_ Y hY
    · intro x y hx hy; rw [U.ptr_add]; exact Submodule.add_mem _ hx hy
    · intro c x hx; rw [U.ptr_smul]; exact Submodule.smul_mem _ c hx
    · intro x hx; exact GlRel.deg_le_succ D (ih hx)
    · intro a b x hx
      rw [U.ptr_mul_left (hc a b)]
      exact GlRel.g_mul_mem a b (ih hx)

/-- lem:create(a), sharp form: `‖(R^*YR)_traceless‖² ≤ 2c(D)/(dW₀) ‖Y‖²` for `Y ∈ 𝒟_D` acting
trivially on the fresh site. -/
theorem create_a [NeZero d] (hg : StarG L) (hU : StarU U) (hc : CommU L U) (D : ℕ)
    {Y : Matrix m m ℂ} (hY : Y ∈ L.deg D) (hYU : U.Comm Y) :
    hn ((Rop L U 0)ᴴ * Y * Rop L U 0 - U.ptr ((Rop L U 0)ᴴ * Y * Rop L U 0)) ^ 2
      ≤ 2 * (GlRel.cD d D : ℝ) / ((d : ℝ) * W0 s) * hn Y ^ 2 := by
  obtain ⟨hR1, hR2⟩ := R0_unitary hg hU hc
  have hU' := star_U hU
  set R := Rop L U 0 with hRdef
  set K := Rᴴ * (Y * R - R * Y) with hK
  have e1 : Rᴴ * Y * R = Y + K := by
    rw [hK, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR1, Matrix.one_mul]; abel
  have e2 : Rᴴ * Y * R - U.ptr (Rᴴ * Y * R) = K - U.ptr K := by
    rw [e1, U.ptr_add, U.ptr_of_comm hYU]; abel
  rw [e2]
  have h1 : hn (K - U.ptr K) ≤ hn (Y * R - R * Y) := by
    calc hn (K - U.ptr K) ≤ hn K := hn_sub_ptr_le U hU' K
      _ = hn (Y * R - R * Y) := hn_mul_unitary_left hR2
  -- `[Y, R] = (c i) • (Y X - X Y)`
  have e3 : Y * R - R * Y = ((((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) * Complex.I) •
      (-(Xop L U * Y - Y * Xop L U)) := by
    rw [hRdef, R0_eq, ← Z_comm, smul_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1; abel
  have hnc : ‖(((Real.sqrt (W0 s))⁻¹ : ℝ) : ℂ) * Complex.I‖ ^ 2 = (W0 s)⁻¹ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (W0_pos s).le]
  -- `‖[X, Y]‖² = (2/d) ⟪Y, 𝒞Y⟫`
  have e4 : (trace ((Xop L U * Y - Y * Xop L U)ᴴ * (Xop L U * Y - Y * Xop L U)))
      = ((d : ℂ))⁻¹ * (2 * trace (Yᴴ * L.cas Y)) := by
    rw [X_comm_eq hYU, trace_blk U hU' (commF_N hc hYU), L.trace_cas_self (star_G hg)]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  obtain ⟨hpos, hle, -⟩ := L.cas_bounds (star_G hg) D hY
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hW := W0_pos s
  have h2 : hn (Y * R - R * Y) ^ 2 ≤ 2 * (GlRel.cD d D : ℝ) / ((d : ℝ) * W0 s) * hn Y ^ 2 := by
    rw [e3, hn_smul, mul_pow, hnc, hn_neg, hn_sq, e4, hn_sq]
    have : (((d : ℂ))⁻¹ * (2 * trace (Yᴴ * L.cas Y))).re
        = (d : ℝ)⁻¹ * (2 * (trace (Yᴴ * L.cas Y)).re) := by
      rw [show ((d : ℂ))⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [this]
    calc (W0 s)⁻¹ * ((d : ℝ)⁻¹ * (2 * (trace (Yᴴ * L.cas Y)).re))
        ≤ (W0 s)⁻¹ * ((d : ℝ)⁻¹ * (2 * ((GlRel.cD d D : ℝ) * (trace (Yᴴ * Y)).re))) := by
          gcongr
      _ = _ := by field_simp <;> ring
  calc hn (K - U.ptr K) ^ 2 ≤ hn (Y * R - R * Y) ^ 2 :=
        pow_le_pow_left₀ (hn_nonneg _) h1 2
    _ ≤ _ := h2

/-- lem:create(c): the identity-to-identity block is `1 - 𝒞/(dW₀)`, and
`‖(𝒱₀ - 1)Y‖ ≤ c(D)/(dW₀) ‖Y‖` on `𝒟_D`. -/
theorem create_c [NeZero d] (hg : StarG L) (hU : StarU U) (hc : CommU L U) (D : ℕ)
    {Y : Matrix m m ℂ} (hY : Y ∈ L.deg D) (hYU : U.Comm Y) :
    U.ptr ((Rop L U 0)ᴴ * Y * Rop L U 0) = Y - (((d : ℂ)) * ((W0 s : ℝ) : ℂ))⁻¹ • L.cas Y
      ∧ hn ((((d : ℂ)) * ((W0 s : ℝ) : ℂ))⁻¹ • L.cas Y) ≤ (GlRel.cD d D : ℝ) / ((d : ℝ) * W0 s) * hn Y := by
  refine ⟨?_, ?_⟩
  · rw [← star_eq_conjTranspose]; exact onesite_i hg hU hc hYU
  · obtain ⟨-, -, h3⟩ := L.cas_bounds (star_G hg) D hY
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hW := W0_pos s
    rw [hn_smul]
    have hn1 : ‖(((d : ℂ)) * ((W0 s : ℝ) : ℂ))⁻¹‖ = ((d : ℝ) * W0 s)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hW]
    rw [hn1, div_eq_inv_mul, mul_assoc]
    gcongr
    have : hn (L.cas Y) ^ 2 ≤ ((GlRel.cD d D : ℝ)) ^ 2 * hn Y ^ 2 := by rw [hn_sq, hn_sq]; exact h3
    exact hn_le_of_sq_le (by positivity) this

end Create

end Kpz.CurrentBound
