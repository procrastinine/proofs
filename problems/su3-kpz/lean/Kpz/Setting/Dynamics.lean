import Kpz.Setting.Bond

/-!
# The Liouvillian and the dynamics of a general nearest-neighbour chain

eq:K and lem:K, for the chain with site `ℂ^d` and an arbitrary Hermitian bond
`B : Bond d` (the generalization of `Kpz/Setting/SwapLiouville.lean`, which treats the swap). The proofs
are those of `Kpz/Setting/SwapLiouville.lean` with the bound `‖[h_{X,X+1}, v]‖ ≤ 2M‖v‖` in place of
`2‖v‖`; no Lieb–Robinson bound and no essential self-adjointness is used.

* `B.Kfun v`, `B.Kloc : Loc d →ₗ Loc d`: the Liouvillian `K A = Σ_x [h_{x,x+1}, A]` (eq:K);
  `Kfun_eq`: on `ℋ_{[a,a+r)}` it is `K_Λ` for every frame `Λ ⊇ [a-1, a+r]`; `K_emb`.
* lem:K: (i) `Kloc_symm`; (ii) `norm_Kloc_pow_le`, `‖K^n A‖ ≤ (2M)^n (r+n)!/r! ‖A‖`;
  (iv) `Kfun_Sh`, `U_Sh`; (iii) is replaced by `analytic_Kloc : AnalyticGen (Loc d) Kloc (1/(2M))`
  and the group `B.U t` it generates: `U_add`, `norm_U`, `U_unitary`, `adjoint_U`,
  `continuous_U`, `U_hasSum`, `hasDerivAt_U` (`d/dt U_t A = U_t iKA` for local `A`),
  `U_comm_of` (bounded operators intertwining `K` commute with `U_t`).
* `B.UΛ b L t`: the group of the finite-volume Liouvillian `K_Λ`; `tendsto_UΛ_of_frames`:
  `U^{Λ_n}_t → U_t` strongly along every exhaustion `Λ_n` whose two ends escape to infinity, and
  `tendsto_UΛ` along `Λ_n = [-n, n]` (lem:U-tau, in `ℋ`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

lemma summable_of_pow_bound' {r : ℕ} {c : ℕ → ℝ} {C K : ℝ} (hK : 0 < K) (h0 : ∀ n, 0 ≤ c n)
    (h : ∀ n, c n ≤ K ^ n * ((r + n).factorial / r.factorial : ℝ) * C) {t : ℝ}
    (ht : |t| < 1 / K) : Summable fun n : ℕ => |t| ^ n / (n.factorial : ℝ) * c n := by
  have hr : ‖K * |t|‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [lt_div_iff₀ hK] at ht; linarith
  have hs := (summable_choose_mul_geometric_of_norm_lt_one r hr).mul_left C
  refine Summable.of_nonneg_of_le (fun n => by have := h0 n; positivity) (fun n => ?_) hs
  have hC : 0 ≤ C := by
    have := (h0 0).trans (h 0)
    have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simpa [div_self h1] using this
  have e : (((n + r).choose r : ℕ) : ℝ) = (r + n).factorial / (r.factorial * n.factorial) := by
    rw [add_comm n r, Nat.cast_add_choose]
  have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc |t| ^ n / (n.factorial : ℝ) * c n
      ≤ |t| ^ n / (n.factorial : ℝ) * (K ^ n * ((r + n).factorial / r.factorial : ℝ) * C) :=
        mul_le_mul_of_nonneg_left (h n) (by positivity)
    _ = C * ((((n + r).choose r : ℕ) : ℝ) * (K * |t|) ^ n) := by
        rw [e, mul_pow]; field_simp

namespace Bond

variable (B : Bond d)

/-! ### The Liouvillian -/

open Classical in
/-- The Liouvillian `K v = Σ_x [h_{x,x+1}, v]` on local vectors (`0` on the others). -/
def Kfun (v : Hs d) : Hs d :=
  if h : v ∈ Loc d then
    B.KΛ (-((Classical.choose h : ℕ) : ℤ) - 1) (2 * Classical.choose h + 1 + 2) v
  else 0

/-- On `ℋ_{[a,a+r)}`, `K = K_Λ` for every frame `Λ ⊇ [a-1, a+r]`. -/
theorem Kfun_eq {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) {b : ℤ} {L : ℕ}
    (hb : b ≤ a - 1) (hL : a + r + 1 ≤ b + L) : B.Kfun v = B.KΛ b L v := by
  have hloc := mem_Loc_of_mem hv
  unfold Kfun
  rw [dif_pos hloc]
  have hN := Classical.choose_spec hloc
  set N := Classical.choose hloc
  set P : ℕ := a.natAbs + r + N + 1 with hP
  rw [B.KΛ_frame hv hb hL,
    ← B.KΛ_frame hv (b := -(P : ℤ)) (L := 2 * P + 1) (by omega) (by push_cast; omega),
    B.KΛ_frame hN (b := -(P : ℤ)) (L := 2 * P + 1) (by omega) (by push_cast; omega)]

lemma Kfun_mem {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) :
    B.Kfun v ∈ HL (Iv (a - 1) (r + 2)) := by
  rw [B.Kfun_eq hv (b := a - 1) (L := r + 2) le_rfl (by push_cast; omega)]
  exact B.KΛ_mem _ _ _

/-- **eq:K** in matrix form, on a frame containing the support with a margin of one site. -/
theorem K_emb_frame (b : ℤ) (L : ℕ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) {a : ℤ} {r : ℕ}
    (hY : emb b L Y ∈ HL (Iv a r)) (hb : b ≤ a - 1) (hL : a + r + 1 ≤ b + L) :
    B.Kfun (emb b L Y) = emb b L (B.HZ b L * Y - Y * B.HZ b L) := by
  rw [B.Kfun_eq hY hb hL, B.KΛ_emb]

/-- The Liouvillian as a linear map on the local vectors. -/
def Kloc : Loc d →ₗ[ℂ] Loc d where
  toFun v := ⟨B.Kfun (v : Hs d), by
    obtain ⟨N, hN⟩ := v.2
    exact mem_Loc_of_mem (B.Kfun_mem hN)⟩
  map_add' := by
    rintro ⟨v, N, hN⟩ ⟨v', N', hN'⟩
    apply Subtype.ext
    show B.Kfun (v + v') = B.Kfun v + B.Kfun v'
    have h1 : v ∈ HL (Iv (-((max N N' : ℕ) : ℤ)) (2 * max N N' + 1)) :=
      HL_mono (Iv_subset (by have := le_max_left N N'; omega)
        (by have := le_max_left N N'; push_cast; omega)) hN
    have h2 : v' ∈ HL (Iv (-((max N N' : ℕ) : ℤ)) (2 * max N N' + 1)) :=
      HL_mono (Iv_subset (by have := le_max_right N N'; omega)
        (by have := le_max_right N N'; push_cast; omega)) hN'
    rw [B.Kfun_eq (add_mem h1 h2) le_rfl (L := 2 * max N N' + 1 + 2) (by push_cast; omega),
      B.Kfun_eq h1 le_rfl (L := 2 * max N N' + 1 + 2) (by push_cast; omega),
      B.Kfun_eq h2 le_rfl (L := 2 * max N N' + 1 + 2) (by push_cast; omega), map_add]
  map_smul' := by
    rintro c ⟨v, N, hN⟩
    apply Subtype.ext
    show B.Kfun (c • v) = c • B.Kfun v
    rw [B.Kfun_eq (Submodule.smul_mem _ c hN) le_rfl (L := 2 * N + 1 + 2) (by push_cast; omega),
      B.Kfun_eq hN le_rfl (L := 2 * N + 1 + 2) (by push_cast; omega), map_smul]

lemma Kloc_coe (v : Loc d) : ((B.Kloc v : Loc d) : Hs d) = B.Kfun (v : Hs d) := rfl

lemma Kfun_add {v v' : Hs d} (hv : v ∈ Loc d) (hv' : v' ∈ Loc d) :
    B.Kfun (v + v') = B.Kfun v + B.Kfun v' :=
  congrArg Subtype.val (B.Kloc.map_add ⟨v, hv⟩ ⟨v', hv'⟩)

lemma Kfun_smul {v : Hs d} (hv : v ∈ Loc d) (c : ℂ) : B.Kfun (c • v) = c • B.Kfun v :=
  congrArg Subtype.val (B.Kloc.map_smul c ⟨v, hv⟩)

lemma Kfun_sub {v v' : Hs d} (hv : v ∈ Loc d) (hv' : v' ∈ Loc d) :
    B.Kfun (v - v') = B.Kfun v - B.Kfun v' :=
  congrArg Subtype.val (B.Kloc.map_sub ⟨v, hv⟩ ⟨v', hv'⟩)

lemma Kfun_mem_Loc {v : Hs d} (hv : v ∈ Loc d) : B.Kfun v ∈ Loc d := (B.Kloc ⟨v, hv⟩).2

/-- `K^n = K_Λ^n` on `ℋ_{[a,a+r)}` for frames containing `[a-n, a+r+n)`. -/
theorem Kloc_pow_eq (b : ℤ) (L : ℕ) : ∀ (n : ℕ) (a : ℤ) (r : ℕ) (v : Loc d),
    (v : Hs d) ∈ HL (Iv a r) → b ≤ a - n → a + r + n ≤ b + L →
      (((B.Kloc ^ n) v : Loc d) : Hs d) = (B.KΛ b L ^ n) (v : Hs d)
        ∧ (((B.Kloc ^ n) v : Loc d) : Hs d) ∈ HL (Iv (a - n) (r + 2 * n)) := by
  intro n
  induction n with
  | zero => intro a r v hv _ _; simpa using hv
  | succ n ih =>
    intro a r v hv hb hL
    push_cast at hb hL
    have h1 : ((B.Kloc v : Loc d) : Hs d) = B.KΛ b L (v : Hs d) :=
      B.Kfun_eq hv (by omega) (by omega)
    have h2 : ((B.Kloc v : Loc d) : Hs d) ∈ HL (Iv (a - 1) (r + 2)) := B.Kfun_mem hv
    obtain ⟨e, m⟩ := ih (a - 1) (r + 2) (B.Kloc v) h2 (by omega) (by push_cast; omega)
    rw [pow_succ_apply', pow_succ, ContinuousLinearMap.mul_apply, ← h1]
    exact ⟨e, HL_mono (Iv_subset (by push_cast; omega) (by push_cast; omega)) m⟩

/-- **lem:K(ii)** (`ℋ` norm): `‖K^n A‖ ≤ (2M)^n (r+n)!/r! ‖A‖` for `A ∈ ℋ_{[a,a+r)}`. -/
theorem norm_Kloc_pow_le {a : ℤ} {r : ℕ} (v : Loc d) (hv : (v : Hs d) ∈ HL (Iv a r)) (n : ℕ) :
    ‖(((B.Kloc ^ n) v : Loc d) : Hs d)‖
      ≤ (2 * B.M) ^ n * ((r + n).factorial / r.factorial : ℝ) * ‖(v : Hs d)‖ := by
  rw [(B.Kloc_pow_eq (a - n) (r + 2 * n) n a r v hv le_rfl (by push_cast; omega)).1]
  exact B.norm_KΛ_pow_le _ _ n a r _ hv

/-- **lem:K(i)**: `⟨KA, B⟩ = ⟨A, KB⟩` for local `A`, `B`. -/
theorem Kloc_symm (x y : Loc d) :
    ⟪((B.Kloc x : Loc d) : Hs d), (y : Hs d)⟫_ℂ = ⟪(x : Hs d), ((B.Kloc y : Loc d) : Hs d)⟫_ℂ := by
  obtain ⟨v, N, hN⟩ := x
  obtain ⟨v', N', hN'⟩ := y
  show ⟪B.Kfun v, v'⟫_ℂ = ⟪v, B.Kfun v'⟫_ℂ
  have h1 : v ∈ HL (Iv (-((max N N' : ℕ) : ℤ)) (2 * max N N' + 1)) :=
    HL_mono (Iv_subset (by have := le_max_left N N'; omega)
      (by have := le_max_left N N'; push_cast; omega)) hN
  have h2 : v' ∈ HL (Iv (-((max N N' : ℕ) : ℤ)) (2 * max N N' + 1)) :=
    HL_mono (Iv_subset (by have := le_max_right N N'; omega)
      (by have := le_max_right N N'; push_cast; omega)) hN'
  rw [B.Kfun_eq h1 le_rfl (L := 2 * max N N' + 1 + 2) (by push_cast; omega),
    B.Kfun_eq h2 le_rfl (L := 2 * max N N' + 1 + 2) (by push_cast; omega), B.KΛ_symm]

lemma Kfun_symm {v v' : Hs d} (hv : v ∈ Loc d) (hv' : v' ∈ Loc d) :
    ⟪B.Kfun v, v'⟫_ℂ = ⟪v, B.Kfun v'⟫_ℂ := B.Kloc_symm ⟨v, hv⟩ ⟨v', hv'⟩

/-- **lem:K(iv)**: `K` commutes with translations. -/
theorem Kfun_Sh {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) (n : ℤ) :
    B.Kfun (Sh n v) = Sh n (B.Kfun v) := by
  rw [B.Kfun_eq (Sh_mem_HL hv n) (b := a - 1 + n) (L := r + 2) (by omega) (by push_cast; omega),
    B.Kfun_eq hv (b := a - 1) (L := r + 2) le_rfl (by push_cast; omega), B.KΛ_eq_emb,
    B.KΛ_eq_emb, toMat_Sh, Sh_emb, B.HZ_shift]

lemma Kfun_Sh_loc {v : Hs d} (hv : v ∈ Loc d) (n : ℤ) : B.Kfun (Sh n v) = Sh n (B.Kfun v) := by
  obtain ⟨N, hN⟩ := hv; exact B.Kfun_Sh hN n

/-! ### Analyticity -/

/-- The local vectors are analytic vectors for `K`, with radius `1/(2M)` (the substitute for
Nelson's theorem in lem:K(iii)). -/
theorem analytic_Kloc : AnalyticGen (Loc d) B.Kloc (1 / (2 * B.M)) where
  pos := by have := B.M_pos; positivity
  dense := dense_Loc
  symm := B.Kloc_symm
  summ := by
    rintro ⟨v, N, hN⟩ t ht
    exact summable_of_pow_bound' (r := 2 * N + 1) (C := ‖v‖) (by have := B.M_pos; positivity)
      (fun n => norm_nonneg _) (fun n => B.norm_Kloc_pow_le ⟨v, N, hN⟩ hN n) ht

/-- The finite-volume Liouvillian on the local vectors. -/
def KΛloc (b : ℤ) (L : ℕ) : Loc d →ₗ[ℂ] Loc d :=
  ((B.KΛ b L : Hs d →L[ℂ] Hs d) : Hs d →ₗ[ℂ] Hs d).restrict
    (fun v _ => mem_Loc_of_mem (B.KΛ_mem b L v))

lemma KΛloc_coe (b : ℤ) (L : ℕ) (v : Loc d) :
    ((B.KΛloc b L v : Loc d) : Hs d) = B.KΛ b L (v : Hs d) := rfl

lemma KΛloc_pow_coe (b : ℤ) (L : ℕ) (n : ℕ) (v : Loc d) :
    (((B.KΛloc b L ^ n) v : Loc d) : Hs d) = (B.KΛ b L ^ n) (v : Hs d) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ_apply', ih, pow_succ, ContinuousLinearMap.mul_apply, KΛloc_coe]

lemma KΛloc_symm (b : ℤ) (L : ℕ) (x y : Loc d) :
    ⟪((B.KΛloc b L x : Loc d) : Hs d), (y : Hs d)⟫_ℂ
      = ⟪(x : Hs d), ((B.KΛloc b L y : Loc d) : Hs d)⟫_ℂ := by
  rw [KΛloc_coe, KΛloc_coe]; exact B.KΛ_symm b L _ _

lemma KΛloc_summ (b : ℤ) (L : ℕ) (x : Loc d) (t : ℝ) (ht : |t| < 1 / (2 * B.M)) :
    Summable fun n : ℕ => |t| ^ n / (n.factorial : ℝ) * ‖(((B.KΛloc b L ^ n) x : Loc d) : Hs d)‖ := by
  obtain ⟨v, N, hN⟩ := x
  refine summable_of_pow_bound' (r := 2 * N + 1) (C := ‖v‖) (by have := B.M_pos; positivity)
    (fun n => norm_nonneg _) (fun n => ?_) ht
  have e := B.KΛloc_pow_coe b L n (⟨v, N, hN⟩ : Loc d)
  rw [e]
  exact B.norm_KΛ_pow_le b L n (-(N : ℤ)) (2 * N + 1) v hN

theorem analytic_KΛloc (b : ℤ) (L : ℕ) :
    AnalyticGen (Loc d) (B.KΛloc b L) (1 / (2 * B.M)) where
  pos := by have := B.M_pos; positivity
  dense := dense_Loc
  symm := B.KΛloc_symm b L
  summ := B.KΛloc_summ b L

/-! ### The dynamics -/

/-- **The dynamics** `U_t = e^{itK}` on `ℋ` (lem:K(iii)). -/
def U (t : ℝ) : Hs d →L[ℂ] Hs d := B.analytic_Kloc.U t

/-- The finite-volume dynamics `e^{itK_Λ}` on `ℋ`, `Λ = [b, b+L)`. -/
def UΛ (b : ℤ) (L : ℕ) (t : ℝ) : Hs d →L[ℂ] Hs d := (B.analytic_KΛloc b L).U t

theorem U_add (s t : ℝ) (v : Hs d) : B.U (s + t) v = B.U s (B.U t v) :=
  B.analytic_Kloc.U_add_apply s t v

theorem U_zero (v : Hs d) : B.U 0 v = v := by
  unfold U; rw [B.analytic_Kloc.U_zero]; rfl

theorem norm_U (t : ℝ) (v : Hs d) : ‖B.U t v‖ = ‖v‖ := B.analytic_Kloc.norm_U t v

theorem inner_U (t : ℝ) (v w : Hs d) : ⟪B.U t v, B.U t w⟫_ℂ = ⟪v, w⟫_ℂ :=
  B.analytic_Kloc.inner_U t v w

theorem inner_U_left (t : ℝ) (v w : Hs d) : ⟪B.U t v, w⟫_ℂ = ⟪v, B.U (-t) w⟫_ℂ :=
  B.analytic_Kloc.inner_U_left t v w

theorem adjoint_U (t : ℝ) : ContinuousLinearMap.adjoint (B.U t) = B.U (-t) :=
  B.analytic_Kloc.adjoint_U t

theorem U_unitary (t : ℝ) : B.U t ∈ unitary (Hs d →L[ℂ] Hs d) :=
  B.analytic_Kloc.U_unitary t

/-- Strong continuity of `t ↦ U_t`. -/
theorem continuous_U (v : Hs d) : Continuous fun t => B.U t v :=
  B.analytic_Kloc.continuous_U v

/-- lem:K(iii), series: `U_t A = Σ_n (it)^n K^n A/n!` for local `A` and `|t| < 1/(4M)`. -/
theorem U_hasSum (v : Loc d) {t : ℝ} (ht : |t| < 1 / (4 * B.M)) :
    HasSum (fun n : ℕ => ec t n • (((B.Kloc ^ n) v : Loc d) : Hs d)) (B.U t (v : Hs d)) :=
  B.analytic_Kloc.U_hasSum v (by
    have hM := B.M_pos
    have : 1 / (4 * B.M) = 1 / (2 * B.M) / 2 := by field_simp; ring
    linarith)

/-- `d/dt U_t A = U_t (iKA)` for local `A`. -/
theorem hasDerivAt_U (v : Loc d) (t : ℝ) :
    HasDerivAt (fun t => B.U t (v : Hs d)) (B.U t (Complex.I • B.Kfun (v : Hs d))) t :=
  B.analytic_Kloc.hasDerivAt_U v t

/-- **lem:K(iv)**: `U_t` commutes with translations. -/
theorem U_Sh (t : ℝ) (n : ℤ) (v : Hs d) : B.U t (Sh n v) = Sh n (B.U t v) := by
  have := B.analytic_Kloc.intertwine B.analytic_Kloc
    ((Sh (d := d) n).toLinearIsometry.toContinuousLinearMap) (fun F O => by
      obtain ⟨O, N, hN⟩ := O
      show ⟪B.Kfun (F : Hs d), Sh n O⟫_ℂ = ⟪(F : Hs d), Sh n (B.Kfun O)⟫_ℂ
      rw [← B.Kfun_Sh hN]
      exact B.Kloc_symm F ⟨Sh n O, mem_Loc_of_mem (Sh_mem_HL hN n)⟩) t v
  exact this.symm

/-- A bounded operator `T` with `⟨KF, TO⟩ = ⟨F, TKO⟩` for local `F`, `O` commutes with the
dynamics. -/
theorem U_comm_of (T : Hs d →L[ℂ] Hs d)
    (hT : ∀ F O : Hs d, F ∈ Loc d → O ∈ Loc d → ⟪B.Kfun F, T O⟫_ℂ = ⟪F, T (B.Kfun O)⟫_ℂ)
    (t : ℝ) (v : Hs d) : T (B.U t v) = B.U t (T v) :=
  B.analytic_Kloc.intertwine B.analytic_Kloc T (fun F O => hT F O F.2 O.2) t v

/-- **lem:U-tau along every exhaustion**: if both ends of the frames `Λ_n = [b_n, b_n + L_n)`
escape to infinity, the finite-volume dynamics converge strongly to `U_t`, for every `t`. -/
theorem tendsto_UΛ_of_frames {b : ℕ → ℤ} {L : ℕ → ℕ}
    (hframe : ∀ M : ℕ, ∀ᶠ n in atTop, b n ≤ -(M : ℤ) ∧ (M : ℤ) + 1 ≤ b n + L n)
    (t : ℝ) (v : Hs d) :
    Tendsto (fun n => B.UΛ (b n) (L n) t v) atTop (𝓝 (B.U t v)) := by
  refine B.analytic_Kloc.tendsto_U
    (Kn := fun n => B.KΛloc (b n) (L n))
    (fun n => B.analytic_KΛloc _ _) ?_ ?_ t v
  · rintro ⟨x, N, hN⟩ m
    filter_upwards [hframe (N + m)] with n hn
    apply Subtype.ext
    rw [KΛloc_pow_coe]
    exact ((B.Kloc_pow_eq (b n) (L n) m _ _ ⟨x, N, hN⟩ hN (by push_cast at *; omega)
      (by push_cast at *; omega)).1).symm
  · rintro ⟨x, N, hN⟩
    refine ⟨fun m => (2 * B.M) ^ m * ((2 * N + 1 + m).factorial / (2 * N + 1).factorial : ℝ)
        * ‖x‖,
      fun t ht => summable_of_pow_bound' (by have := B.M_pos; positivity)
        (fun n => by have := B.M_pos; positivity) (fun n => le_rfl) ht,
      Eventually.of_forall fun n m => ?_⟩
    rw [KΛloc_pow_coe]
    exact B.norm_KΛ_pow_le _ _ m _ _ x hN

/-- **lem:U-tau in `ℋ`**: the finite-volume dynamics converge strongly to `U_t`
along `Λ_n = [-n, n]`, for every `t`. -/
theorem tendsto_UΛ (t : ℝ) (v : Hs d) :
    Tendsto (fun n : ℕ => B.UΛ (-(n : ℤ)) (2 * n + 1) t v) atTop (𝓝 (B.U t v)) :=
  B.tendsto_UΛ_of_frames (fun M => by
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    push_cast; omega) t v

end Bond

end Kpz.Setting
