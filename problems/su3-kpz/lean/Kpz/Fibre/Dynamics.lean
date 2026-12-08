import Kpz.Fibre.Package
import Kpz.Fibre.DynamicsBase
import Kpz.Fibre.Plancherel
import Kpz.Fibre.Overlap

/-!
# Fibre dynamics for a general bond (sec:fibers)

The dynamics `η.U t` of an arbitrary Hermitian bond is fibred at **every** real `k`
(`Kpz.Fibre.Fibred`), by the tail estimate `Bond.tail_U_exp`. Its fibre

  `η.Uf t k := fibOp (η.U t) k : Kf d →L[ℂ] Kf d`

is a strongly continuous one-parameter unitary group on `𝒦_f` (`Bond.uGroup_Uf`), and its
matrix elements between fibres of local vectors are the correlation series of
lem:measures-everywhere (`Bond.inner_Uf`):

  `⟨A[k], U_t(k) B[k]⟩ = Σ_m e^{-ikm} ⟨A, U_t 𝖲^m B⟩ = φ^{A,B}_k(t)`.

With `x_k = 𝗑[k]` (`Bond.xk`) and `e_k = e[k]` (`Kpz.Fibre.ek`, independent of the bond),
`⟨x_k, U_t(k) x_k⟩` and `⟨e_k, U_t(k) e_k⟩` are the characteristic functions of `I_k` and
`S_k` (`Bond.inner_xk_Uf`, `Bond.inner_ek_Uf`). The
bond-independent lemmas (box tails from site tails, fibres of vectors with exponential box
tails, density of local vectors in `𝒦_f`) are in `Kpz/Fibre/DynamicsBase.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Matrix MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.Fibre Kpz.Rows

open Kpz.Inputs (UGroup)

variable {d : ℕ} [NeZero d]

namespace Bond

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### `U_t` fixes the identity and preserves `ℋ_0` -/

/-- `K 1 = 0` (sec:fibers). -/
lemma Kfun_one : η.Kfun (one : Hs d) = 0 := by
  have h := η.K_emb_frame (-1) 3 1 (a := 0) (r := 1)
    (by rw [← one_eq_emb]; exact one_mem_HL _) (by norm_num) (by norm_num)
  rw [← one_eq_emb, Matrix.mul_one, Matrix.one_mul, sub_self, emb_zero] at h
  exact h

lemma inner_one_U (t : ℝ) (v : Hs d) :
    ⟪(one : Hs d), η.U t v⟫_ℂ = ⟪(one : Hs d), v⟫_ℂ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => ⟪(one : Hs d), η.U s (Sh 0 v)⟫_ℂ) 0 s := by
    intro s
    have h := η.hasDerivAt_corr_left one_mem_Loc v 0 s
    rwa [η.Kfun_one, inner_zero_left, mul_zero] at h
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [Sh_zero] at hc
  rw [hc, η.U_zero]

/-- `U_t` preserves `ℋ_0`. -/
lemma U_mem_H0 (t : ℝ) {v : Hs d} (hv : v ∈ H0) : η.U t v ∈ H0 := by
  rw [mem_H0] at hv ⊢
  have h1 := tau_eq_inner (η.U t v)
  have h2 := tau_eq_inner v
  unfold tau at h1 h2
  rw [h1, η.inner_one_U, ← h2, hv]

/-! ### `U_t` is fibred at every `k` -/

/-- The site tails of `U_t O` for `O` supported in `[-N, N]`. -/
lemma site_tail_U {N : ℕ} {O : Hs d} (hO : O ∈ HL (Iv (-(N : ℤ)) (2 * N + 1))) (t : ℝ)
    (n : ℕ) (y : ℤ) (hy : y ≤ -(N : ℤ) - n ∨ (N : ℤ) + n ≤ y) :
    ‖η.U t O - EL (Ns y) (η.U t O)‖
      ≤ ‖O‖ * Real.exp (32 * η.M * |t|) * Real.exp (-(n : ℝ)) := by
  have h := η.tail_U_exp hO n y (Or.inr (by push_cast; omega)) t
  refine h.trans (le_of_eq ?_)
  rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]

/-- `‖U_t O - E_{[-M',M']} U_t O‖ ≤ 2‖O‖ e^{32M|t|} e^{N-M'}` for `O` supported in `[-N,N]`. -/
theorem box_tail_U {N M' : ℕ} (hNM : N ≤ M') {O : Hs d}
    (hO : O ∈ HL (Iv (-(N : ℤ)) (2 * N + 1))) (t : ℝ) :
    ‖η.U t O - EL (Iv (-(M' : ℤ)) (2 * M' + 1)) (η.U t O)‖
      ≤ 2 * (‖O‖ * Real.exp (32 * η.M * |t|)) * Real.exp ((N : ℝ) - M') :=
  norm_sub_EL_box hNM (η.site_tail_U hO t) (by positivity)

/-- `U_t O` has a fibre at every `k`, for every local `O ∈ ℋ_0`. -/
theorem hasFib_U (k t : ℝ) {O : Hs d} (hO : O ∈ Loc d) (hO0 : O ∈ H0) :
    ∃ c, HasFib k (η.U t O) c := by
  obtain ⟨N, hN⟩ := hO
  refine hasFib_of_box_tail k (η.U_mem_H0 t hO0) (N := N)
    (K := 2 * (‖O‖ * Real.exp (32 * η.M * |t|))) (by positivity) fun i => ?_
  refine (η.box_tail_U (Nat.le_add_right N i) hN t).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast; ring

theorem shComm_U (t : ℝ) : ShComm (η.U t) := fun n v => η.U_Sh t n v

/-- **`U_t` is fibred at every `k`.** -/
theorem fibred_U (t k : ℝ) : Fibred k (η.U t) :=
  Fibred.of_basis (η.shComm_U t) k fun w hw =>
    η.hasFib_U k t (single_mem_Loc w 1) (ew_mem_H0 hw.ne_zero)

/-! ### The fibre dynamics `Uf t k` -/

/-- **The fibre dynamics** `U_t(k)`, the fibre at `k` of `U_t` (in the manuscript:
`e^{itK(k)}`, sec:fibers). -/
def Uf (t k : ℝ) : Kf d →L[ℂ] Kf d := fibOp (η.U t) k

theorem Uf_zero (k : ℝ) : η.Uf 0 k = 1 := by
  have h : η.U 0 = 1 := ContinuousLinearMap.ext fun v => η.U_zero v
  unfold Uf; rw [h, fibOp_one]

theorem Uf_add (s t k : ℝ) : η.Uf (s + t) k = η.Uf s k * η.Uf t k := by
  have h : η.U (s + t) = η.U s * η.U t := ContinuousLinearMap.ext fun v => η.U_add s t v
  unfold Uf; rw [h, fibOp_mul (η.fibred_U s k) (η.fibred_U t k)]

theorem Uf_adjoint (t k : ℝ) : ContinuousLinearMap.adjoint (η.Uf t k) = η.Uf (-t) k := by
  unfold Uf; rw [← fibOp_adjoint, η.adjoint_U]

theorem Uf_neg_mul (t k : ℝ) : η.Uf (-t) k * η.Uf t k = 1 := by
  rw [← Uf_add, neg_add_cancel, Uf_zero]

theorem inner_Uf_Uf (t k : ℝ) (a b : Kf d) : ⟪η.Uf t k a, η.Uf t k b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Uf_adjoint, ← ContinuousLinearMap.mul_apply,
    Uf_neg_mul, ContinuousLinearMap.one_apply]

theorem norm_Uf (t k : ℝ) (b : Kf d) : ‖η.Uf t k b‖ = ‖b‖ := by
  have h2 : ‖η.Uf t k b‖ ^ 2 = ‖b‖ ^ 2 := by
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (η.Uf t k b)).trans
      ((congrArg Complex.re (η.inner_Uf_Uf t k b b)).trans
        (norm_sq_eq_re_inner (𝕜 := ℂ) b).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- `(U_t B)[k] = U_t(k) B[k]`. -/
theorem hasFib_U_apply {k : ℝ} {B : Hs d} {b : Kf d} (hB : HasFib k B (b : Hs d)) (t : ℝ) :
    HasFib k (η.U t B) (η.Uf t k b : Kf d) := (η.fibred_U t k).hasFib_apply hB

/-- **Matrix elements of the fibre dynamics** (lem:measures-everywhere): for local
`A ∈ ℋ_0`, local `B`, with fibres `a`, `b` at `k`,
`⟨a, U_t(k) b⟩ = Σ_m e^{-ikm} ⟨A, U_t 𝖲^m B⟩`. -/
theorem inner_Uf {k : ℝ} {A B : Hs d} {a b : Kf d} (hA : A ∈ L0 d) (hB : B ∈ Loc d)
    (ha : HasFib k A (a : Hs d)) (hb : HasFib k B (b : Hs d)) (t : ℝ) :
    ⟪a, η.Uf t k b⟫_ℂ = η.phi A B k t := by
  have h := fiber_ip_op (η.shComm_U t) ha hb (η.corr_norm_summable hA hB t)
  unfold Uf phi
  rw [← h.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [ph_eq]

/-! ### `x_k` and `e_k` -/

variable (q) in
/-- **`x_k = 𝗑[k]`** (def:SI). -/
def xk (k : ℝ) : Kf d := fibK k (η.xv q)

lemma hasFib_xv (hc : η.Conserves q) (k : ℝ) : HasFib k (η.xv q) (η.xk q k : Kf d) :=
  hasFib_local k (xv_mem (η := η) (q := q)) (xv_mem_H0 hc)

/-- `⟨x_k, U_t(k) x_k⟩ = Σ_m e^{-ikm} ⟨𝗑, U_t 𝖲^m 𝗑⟩`. -/
theorem inner_xk_Uf (hc : η.Conserves q) (k t : ℝ) :
    ⟪η.xk q k, η.Uf t k (η.xk q k)⟫_ℂ = η.phi (η.xv q) (η.xv q) k t :=
  η.inner_Uf (η.xv_mem_L0 hc) (η.xv_mem_L0 hc).1 (η.hasFib_xv hc k) (η.hasFib_xv hc k) t

/-- `⟨e_k, U_t(k) e_k⟩ = Σ_m e^{-ikm} ⟨e, U_t 𝖲^m e⟩`. -/
theorem inner_ek_Uf (hq : trace q = 0) (k t : ℝ) :
    ⟪ek q k, η.Uf t k (ek q k)⟫_ℂ = η.phi (ev q) (ev q) k t :=
  η.inner_Uf (ev_mem_L0 hq) (ev_mem_L0 hq).1 (hasFib_ev hq k) (hasFib_ev hq k) t

/-- `‖x_k‖² = ι`. -/
theorem norm_xk_sq (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (k : ℝ) :
    ‖η.xk q k‖ ^ 2 = η.iota q := by
  have h := η.inner_xk_Uf hc k 0
  rw [η.Uf_zero, ContinuousLinearMap.one_apply, η.phi_xv_zero hc hqH hq0] at h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h]
  exact Complex.ofReal_re _

/-! ### Strong continuity -/

/-- `U_h(k) b → b` as `h → 0`. -/
lemma tendsto_Uf_zero (k : ℝ) (b : Kf d) :
    Tendsto (fun h : ℝ => η.Uf h k b) (𝓝 0) (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b', hL0, hbb⟩ := exists_local_approx b (show 0 < ε / 3 by positivity)
  obtain ⟨B', hb'⟩ : ∃ B' : Hs d, (b' : Hs d) = B' := ⟨_, rfl⟩
  rw [hb'] at hL0
  have hK : B' ∈ Kf d := by rw [← hb']; exact b'.2
  have hfib : HasFib k B' (b' : Hs d) := by rw [hb']; exact hasFib_self k hK
  have hg : ∀ h : ℝ, ‖η.Uf h k b' - b'‖ ^ 2 = 2 * ‖b'‖ ^ 2 - 2 * (η.phi B' B' k h).re := by
    intro h
    rw [norm_sub_sq_of_norm_eq (η.norm_Uf h k b'), η.inner_Uf hL0 hL0.1 hfib hfib h]
  have hcont : Continuous fun h : ℝ => 2 * ‖b'‖ ^ 2 - 2 * (η.phi B' B' k h).re :=
    continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (η.continuous_phi_t hL0 hL0.1 k)))
  have h0 : 2 * ‖b'‖ ^ 2 - 2 * (η.phi B' B' k 0).re = 0 := by
    rw [← hg 0, η.Uf_zero, ContinuousLinearMap.one_apply, sub_self, norm_zero]; norm_num
  have h2 := hcont.tendsto 0
  rw [h0] at h2
  have h3 := (tendsto_order.1 h2).2 ((ε / 3) ^ 2) (by positivity)
  filter_upwards [h3] with h hh
  rw [← hg h] at hh
  have h4 : ‖η.Uf h k b' - b'‖ < ε / 3 := by
    by_contra hcon
    rw [not_lt] at hcon
    have := pow_le_pow_left₀ (by positivity) hcon 2
    linarith
  rw [dist_eq_norm]
  have e : η.Uf h k b - b = η.Uf h k (b - b') + (η.Uf h k b' - b') + (b' - b) := by
    rw [map_sub]; abel
  rw [e]
  have h5 : ‖η.Uf h k (b - b')‖ < ε / 3 := by rw [η.norm_Uf, norm_sub_rev]; exact hbb
  calc ‖η.Uf h k (b - b') + (η.Uf h k b' - b') + (b' - b)‖
      ≤ ‖η.Uf h k (b - b')‖ + ‖η.Uf h k b' - b'‖ + ‖b' - b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- **Strong continuity of the fibre dynamics.** -/
theorem continuous_Uf (k : ℝ) (b : Kf d) : Continuous fun t : ℝ => η.Uf t k b := by
  rw [continuous_iff_continuousAt]
  intro s
  have e : (fun t : ℝ => η.Uf t k b) = fun t => η.Uf s k (η.Uf (t - s) k b) := by
    funext t
    rw [← ContinuousLinearMap.mul_apply, ← Uf_add]; congr 2; ring
  have h1 : Tendsto (fun t : ℝ => t - s) (𝓝 s) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t - s) := by fun_prop
    simpa only [sub_self] using h.tendsto s
  have h2 := ((η.Uf s k).continuous.tendsto b).comp ((η.tendsto_Uf_zero k b).comp h1)
  unfold ContinuousAt
  rw [e]
  have e2 : η.Uf s k (η.Uf (s - s) k b) = η.Uf s k b := by
    rw [sub_self, η.Uf_zero, ContinuousLinearMap.one_apply]
  show Tendsto (fun t => η.Uf s k (η.Uf (t - s) k b)) (𝓝 s)
    (𝓝 (η.Uf s k (η.Uf (s - s) k b)))
  rw [e2]
  exact h2

/-- **The fibre dynamics is a strongly continuous one-parameter unitary group** on `𝒦_f`, at
every `k`. -/
theorem uGroup_Uf (k : ℝ) : UGroup (fun t : ℝ => η.Uf t k) where
  zero := η.Uf_zero k
  add := fun s t => η.Uf_add s t k
  adj := fun t => η.Uf_adjoint t k
  cont := fun b => η.continuous_Uf k b

end Bond

end Kpz.Setting
