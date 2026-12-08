import Kpz.CurrentBound.Gram
import Kpz.CurrentBound.Colligation

/-!
# lem:column, finite-volume core

* `ptrLeft O k = τ_{k-1} ⋯ τ_0 O` and `spanPart O k = ptrLeft O k - ptrLeft O (k+1)`, the part of
  exact span starting at site `k`; these are pairwise orthogonal (`spanPart_orth`), and
  `ptrLeft O R = 0` is the hypothesis "no one-site part" for `O` on the sites `0, …, R`;
* `lam_bound`: `|Λ_O(Z)| ≤ √α_n √|Reg| √(d^R) √R ‖O‖ ‖Z‖` (proof of lem:column: `‖w‖ ≤ √(α_n R₀)‖O‖`);
* `column`: for `|ζ| < 1`, `Σ_{m ≥ 1} a_m ζ^m` converges and has modulus `≤ 2√(2R) α_n nrm O`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker InnerProductSpace

namespace Kpz.CurrentBound

open Kpz.Rows.Finite

open Kpz.Lax

variable {d : ℕ} [NeZero d]

/-! ### Exact-span decomposition -/

section Span

variable {r : ℕ}

/-- `ptrLeft O k = τ_{k-1} ⋯ τ_0 O`: the normalized partial trace over the sites `0, …, k-1`. -/
def ptrLeft (O : Matrix (Cfg d r) (Cfg d r) ℂ) : ℕ → Matrix (Cfg d r) (Cfg d r) ℂ
  | 0 => O
  | k + 1 => if h : k < r then (siteMU ⟨k, h⟩).ptr (ptrLeft O k) else ptrLeft O k

/-- The part of `O` of exact span starting at site `k` (leftmost occupied site `k`). -/
def spanPart (O : Matrix (Cfg d r) (Cfg d r) ℂ) (k : ℕ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrLeft O k - ptrLeft O (k + 1)

lemma ptrLeft_succ (O : Matrix (Cfg d r) (Cfg d r) ℂ) (k : ℕ) (hk : k < r) :
    ptrLeft O (k + 1) = (siteMU ⟨k, hk⟩).ptr (ptrLeft O k) := by
  rw [ptrLeft, dif_pos hk]

lemma ptrLeft_comm (O : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ∀ k (i : Fin r), i.val < k → (siteMU i).Comm (ptrLeft O k)
  | 0 => fun i h => absurd h (Nat.not_lt_zero _)
  | k + 1 => fun i hi => by
    rw [ptrLeft]
    split_ifs with hk
    · by_cases hik : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext hik
        subst this
        exact MU.comm_ptr _ _
      · refine (siteMU i).comm_ptr_of_comm (siteMU ⟨k, hk⟩)
          (siteMU_commutes fun e => hik (congrArg Fin.val e)) (ptrLeft_comm O k i (by omega))
    · exact ptrLeft_comm O k i (by omega)

lemma ptr_spanPart (O : Matrix (Cfg d r) (Cfg d r) ℂ) (k : ℕ) (hk : k < r) :
    (siteMU ⟨k, hk⟩).ptr (spanPart O k) = 0 := by
  rw [spanPart, ptrLeft_succ O k hk, MU.ptr_sub, MU.ptr_ptr, sub_self]

lemma spanPart_comm (O : Matrix (Cfg d r) (Cfg d r) ℂ) (k : ℕ) (i : Fin r) (hi : i.val < k) :
    (siteMU i).Comm (spanPart O k) :=
  MU.comm_sub _ (ptrLeft_comm O k i hi) (ptrLeft_comm O (k + 1) i (by omega))

lemma sum_spanPart (O : Matrix (Cfg d r) (Cfg d r) ℂ) (K : ℕ) :
    ∑ k ∈ range K, spanPart O k = O - ptrLeft O K := by
  unfold spanPart
  rw [Finset.sum_range_sub']
  rfl

lemma spanPart_orth (O : Matrix (Cfg d r) (Cfg d r) ℂ) {k l : ℕ} (hk : k < r) (hkl : k < l) :
    trace ((spanPart O k)ᴴ * spanPart O l) = 0 := by
  have h1 := (siteMU ⟨k, hk⟩).ptr_of_comm (spanPart_comm O l ⟨k, hk⟩ hkl)
  rw [← h1, MU.trace_conjTranspose_ptr _ (siteMU_star _), ptr_spanPart, conjTranspose_zero,
    Matrix.zero_mul, trace_zero]

lemma hn_sq_sum_spanPart (O : Matrix (Cfg d r) (Cfg d r) ℂ) (K : ℕ) (hK : K ≤ r) :
    hn (∑ k ∈ range K, spanPart O k) ^ 2 = ∑ k ∈ range K, hn (spanPart O k) ^ 2 := by
  have horth : ∀ k ∈ range K, ∀ l ∈ range K, k ≠ l →
      trace ((spanPart O k)ᴴ * spanPart O l) = 0 := by
    intro k hk l hl hkl
    rw [Finset.mem_range] at hk hl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact spanPart_orth O (by omega) h
    · have := spanPart_orth O (k := l) (l := k) (by omega) h
      have h2 := congrArg star this
      rw [star_zero, ← Matrix.trace_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose] at h2
      exact h2
  rw [hn_sq, conjTranspose_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.mul_sum, trace_sum, Finset.sum_eq_single k (fun l hl hlk => horth k hk l hl
    (Ne.symm hlk)) (fun h => absurd hk h), hn_sq]

/-- `Σ_k ‖O_k‖ ≤ √R ‖O‖` for `O` without one-site part (Cauchy–Schwarz). -/
lemma sum_hn_spanPart_le {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO1 : ptrLeft O R = 0) :
    ∑ k ∈ range R, hn (spanPart O k) ≤ Real.sqrt R * hn O := by
  have hsum : ∑ k ∈ range R, spanPart O k = O := by rw [sum_spanPart, hO1, sub_zero]
  have hsq := hn_sq_sum_spanPart O R (by omega)
  rw [hsum] at hsq
  have hcs := sq_sum_le_card_mul_sum_sq (s := range R) (f := fun k => hn (spanPart O k))
  rw [Finset.card_range, ← hsq] at hcs
  have h0 : 0 ≤ ∑ k ∈ range R, hn (spanPart O k) :=
    Finset.sum_nonneg fun k _ => hn_nonneg _
  calc ∑ k ∈ range R, hn (spanPart O k)
      = Real.sqrt ((∑ k ∈ range R, hn (spanPart O k)) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (R * hn O ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt R * hn O := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hn_nonneg _)]

end Span

/-! ### The functional `Λ_O` -/

section Lam

variable {s n : ℕ}

/-- `𝐕_{k+j-1} ⋯ 𝐕_k`. -/
def Useg {r : ℕ} (k : ℕ) : ℕ → MR d s n r
  | 0 => 1
  | j + 1 => Vn (d := d) (s := s) (k + j) * Useg k j

lemma Uk_add {r : ℕ} (k j : ℕ) :
    Uk (d := d) (s := s) (n := n) (r := r) (k + j) = Useg k j * Uk k := by
  induction j with
  | zero => simp [Useg]
  | succ j ih =>
    rw [← add_assoc]
    show Vn (d := d) (s := s) (k + j) * Uk (k + j) = Vn (k + j) * Useg k j * Uk k
    rw [ih, Matrix.mul_assoc]

lemma Vn_unitary {r : ℕ} (j : ℕ) : (Vn (d := d) (s := s) (n := n) (r := r) j)ᴴ * Vn j = 1 := by
  unfold Vn
  split_ifs
  · exact (Vj_unitary _).1
  · simp

lemma Useg_unitary {r : ℕ} (k j : ℕ) :
    (Useg (d := d) (s := s) (n := n) (r := r) k j)ᴴ * Useg k j = 1 := by
  induction j with
  | zero => simp [Useg]
  | succ j ih =>
    rw [Useg, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Vn _), Vn_unitary,
      Matrix.one_mul, ih]

lemma Ub_comm_Useg {r : ℕ} (i : Fin r) (k j : ℕ) (hik : i.val < k) :
    (Ub (d := d) (s := s) (n := n) i).Comm (Useg (d := d) (s := s) (n := n) (r := r) k j) := by
  induction j with
  | zero => exact MU.comm_one _
  | succ j ih =>
    rw [Useg]
    refine MU.comm_mul _ ?_ ih
    unfold Vn
    split_ifs with h
    · exact Ub_comm_Vj fun e => by have := congrArg Fin.val e; simp at this; omega
    · exact MU.comm_one _

lemma Uk_comm_siteHom {r : ℕ} (k : ℕ) {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : ∀ i : Fin r, i.val < k → (siteMU i).Comm Y) :
    Commute (Uk (d := d) (s := s) (n := n) (r := r) k) (siteHom (Reg d s n) (Cfg d r) Y) := by
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih =>
    show Commute (Vn k * Uk k) _
    refine Commute.mul_left ?_ (ih fun i hi => hY i (by omega))
    unfold Vn
    split_ifs with hk
    · rw [Vj_eq_sEmb]; exact comm_sEmb_siteHom _ (hY ⟨k, hk⟩ (by simp)) _
    · exact Commute.one_left _

lemma norm_trace_le {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    ‖trace (Aᴴ * B)‖ ≤ hn A * hn B := by
  rw [← inner_hsEquiv]; exact norm_inner_le_norm _ _

lemma hn_sEmb {r : ℕ} (j : Fin r) (Z : Mt d s n) :
    hn (sEmb j Z) = Real.sqrt ((d : ℝ) ^ (r - 1)) * hn Z := by
  have h : hn (sEmb j Z) ^ 2 = (d : ℝ) ^ (r - 1) * hn Z ^ 2 := by
    rw [hn_sq, hn_sq, conjTranspose_sEmb, ← map_mul, trace_sEmb]
    have : ((d : ℂ) ^ (r - 1)) = (((d : ℝ) ^ (r - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [← Real.sqrt_sq (hn_nonneg (sEmb j Z)), h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (hn_nonneg _)]

lemma hn_siteHom' {r : ℕ} (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    hn (siteHom (Reg d s n) (Cfg d r) Y) = Real.sqrt (Fintype.card (Reg d s n)) * hn Y := by
  rw [← Real.sqrt_sq (hn_nonneg (siteHom (Reg d s n) (Cfg d r) Y)), hn_sq_siteHom,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hn_nonneg _)]

lemma alpha_nonneg' (d s n : ℕ) : 0 ≤ Kpz.alpha d s n := by
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp [Kpz.alpha, Kpz.ps]
  · exact Kpz.alpha_nonneg d s n h

/-- One exact-span piece (proof of lem:column): `|Λ_P(Z)| ≤ √α_n ‖1⊗P‖ √(d^R) ‖Z‖` when the leftmost
occupied site of `P` is `k < R`. -/
lemma lam_piece (hd : 2 ≤ d) {R : ℕ} (k : ℕ) (hk : k < R)
    (P : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hPk : (siteMU (⟨k, by omega⟩ : Fin (R + 1))).ptr P = 0)
    (hPc : ∀ i : Fin (R + 1), i.val < k → (siteMU i).Comm P) (Z : Mt d s n) :
    ‖LamO (s := s) (n := n) P Z‖
      ≤ Real.sqrt (Kpz.alpha d s n) * hn (siteHom (Reg d s n) (Cfg d (R + 1)) P)
        * (Real.sqrt ((d : ℝ) ^ R) * hn Z) := by
  set kk : Fin (R + 1) := ⟨k, by omega⟩ with hkk
  set S := siteHom (Reg d s n) (Cfg d (R + 1)) P with hS
  set M := sEmb (s := s) (n := n) (Fin.last R) Z with hM
  set V := Vj (d := d) (s := s) (n := n) kk with hV
  set Q := Useg (d := d) (s := s) (n := n) (r := R + 1) (k + 1) (R - (k + 1)) with hQ
  set U := Uk (d := d) (s := s) (n := n) (r := R + 1) k with hU
  have hUk : Uk (d := d) (s := s) (n := n) (r := R + 1) R = Q * (V * U) := by
    rw [hQ, hV, hU, ← Uk_succ k (by omega), ← Uk_add]
    rw [show k + 1 + (R - (k + 1)) = R by omega]
  set N := Qᴴ * M * Q with hN
  have hQu : Qᴴ * Q = 1 := Useg_unitary _ _
  have hQu' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQu
  have hUu : Uᴴ * U = 1 := Uk_unitary _
  have hUu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUu
  have hSU : Commute U S := Uk_comm_siteHom k hPc
  have hSU' : Sᴴ * Uᴴ = Uᴴ * Sᴴ := by rw [← conjTranspose_mul, ← conjTranspose_mul, hSU.eq]
  -- step 1: drop the sites left of `k` and move the gate at `k` onto `S`
  have e1 : LamO (s := s) (n := n) P Z = trace ((V * S * Vᴴ)ᴴ * N) := by
    unfold LamO
    rw [← hS, ← hM, hUk]
    calc trace (Sᴴ * (Q * (V * U))ᴴ * M * (Q * (V * U)))
        = trace (Uᴴ * (Sᴴ * (Vᴴ * N * V)) * U) := by
          rw [conjTranspose_mul, conjTranspose_mul, hN]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Sᴴ Uᴴ, hSU', Matrix.mul_assoc]
      _ = trace (Sᴴ * (Vᴴ * N * V)) := by
          rw [Matrix.trace_mul_cycle, hUu', Matrix.one_mul]
      _ = trace ((V * S * Vᴴ)ᴴ * N) := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc]
  -- step 2: `N` acts trivially on site `k`
  have hkl : kk ≠ Fin.last R := fun e => by
    have h : k = R := congrArg Fin.val e
    omega
  have hNc : (Ub (s := s) (n := n) kk).Comm N :=
    MU.comm_mul _ (MU.comm_mul _ (comm_conjTranspose_of (Ub_Star _)
      (Ub_comm_Useg kk _ _ (by simp [hkk]))) (sEmb_comm hkl Z)) (Ub_comm_Useg kk _ _ (by simp [hkk]))
  have e2 : trace ((V * S * Vᴴ)ᴴ * N)
      = trace (((Ub (s := s) (n := n) kk).ptr (V * S * Vᴴ))ᴴ * N) := by
    conv_lhs => rw [← (Ub (s := s) (n := n) kk).ptr_of_comm hNc]
    rw [MU.trace_conjTranspose_ptr _ (Ub_Star _)]
  -- step 3: the norms
  have hsp := spect (s := s) (n := n) hd kk P hPk
  have hpn : hn ((Ub (s := s) (n := n) kk).ptr (V * S * Vᴴ))
      = Real.sqrt (Kpz.alpha d s n) * hn S := by
    rw [← Real.sqrt_sq (hn_nonneg ((Ub (s := s) (n := n) kk).ptr (V * S * Vᴴ))), hV, hS, hsp,
      Real.sqrt_mul (alpha_nonneg' d s n), Real.sqrt_sq (hn_nonneg _)]
  have hNn : hn N = Real.sqrt ((d : ℝ) ^ R) * hn Z := by
    rw [hN, hn_mul_unitary_right hQu', hn_mul_unitary_left hQu', hM, hn_sEmb]
    simp
  rw [e1, e2]
  calc ‖trace (((Ub (s := s) (n := n) kk).ptr (V * S * Vᴴ))ᴴ * N)‖
      ≤ hn ((Ub (s := s) (n := n) kk).ptr (V * S * Vᴴ)) * hn N := norm_trace_le _ _
    _ = _ := by rw [hpn, hNn]

lemma LamO_sum {R : ℕ} {ι : Type*} (t : Finset ι)
    (P : ι → Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (Z : Mt d s n) :
    LamO (s := s) (n := n) (∑ i ∈ t, P i) Z = ∑ i ∈ t, LamO (s := s) (n := n) (P i) Z := by
  unfold LamO
  rw [map_sum, conjTranspose_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, trace_sum]

/-- **The bound on `w`** (proof of lem:column): for `O` on the sites `0, …, R` without one-site part,
`|Λ_O(Z)| ≤ √α_n √|Reg| √(d^R) √R ‖O‖ ‖Z‖` (Hilbert–Schmidt norms). -/
theorem lam_bound (hd : 2 ≤ d) {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO1 : ptrLeft O R = 0) (Z : Mt d s n) :
    ‖LamO (s := s) (n := n) O Z‖
      ≤ Real.sqrt (Kpz.alpha d s n) * Real.sqrt (Fintype.card (Reg d s n))
        * Real.sqrt ((d : ℝ) ^ R) * Real.sqrt R * hn O * hn Z := by
  have hsum : ∑ k ∈ range R, spanPart O k = O := by rw [sum_spanPart, hO1, sub_zero]
  conv_lhs => rw [← hsum]
  rw [LamO_sum]
  have hb : ∀ k ∈ range R, ‖LamO (s := s) (n := n) (spanPart O k) Z‖
      ≤ (Real.sqrt (Kpz.alpha d s n) * Real.sqrt (Fintype.card (Reg d s n))
        * Real.sqrt ((d : ℝ) ^ R) * hn Z) * hn (spanPart O k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := lam_piece (s := s) (n := n) hd k hk (spanPart O k) (ptr_spanPart O k (by omega))
      (fun i hi => spanPart_comm O k i hi) Z
    rw [hn_siteHom'] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  calc ‖∑ k ∈ range R, LamO (s := s) (n := n) (spanPart O k) Z‖
      ≤ ∑ k ∈ range R, ‖LamO (s := s) (n := n) (spanPart O k) Z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range R, (Real.sqrt (Kpz.alpha d s n) * Real.sqrt (Fintype.card (Reg d s n))
        * Real.sqrt ((d : ℝ) ^ R) * hn Z) * hn (spanPart O k) := Finset.sum_le_sum hb
    _ = (Real.sqrt (Kpz.alpha d s n) * Real.sqrt (Fintype.card (Reg d s n))
        * Real.sqrt ((d : ℝ) ^ R) * hn Z) * ∑ k ∈ range R, hn (spanPart O k) := by
          rw [Finset.mul_sum]
    _ ≤ (Real.sqrt (Kpz.alpha d s n) * Real.sqrt (Fintype.card (Reg d s n))
        * Real.sqrt ((d : ℝ) ^ R) * hn Z) * (Real.sqrt R * hn O) :=
          mul_le_mul_of_nonneg_left (sum_hn_spanPart_le O hO1)
            (mul_nonneg (by positivity) (hn_nonneg _))
    _ = _ := by ring

end Lam

/-! ### Transport to a Hilbert space and the main theorem -/

section Main

variable {s n : ℕ}

/-- `End(𝐀 ⊗ ℂ^d)` with the (unnormalized) Hilbert–Schmidt inner product. -/
abbrev EH (d s n : ℕ) [NeZero d] : Type := EuclideanSpace ℂ (BigF d s n × BigF d s n)

/-- A linear map of `End(𝐀 ⊗ ℂ^d)` as a continuous linear map of `EH`. -/
def toCL (f : Mt d s n →ₗ[ℂ] Mt d s n) : EH d s n →L[ℂ] EH d s n :=
  LinearMap.toContinuousLinearMap
    ((hsEquiv.toLinearMap.comp f).comp (hsEquiv (m := BigF d s n)).symm.toLinearMap)

lemma toCL_apply (f : Mt d s n →ₗ[ℂ] Mt d s n) (M : Mt d s n) :
    toCL f (hsEquiv M) = hsEquiv (f M) := by
  simp [toCL]

/-- `Φ` as a linear map. -/
def Phi1L : Mt d s n →ₗ[ℂ] Mt d s n where
  toFun := Phi1
  map_add' x y := by simp only [Phi1, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp only [Phi1, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- `Λ_O` as a linear functional. -/
def LamL {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) : Mt d s n →ₗ[ℂ] ℂ where
  toFun := LamO O
  map_add' x y := by simp only [LamO, map_add, Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' c x := by
    simp only [LamO, map_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      RingHom.id_apply]

/-- `Λ_O` as a continuous functional on `EH`. -/
def LamCL {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) : EH d s n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LamL O).comp (hsEquiv (m := BigF d s n)).symm.toLinearMap)

lemma LamCL_apply {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (M : Mt d s n) :
    LamCL O (hsEquiv M) = LamO O M := by
  simp [LamCL, LamL]
  rfl

lemma Vst_unitary : (Vst d s n)ᴴ * Vst d s n = 1 ∧ Vst d s n * (Vst d s n)ᴴ = 1 := by
  unfold Vst
  exact prod_unitary (fun k => (Rr_unitary k).1) (fun k => (Rr_unitary k).2) _

lemma hn_Phi1 (M : Mt d s n) : hn (Phi1 M) = hn M := by
  rw [Phi1, hn_mul_unitary_right Vst_unitary.2, hn_mul_unitary_left Vst_unitary.2]

/-- The coefficient `a_m = ⟨O, 𝒯_{I_m}^n S^m x⟩` of lem:column for `m ≥ 0` (normalized trace on
`Alg_{I_m}`): `O` sits on the Lean sites `0, …, R` (manuscript `[-R₀+1, 0]`, `R₀ = R + 1`), the
interval `I_m` is the Lean sites `0, …, R + m + 1` (manuscript `[-R₀+1, m+1]`), `O` is extended by
the identity (`padR`), and the current sits on the bond `{R+m, R+m+1}` (manuscript `{m, m+1}`). -/
def colCoef (s n R : ℕ) (q : Matrix (Fin d) (Fin d) ℂ)
    (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (m : ℕ) : ℂ :=
  ((d : ℂ) ^ (R + 1 + (m + 1)))⁻¹ * trace ((padR (m + 1) O)ᴴ * (Tc (s := s) univ)^[n]
      (xcur q (⟨R + m, by omega⟩ : Fin (R + 1 + (m + 1))) ⟨R + m + 1, by omega⟩))

/-- **The colligation representation** `a_m = ⟨w, C A^{m-1} B v⟩` (proof of lem:column), `m ≥ 1`, with the
normalizations of `Λ_O` and `v`. -/
theorem colCoef_eq (s n R : ℕ) (q : Matrix (Fin d) (Fin d) ℂ)
    (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (hO : (siteMU (Fin.last R)).ptr O = 0)
    (m : ℕ) :
    colCoef s n R q O (m + 1) = ((d : ℂ) ^ (R + 1) * Fintype.card (Reg d s n))⁻¹
      * LamO (s := s) (n := n) O (Cop (Aop^[m + 1] (vcur s n q))) := by
  have hyy : (⟨R + (m + 1), by omega⟩ : Fin (R + 1 + (m + 1 + 1)))
      ≠ ⟨R + (m + 1) + 1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp at this
  have hR : (Fintype.card (Reg d s n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h1 := row_powers (d := d) (s := s) (n := n) (padR (m + 1 + 1) O)
    (xcur q (⟨R + (m + 1), by omega⟩ : Fin (R + 1 + (m + 1 + 1))) ⟨R + (m + 1) + 1, by omega⟩)
  have h2 := pairing_eq (d := d) (s := s) (n := n) R (m + 1) (by omega) O hO
    (fun t => tl (xa q t)) (fun t => tl (xb q t))
  beta_reduce at h2
  rw [← xcur_tl q hyy] at h2
  rw [h2, show vOf (s := s) (n := n) (fun t => tl (xa q t)) (fun t => tl (xb q t)) = vcur s n q
    from rfl] at h1
  have e : trace ((padR (m + 1 + 1) O)ᴴ * (Tc (s := s) univ)^[n]
      (xcur q (⟨R + (m + 1), by omega⟩ : Fin (R + 1 + (m + 1 + 1))) ⟨R + (m + 1) + 1, by omega⟩))
      = (Fintype.card (Reg d s n) : ℂ)⁻¹ * ((d : ℂ) ^ (m + 1 + 1)
        * LamO (s := s) (n := n) O (Cop (Aop^[m + 1] (vcur s n q)))) := by
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]
  unfold colCoef
  rw [e, pow_add]
  generalize (Fintype.card (Reg d s n) : ℂ) = C at hR ⊢
  have hdm : (d : ℂ) ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hd'
  field_simp <;> ring

/-- **lem:column, finite-volume core**. Let `d ≥ 2`, `q` traceless Hermitian
nonzero, `O` an operator on the sites `0, …, R` (manuscript `[-R₀+1, 0]`, `R₀ = R + 1`) whose
letter at the last site is traceless (`hO`) and with no one-site part (`hO1`: the partial trace of
`O` over the sites `0, …, R-1` vanishes). Then for `|ζ| < 1` the series `Σ_{m ≥ 1} a_m ζ^m` of the
coefficients `a_m = colCoef … m` converges and its sum `g(ζ)` satisfies
`|g(ζ)| ≤ 2 √(2R) α_n nrm(O)` (`≤ 2√(2R₀) α_n nrm(O)`, the manuscript's bound). -/
theorem column (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) (s n R : ℕ) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr O = 0) (hO1 : ptrLeft O R = 0) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => colCoef s n R q O (m + 1) * ζ ^ (m + 1)) g ∧
      ‖g‖ ≤ 2 * Real.sqrt (2 * R) * Kpz.alpha d s n * nrmA O := by
  set Φ : EH d s n →L[ℂ] EH d s n := toCL Phi1L with hΦdef
  set P : EH d s n →L[ℂ] EH d s n := toCL (Us (d := d) (s := s) (n := n)).ptrL with hPdef
  set Λ : EH d s n →L[ℂ] ℂ := LamCL (s := s) (n := n) O with hΛdef
  set K : ℝ := Real.sqrt (Kpz.alpha d s n) * Real.sqrt (Fintype.card (Reg d s n))
        * Real.sqrt ((d : ℝ) ^ R) * Real.sqrt R * hn O with hKdef
  set v : EH d s n := hsEquiv (vcur s n q) with hvdef
  have hΦ : ∀ x, ‖Φ x‖ = ‖x‖ := by
    intro x
    obtain ⟨M, rfl⟩ := hsEquiv.surjective x
    rw [hΦdef, toCL_apply]
    exact hn_Phi1 M
  have hPP : ∀ x, P (P x) = P x := by
    intro x
    obtain ⟨M, rfl⟩ := hsEquiv.surjective x
    rw [hPdef, toCL_apply, toCL_apply, MU.ptrL_apply, MU.ptrL_apply, MU.ptr_ptr]
  have hPs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
    intro x y
    obtain ⟨M, rfl⟩ := hsEquiv.surjective x
    obtain ⟨N, rfl⟩ := hsEquiv.surjective y
    rw [hPdef, toCL_apply, toCL_apply, inner_hsEquiv, inner_hsEquiv, MU.ptrL_apply,
      MU.ptrL_apply]
    exact (MU.trace_conjTranspose_ptr _ Us_Star M N).symm
  have hK : 0 ≤ K := mul_nonneg (by positivity) (hn_nonneg _)
  have hΛ : ∀ z, ‖Λ z‖ ≤ K * ‖z‖ := by
    intro z
    obtain ⟨M, rfl⟩ := hsEquiv.surjective z
    rw [hΛdef, LamCL_apply]
    exact lam_bound hd O hO1 M
  have hv : P v = 0 := by
    rw [hPdef, hvdef, toCL_apply, MU.ptrL_apply, ptr_vcur, map_zero]
  obtain ⟨g, hg, hgb⟩ := colligation Φ P hΦ hPP hPs Λ hK hΛ v hv hζ
  have hiter : ∀ k, (P ∘L Φ)^[k] v = hsEquiv (Aop^[k] (vcur s n q)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        ContinuousLinearMap.comp_apply, hΦdef, hPdef, toCL_apply, toCL_apply]
      rfl
  set c : ℂ := ((d : ℂ) ^ (R + 1) * Fintype.card (Reg d s n))⁻¹ with hc
  refine ⟨c * g, ?_, ?_⟩
  · refine (hg.mul_left c).congr_fun fun m => ?_
    rw [colCoef_eq s n R q O hO m, hiter, hΦdef, hPdef, toCL_apply, toCL_apply, MU.ptrL_apply,
      ← map_sub, hΛdef, LamCL_apply]
    change _ = c * (ζ ^ (m + 1) * LamO O (Cop (Aop^[m + 1] (vcur s n q))))
    ring
  · have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hRg : (0 : ℝ) < Fintype.card (Reg d s n) := by exact_mod_cast Fintype.card_pos
    have hcn : ‖c‖ = ((d : ℝ) ^ (R + 1) * Fintype.card (Reg d s n))⁻¹ := by
      rw [hc, show ((d : ℂ) ^ (R + 1) * Fintype.card (Reg d s n))⁻¹
          = ((((d : ℝ) ^ (R + 1) * Fintype.card (Reg d s n))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hvn : ‖v‖ = Real.sqrt 2 * Real.sqrt (Kpz.alpha d s n)
        * Real.sqrt (Fintype.card (Reg d s n)) * Real.sqrt d := by
      have h := hn_vcur_sq (s := s) (n := n) hd hqH hq0 hqt
      rw [hvdef]
      change hn (vcur s n q) = _
      rw [← Real.sqrt_sq (hn_nonneg (vcur s n q)), h,
        Real.sqrt_mul (by have := alpha_nonneg' d s n; positivity),
        Real.sqrt_mul (by have := alpha_nonneg' d s n; positivity),
        Real.sqrt_mul (by norm_num)]
    have hnO : nrmA O = hn O / (Real.sqrt ((d : ℝ) ^ R) * Real.sqrt d) := by
      rw [nrmA_eq, pow_succ, Real.sqrt_mul (by positivity)]
    have hα := Real.sq_sqrt (alpha_nonneg' d s n)
    have hRr := Real.sq_sqrt (le_of_lt hRg)
    have hdR := Real.sq_sqrt (le_of_lt (pow_pos hd0 R))
    have hdd := Real.sq_sqrt (le_of_lt hd0)
    have h2R : Real.sqrt (2 * R) = Real.sqrt 2 * Real.sqrt R :=
      Real.sqrt_mul (by norm_num) _
    have hpos1 : 0 < Real.sqrt ((d : ℝ) ^ R) := Real.sqrt_pos.mpr (pow_pos hd0 R)
    have hpos2 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
    have hpos3 : 0 < Real.sqrt (Fintype.card (Reg d s n)) := Real.sqrt_pos.mpr hRg
    calc ‖c * g‖ = ‖c‖ * ‖g‖ := norm_mul _ _
      _ ≤ ‖c‖ * (2 * K * ‖v‖) := mul_le_mul_of_nonneg_left hgb (norm_nonneg _)
      _ = 2 * Real.sqrt (2 * R) * Kpz.alpha d s n * nrmA O := by
        rw [hcn, hvn, hnO, h2R, hKdef, pow_succ]
        generalize Real.sqrt (Kpz.alpha d s n) = A at hα ⊢
        generalize Real.sqrt (Fintype.card (Reg d s n) : ℝ) = G at hRr hpos3 ⊢
        generalize Real.sqrt ((d : ℝ) ^ R) = E at hdR hpos1 ⊢
        generalize Real.sqrt (d : ℝ) = F at hdd hpos2 ⊢
        rw [← hα, ← hRr, ← hdR, ← hdd]
        have h1 := hpos1.ne'
        have h2 := hpos2.ne'
        have h3 := hpos3.ne'
        field_simp <;> ring

end Main

end Kpz.CurrentBound
