import Kpz.Rows.RowK
import Kpz.Rows.SwapCharge
import Kpz.Fibre.Overlap
import Kpz.Fibre.Plancherel

/-!
# The row of a gate on the charge (lem:charge-row)

lem:charge-row for the row `T` of an arbitrary unitary gate `R` on
`Aux ⊗ ℂ^d` that has the two one-site properties used in its proof (`ChargeGate`):

* `R` commutes with `Q ⊗ 1 + 1 ⊗ q` for an auxiliary charge `Q` (lem:lf-onesite (iv) for a Lax
  family);
* `τ_site(R^*(Q ⊗ 1)R) = λ Q` (lem:lf-onesite (i); `λ = 1 - κ/W` for `R_s(u)`).

The vectors `b_n` are defined by their coefficients
`⟨f_{w'}, b_n⟩ = (τ_A ⊗ τ)(f_{w'}^* U_{[m,n]}^*(Q ⊗ 1)U_{[m,n]})`, `m` left of the support of
`w'` (computed with the transfer-matrix chain `G.chn` started at `Q`).

* `G.bn Q n ∈ ℋ_{(-∞,n]}` (`bn_mem`), `‖b_n‖ ≤ ‖Q‖_A` (`norm_bn_le`); the defining formula
  `inner_emb_bn`.
* `Trow_qv`: **lem:charge-row (i)**, `T q_n = q_n + b_{n-1} - b_n`.
* `inner_qv_bn`: **lem:charge-row (ii)**, `⟨q_0, b_n⟩ = λ^n A_1` for `n ≥ 0` and `0` for `n < 0`,
  with the one-site constant `A_1 = d^{-1} Tr(q^* 𝒯_b(Q))` (`tauA_Phi_eq`: `A_1 = τ_A Φ(Q; 1, q^*)`).
* `inner_jv_bn`: **lem:charge-row (iii)**, `⟨j_0, b_n⟩ = λ^{n-1} g` for `n ≥ 1` and `0` for
  `n ≤ 0`, with the two-site constant `g = d^{-2} Tr(j^* 𝒯_b(Q))`.
* `hasSum_overlap_fib`: the series of the field `overlap` (proof of thm:floor):
  `⟨x_k, T(k) e_k⟩ = Σ_m e^{-ikm} χ^{-1}(o_{m-1} - o_m)` with `o_n = ⟨j_0, b_n⟩`, at every `k`.
* `hasSum_inner_ek_fib`: the series `⟨e_k, T(k) e_k⟩ = Σ_m e^{-ikm} ⟨e, T 𝖲^m e⟩` of the proof of
  prop:window.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Filter Topology Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.Setting

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]
variable (G : Gate α d)

/-- The two one-site properties of a gate used in lem:charge-row: `R` commutes with
`Q ⊗ 1 + 1 ⊗ q`, and `τ_site(R^*(Q ⊗ 1)R) = λ Q`. -/
structure ChargeGate (Q : Matrix α α ℂ) (q : Matrix (Fin d) (Fin d) ℂ) (lam : ℂ) : Prop where
  comm : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)
  contract : ptrS (G.Rᴴ * auxHom α (Fin d) Q * G.R) = lam • Q

variable {G} {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ}

/-! ### `τ_A` and chains -/

lemma tauG_smul (c : ℂ) (M : Matrix α α ℂ) : tauA (c • M) = c * tauA M := by
  unfold tauA; rw [trace_smul, smul_eq_mul]; ring

lemma tauG_add (M M' : Matrix α α ℂ) : tauA (M + M') = tauA M + tauA M' := by
  unfold tauA; rw [trace_add]; ring

lemma tauG_sub (M M' : Matrix α α ℂ) : tauA (M - M') = tauA M - tauA M' := by
  unfold tauA; rw [trace_sub]; ring

lemma tauG_one [Nonempty α] : tauA (1 : Matrix α α ℂ) = 1 := by
  unfold tauA; rw [trace_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

variable (G)

/-! ### The one-site identities -/

/-- `Φ(Q; 1, 1) = λ Q` (lem:lf-onesite (i)). -/
lemma Phi_Q (hC : G.ChargeGate Q q lam) : G.Phi Q 1 1 = lam • Q := by
  unfold Phi
  rw [map_one, Matrix.one_mul, Matrix.mul_one, ← hC.contract]

/-- `R^*(1 ⊗ q)R = Q ⊗ 1 + 1 ⊗ q - R^*(Q ⊗ 1)R` (proof of lem:charge-row (i)), traced against an
output letter `Y_o`. -/
lemma Phi_one_q_of_comm
    (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (Yo : Matrix (Fin d) (Fin d) ℂ) :
    G.Phi 1 q Yo = ((d : ℂ)⁻¹ * trace (Yo * q)) • 1 + ((d : ℂ)⁻¹ * trace Yo) • Q
      - G.Phi Q 1 Yo := by
  have key : G.Rᴴ * siteHom α (Fin d) q * G.R
      = auxHom α (Fin d) Q + siteHom α (Fin d) q - G.Rᴴ * auxHom α (Fin d) Q * G.R := by
    have h1 : G.Rᴴ * (auxHom α (Fin d) Q + siteHom α (Fin d) q) * G.R
        = auxHom α (Fin d) Q + siteHom α (Fin d) q := by
      rw [Matrix.mul_assoc, ← hC.eq, ← Matrix.mul_assoc, G.unit_left, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul] at h1
    rw [← h1]; abel
  have hL : G.Phi 1 q Yo
      = ptrS (siteHom α (Fin d) Yo * (G.Rᴴ * siteHom α (Fin d) q * G.R)) := by
    unfold Phi; rw [map_one, Matrix.one_mul]
  have hR' : G.Phi Q 1 Yo
      = ptrS (siteHom α (Fin d) Yo * (G.Rᴴ * auxHom α (Fin d) Q * G.R)) := by
    unfold Phi; rw [map_one, Matrix.mul_one]
  rw [hL, hR', key, Matrix.mul_sub, Matrix.mul_add, ptrS_sub, ptrS_add, ptrS_site_aux, ← map_mul,
    ptrS_siteHom, Fintype.card_fin]
  abel

lemma Phi_one_q (hC : G.ChargeGate Q q lam) (Yo : Matrix (Fin d) (Fin d) ℂ) :
    G.Phi 1 q Yo = ((d : ℂ)⁻¹ * trace (Yo * q)) • 1 + ((d : ℂ)⁻¹ * trace Yo) • Q
      - G.Phi Q 1 Yo := G.Phi_one_q_of_comm hC.comm Yo

/-- The one-site channel `M ↦ Φ(M; 1, 1) = τ_site(R^*(M ⊗ 1)R)`. -/
def channel (M : Matrix α α ℂ) : Matrix α α ℂ := G.Phi M 1 1

lemma channel_smul (x : ℂ) (M : Matrix α α ℂ) : G.channel (x • M) = x • G.channel M :=
  G.Phi_smul x M 1 1

/-- A site with trivial letters applies the one-site channel (proof of lem:charge-row (ii)). -/
lemma chn_channel {Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ} (a : ℤ) :
    ∀ (k : ℕ) (M : Matrix α α ℂ), (∀ j : ℕ, j < k → Ai (a + j) = 1) →
      (∀ j : ℕ, j < k → Ao (a + j) = 1) → G.chn Ai Ao a k M = G.channel^[k] M
  | 0, _, _, _ => rfl
  | k + 1, M, hi, ho => by
    show G.chn Ai Ao a k (G.Phi M (Ai (a + k)) (Ao (a + k))) = _
    rw [hi k (by omega), ho k (by omega), chn_channel a k _ (fun j hj => hi j (by omega))
      (fun j hj => ho j (by omega)), Function.iterate_succ_apply]
    rfl

/-- The iterated channel multiplies `Q` by powers of `λ`. -/
lemma channel_iterate (hC : G.ChargeGate Q q lam) : ∀ k : ℕ, G.channel^[k] Q = lam ^ k • Q
  | 0 => by rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | k + 1 => by
    rw [Function.iterate_succ_apply', channel_iterate hC k, channel_smul, pow_succ, ← smul_smul]
    exact congrArg _ (G.Phi_Q hC)

/-! ### The vectors `b_n` -/

variable [Nonempty α]

/-- `⟨f_{w'}, b_n⟩` computed on the interval `[n+1-k, n]`. -/
def bnk (Q : Matrix α α ℂ) (n : ℤ) (w' : Word d) (k : ℕ) : ℂ :=
  tauA (G.chn (fun _ => 1) (lout w') (n + 1 - k) k Q)

lemma bnk_succ {n : ℤ} {w' : Word d} {k : ℕ} (hw : SuppIn (Set.Ici (n + 1 - k)) w') :
    G.bnk Q n w' (k + 1) = G.bnk Q n w' k := by
  unfold bnk
  have e : n + 1 - ((k + 1 : ℕ) : ℤ) = (n + 1 - k) - 1 := by push_cast; ring
  rw [e]
  exact G.tauA_chn_ext_left _ _ (n + 1 - k) k Q rfl
    (lout_of_eq_zero (apply_eq_zero_of_suppIn hw (by simp only [Set.mem_Ici]; omega)))

lemma bnk_add {n : ℤ} {w' : Word d} {k : ℕ} (hw : SuppIn (Set.Ici (n + 1 - k)) w') :
    ∀ m : ℕ, G.bnk Q n w' (k + m) = G.bnk Q n w' k
  | 0 => rfl
  | m + 1 => by
    have hs : SuppIn (Set.Ici (n + 1 - ((k + m : ℕ) : ℤ))) w' :=
      hw.mono fun x hx => by simp only [Set.mem_Ici] at hx ⊢; push_cast; omega
    rw [← add_assoc, G.bnk_succ hs, bnk_add hw m]

open Classical in
/-- The coefficient `⟨f_{w'}, b_n⟩` (lem:charge-row), `0` if `w'` has a letter right of `n`. -/
def bnc (Q : Matrix α α ℂ) (n : ℤ) (w' : Word d) : ℂ :=
  if SuppIn (Set.Iic n) w' then G.bnk Q n w' (Kpz.Setting.bd w' + n.natAbs + 1) else 0

/-- Independence of the left end `m` (lem:charge-row, "well defined"). -/
lemma bnc_eq {n : ℤ} {w' : Word d} {k : ℕ} (hn : SuppIn (Set.Iic n) w')
    (hk : SuppIn (Set.Ici (n + 1 - k)) w') : G.bnc Q n w' = G.bnk Q n w' k := by
  have hK : SuppIn (Set.Ici (n + 1 - ((Kpz.Setting.bd w' + n.natAbs + 1 : ℕ) : ℤ))) w' := by
    intro x hx
    have := natAbs_le_bd (Finset.mem_coe.1 hx)
    simp only [Set.mem_Ici]; omega
  unfold bnc; rw [if_pos hn]
  rcases le_total k (Kpz.Setting.bd w' + n.natAbs + 1) with h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h; rw [hm, G.bnk_add hk m]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h; rw [hm, G.bnk_add hK m]

lemma bnk_eq_cf {n a : ℤ} {r : ℕ} {w' : Word d} (hw : SuppIn (Iv a r) w') (hc : a + r - 1 = n) :
    G.bnk Q n w' r = cf (rst a r w') (G.Tb Q 1) := by
  rw [← tpv_one, G.cf_Tb, ext1_one]
  unfold bnk
  have e : n + 1 - (r : ℤ) = a := by omega
  rw [e]
  have h := G.chn_shift (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ))
    (ext1 fun j : Fin r => (fL (rst a r w' j))ᴴ) a r 0 Q
  rw [zero_add] at h
  rw [lout_eq_ext1 hw, ← h]

/-- `⟨f_{w'}, b_n⟩` for `w'` in an interval `[a, c]`, `c ≤ n`: the gates right of `c`
apply the one-site channel `n - c` times. -/
lemma bnc_eq_channel {n a : ℤ} {r : ℕ} {w' : Word d}
    (hw : SuppIn (Iv a r) w') (hc : a + r - 1 ≤ n) :
    G.bnc Q n w' = cf (rst a r w') (G.Tb (G.channel^[(n - (a + r - 1)).toNat] Q) 1) := by
  set m := (n - (a + r - 1)).toNat
  have hn : SuppIn (Set.Iic n) w' := hw.mono fun x hx => by
    simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢; omega
  have hk : SuppIn (Set.Ici (n + 1 - ((r + m : ℕ) : ℤ))) w' := hw.mono fun x hx => by
    simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; push_cast; omega
  rw [G.bnc_eq hn hk, ← G.bnk_eq_cf hw (rfl : a + r - 1 = a + r - 1)]
  unfold bnk
  have e1 : n + 1 - ((r + m : ℕ) : ℤ) = a := by push_cast; omega
  have e2 : a + r - 1 + 1 - (r : ℤ) = a := by ring
  rw [e1, e2, G.chn_append, G.chn_channel (a + r) m _ (fun _ _ => rfl) (fun j _ => lout_of_eq_zero
    (apply_eq_zero_of_suppIn hw (by simp only [Iv, Set.mem_setOf_eq]; omega)))]

omit [Nonempty α] in
lemma Tb_smul_left {r : ℕ} (x : ℂ) (M : Matrix α α ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.Tb (x • M) Y = x • G.Tb M Y := by
  unfold Tb
  rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ptrA_smul]

/-- `⟨f_{w'}, b_n⟩` for `w'` in an interval `[a, c]`, `c ≤ n`: the gates right of `c`
contribute `λ^{n-c}`. -/
lemma bnc_eq_cf (hC : G.ChargeGate Q q lam) {n a : ℤ} {r : ℕ} {w' : Word d}
    (hw : SuppIn (Iv a r) w') (hc : a + r - 1 ≤ n) :
    G.bnc Q n w' = lam ^ (n - (a + r - 1)).toNat * cf (rst a r w') (G.Tb Q 1) := by
  rw [G.bnc_eq_channel hw hc, G.channel_iterate hC, G.Tb_smul_left, cf_smul]

/-- The coefficient bound `∑_{w ∈ W} |⟨f_w, b_n⟩|² ≤ ‖Q‖_A²`. -/
lemma sum_bnc_le (Q : Matrix α α ℂ) (n : ℤ) (W : Finset (Word d)) :
    ∑ w ∈ W, ‖G.bnc Q n w‖ ^ 2 ≤ (hn Q / Real.sqrt (Fintype.card α)) ^ 2 := by
  set N : ℕ := W.sup Kpz.Setting.bd + n.natAbs + 1
  set a : ℤ := n + 1 - N
  have hc : a + (N : ℤ) - 1 = n := by ring
  have hcov : ∀ w ∈ W, SuppIn (Set.Iic n) w → SuppIn (Iv a N) w := fun w hw hn x hx => by
    have h1 := natAbs_le_bd (Finset.mem_coe.1 hx)
    have h2 : Kpz.Setting.bd w ≤ W.sup Kpz.Setting.bd := Finset.le_sup hw
    have h3 := hn hx
    simp only [Set.mem_Iic] at h3
    simp only [Iv, Set.mem_setOf_eq, a, N]; omega
  calc ∑ w ∈ W, ‖G.bnc Q n w‖ ^ 2
      ≤ ∑ w ∈ W, ‖(emb a N (G.Tb Q 1) : Word d → ℂ) w‖ ^ 2 := by
        refine Finset.sum_le_sum fun w hw => ?_
        by_cases hn : SuppIn (Set.Iic n) w
        · have hI := hcov w hw hn
          rw [G.bnc_eq (k := N) hn (hI.mono fun x hx => by
              simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; omega),
            G.bnk_eq_cf hI hc, emb_apply_of _ hI]
        · unfold bnc; rw [if_neg hn, norm_zero, zero_pow two_ne_zero]; positivity
    _ ≤ ‖emb a N (G.Tb Q 1)‖ ^ 2 := sum_le_norm_sq _ _
    _ = nrmA (G.Tb Q (1 : Matrix (Cfg d N) (Cfg d N) ℂ)) ^ 2 := by rw [norm_emb]
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (G.nrmA_Tb_one_le _) 2

/-- **The vector `b_n ∈ ℋ`** of lem:charge-row. -/
def bn (Q : Matrix α α ℂ) (n : ℤ) : Hs d := ⟨G.bnc Q n, memℓp2 _ _ (G.sum_bnc_le Q n)⟩

lemma bn_apply (n : ℤ) (w : Word d) : (G.bn Q n : Word d → ℂ) w = G.bnc Q n w := rfl

/-- `b_n ∈ ℋ_{(-∞,n]}`. -/
theorem bn_mem (n : ℤ) : G.bn Q n ∈ HL (Set.Iic n) := fun w hw => by
  rw [bn_apply]; unfold bnc; rw [if_neg hw]

/-- `‖b_n‖ ≤ ‖Q‖_A`. -/
theorem norm_bn_le (n : ℤ) : ‖G.bn Q n‖ ≤ hn Q / Real.sqrt (Fintype.card α) :=
  norm_le_of_sums _ (div_nonneg (hn_nonneg _) (Real.sqrt_nonneg _)) (G.sum_bnc_le Q n)

/-- `I`-coefficients of `b_n` for `I = [a, c]`, `c ≤ n`. -/
theorem toMat_bn_channel {n a : ℤ} {r : ℕ} (hc : a + r - 1 ≤ n) :
    toMat a r (G.bn Q n) = G.Tb (G.channel^[(n - (a + r - 1)).toNat] Q) 1 := by
  refine ext_cf fun v => ?_
  rw [cf_toMat, bn_apply, G.bnc_eq_channel (wd_supp a v) hc, rst_wd]

theorem toMat_bn (hC : G.ChargeGate Q q lam) {n a : ℤ} {r : ℕ} (hc : a + r - 1 ≤ n) :
    toMat a r (G.bn Q n) = lam ^ (n - (a + r - 1)).toNat • G.Tb Q 1 := by
  rw [G.toMat_bn_channel hc, G.channel_iterate hC, G.Tb_smul_left]

/-- **The defining formula of `b_n`** (lem:charge-row): for `F ∈ Alg_{[a,n]}`,
`⟨F, b_n⟩ = (τ_A ⊗ τ)(F^* U_{[a,n]}^*(Q ⊗ 1) U_{[a,n]})`. -/
theorem inner_emb_bn (hC : G.ChargeGate Q q lam) {n a : ℤ} {r : ℕ} (hc : a + r - 1 = n)
    (F : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪emb a r F, G.bn Q n⟫_ℂ = ((d : ℂ) ^ r)⁻¹ * trace (Fᴴ * G.Tb Q 1) := by
  rw [inner_emb_left, G.toMat_bn hC hc.le, show (n - (a + r - 1)).toNat = 0 by omega, pow_zero,
    one_smul, inner_emb]

/-! ### lem:charge-row (i) -/

/-- The coefficient of `T q_n` on a word `w'` inside `[n-K, n]`, after processing site `n`. -/
lemma Trow_qv_coef (n : ℤ) {w' : Word d} (K : ℕ) (hw : SuppIn (Iv (n - K) (K + 1)) w') :
    (G.Trow (qv q n) : Word d → ℂ) w'
      = tauA (G.chn (fun _ => 1) (lout w') (n - K) K (G.Phi 1 q (lout w' n))) := by
  have hx : qv q n ∈ HL (Set.Iic (n - K + ((K + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono ((Iv_subset_Iic n 1).trans (Set.Iic_subset_Iic.2 (by push_cast; omega))) (qv_mem n)
  have h1 : n - (K : ℤ) ≤ n := by omega
  have h2 : n < n - (K : ℤ) + ((K + 1 : ℕ) : ℤ) := by push_cast; omega
  calc (G.Trow (qv q n) : Word d → ℂ) w'
      = (EL (Iv (n - K) (K + 1)) (G.Trow (qv q n)) : Word d → ℂ) w' := by
        rw [EL, cproj_apply_pos _ hw]
    _ = _ := by
        rw [G.EL_Trow hx, emb_apply_of _ hw, toMat_qv h1 h2, G.TcU_eq_Tb, ← tpv_update_one, G.cf_Tb,
          lout_eq_ext1 hw, ← G.chn_shift _ _ (n - K) (K + 1) 0 1, zero_add]
        refine congrArg tauA ?_
        rw [chn]
        refine (G.chn_congr (Ai' := fun _ => 1) (n - K) K _ (fun j hj => ?_)
          (fun _ _ => rfl)).trans ?_
        · show ext1 _ (n - K + j - (n - K)) = 1
          rw [show n - (K : ℤ) + j - (n - K) = (0 : ℤ) + (j : ℕ) by ring,
            ext1_nat _ j (by omega), Function.update_apply, if_neg]
          intro h; rw [Fin.ext_iff] at h; simp only at h; omega
        · dsimp only
          rw [show n - (K : ℤ) + K - (n - K) = (0 : ℤ) + (K : ℕ) by ring]
          conv_rhs => rw [show n - (n - (K : ℤ)) = (0 : ℤ) + (K : ℕ) by ring]
          rw [ext1_nat _ K (by omega),
            ext1_nat _ K (by omega), Function.update_apply, if_pos (Fin.ext (by simp only; omega))]

/-- Charge conservation alone implies the discrete continuity equation.
This form also applies to pairs whose auxiliary charge has several modes. -/
theorem Trow_qv_of_comm
    (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) (n : ℤ) :
    G.Trow (qv q n) = qv q n + G.bn Q (n - 1) - G.bn Q n := by
  refine ext_coef fun w' => ?_
  rw [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, bn_apply, bn_apply]
  have hqI : qv q n ∈ HL (Set.Iic n) :=
    HL_mono ((Iv_subset_Iic n 1).trans (Set.Iic_subset_Iic.2 (by push_cast; omega))) (qv_mem n)
  by_cases hn : SuppIn (Set.Iic n) w'
  · obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = Kpz.Setting.bd w' + n.natAbs + 1 := ⟨_, rfl⟩
    have hw : SuppIn (Iv (n - K) (K + 1)) w' := fun x hx => by
      have h1 := natAbs_le_bd (Finset.mem_coe.1 hx)
      have h2 := hn hx
      simp only [Set.mem_Iic] at h2
      simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
    have hdi : (d : ℂ)⁻¹ * (d : ℂ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d))
    rw [G.Trow_qv_coef n K hw, G.Phi_one_q_of_comm hC, G.chn_sub, G.chn_add, G.chn_smul, G.chn_smul,
      tauG_sub, tauG_add, tauG_smul, tauG_smul]
    -- the term `- U^* (Q ⊗ 1) U`
    have h3 : tauA (G.chn (fun _ => 1) (lout w') (n - K) K (G.Phi Q 1 (lout w' n)))
        = G.bnc Q n w' := by
      rw [G.bnc_eq (k := K + 1) hn (hw.mono fun x hx => by
        simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; push_cast; omega)]
      unfold bnk
      rw [show n + 1 - ((K + 1 : ℕ) : ℤ) = n - K by push_cast; ring, chn,
        show n - (K : ℤ) + K = n by ring]
    -- the term `U_{[m,n-1]}^* (Q ⊗ 1) U_{[m,n-1]}`
    have h2 : (d : ℂ)⁻¹ * trace (lout w' n) * tauA (G.chn (fun _ => 1) (lout w') (n - K) K Q)
        = G.bnc Q (n - 1) w' := by
      rw [lout, trace_fL_conj]
      split_ifs with h0
      · have hn' : SuppIn (Set.Iic (n - 1)) w' := fun x hx => by
          have := hn hx
          simp only [Set.mem_Iic] at this ⊢
          rcases this.lt_or_eq with h | h
          · omega
          · subst h; exact absurd h0 (Finsupp.mem_support_iff.1 hx)
        rw [G.bnc_eq (k := K) hn' (hw.mono fun x hx => by
          simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; omega), hdi, one_mul]
        unfold bnk
        rw [show n - 1 + 1 - (K : ℤ) = n - K by ring]
      · have hn' : ¬ SuppIn (Set.Iic (n - 1)) w' := fun h => by
          have := h (Finsupp.mem_support_iff.2 h0)
          simp only [Set.mem_Iic] at this; omega
        unfold bnc; rw [if_neg hn', mul_zero, zero_mul]
    -- the term `q_n`
    have h1 : (d : ℂ)⁻¹ * trace (lout w' n * q) * tauA (G.chn (fun _ => 1) (lout w') (n - K) K 1)
        = (qv q n : Word d → ℂ) w' := by
      have hI : qv q n ∈ HL (Iv (n - K) (K + 1)) :=
        HL_mono (Iv_one_subset n _ _ (by omega) (by push_cast; omega)) (qv_mem n)
      rw [G.chn_one_one (n - K) K (fun _ _ => rfl), tauG_smul, tauG_one, mul_one,
        ← emb_eq_of_mem hI, emb_apply_of _ hw, toMat_qv (by omega) (by push_cast; omega), cf_loc]
      have hf : ∀ j ∈ Finset.range K, (d : ℂ)⁻¹ * trace (lout w' (n - K + j))
          = if w' (n - K + j) = 0 then 1 else 0 := fun j _ => by
        rw [lout, trace_fL_conj]; split_ifs
        · exact hdi
        · exact mul_zero _
      rw [Finset.prod_congr rfl hf, Finset.prod_ite_zero, Finset.prod_const_one]
      have hj : rst (n - K) (K + 1) w' ⟨(n - (n - K)).toNat, by omega⟩ = w' n := by
        show w' (n - K + (((n - (n - K)).toNat : ℕ) : ℤ)) = w' n
        congr 1; omega
      have hiff : (∀ j ∈ Finset.range K, w' (n - K + j) = 0) ↔
          (∀ i : Fin (K + 1), i ≠ ⟨(n - (n - K)).toNat, by omega⟩ →
            rst (n - K) (K + 1) w' i = 0) := by
        constructor
        · intro h i hi
          have : (i : ℕ) < K := by
            have := i.isLt
            rcases Nat.lt_succ_iff_lt_or_eq.1 this with h' | h'
            · exact h'
            · exact absurd (Fin.ext (by simp only; omega)) hi
          exact h i (Finset.mem_range.2 this)
        · intro h j hj
          exact h ⟨j, by have := Finset.mem_range.1 hj; omega⟩
            (fun e => by rw [Fin.ext_iff] at e; simp only at e; have := Finset.mem_range.1 hj; omega)
      rw [hj]
      by_cases hP : ∀ j ∈ Finset.range K, w' (n - K + j) = 0
      · rw [if_pos hP, if_pos (hiff.1 hP), mul_one]; rfl
      · rw [if_neg hP, if_neg (fun h => hP (hiff.2 h)), mul_zero]
    rw [h1, h2, h3]
  · have e0 : (G.Trow (qv q n) : Word d → ℂ) w' = 0 := G.Trow_mem_Iic hqI w' hn
    have e1 : (qv q n : Word d → ℂ) w' = 0 := hqI w' hn
    have e2 : G.bnc Q (n - 1) w' = 0 := G.bn_mem (n - 1) w'
      (fun h => hn (h.mono (Set.Iic_subset_Iic.2 (by omega))))
    have e3 : G.bnc Q n w' = 0 := G.bn_mem n w' hn
    rw [e0, e1, e2, e3]; ring

theorem Trow_qv (hC : G.ChargeGate Q q lam) (n : ℤ) :
    G.Trow (qv q n) = qv q n + G.bn Q (n - 1) - G.bn Q n :=
  G.Trow_qv_of_comm hC.comm n

/-! ### lem:charge-row (ii), (iii) -/

/-- The one-site constant: `d^{-1} Tr(q^* 𝒯_b(Q)) = τ_A Φ(Q; 1, q^*)` (by the transfer-matrix form
of the one-site row). -/
theorem tauA_Phi_eq (Q : Matrix α α ℂ) (q : Matrix (Fin d) (Fin d) ℂ) :
    ((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb Q 1) = tauA (G.Phi Q 1 qᴴ) := by
  have h := G.bridge (r := 1) (fun _ => 1) (fun _ => qᴴ) Q
  have e1 : tpv (fun _ : Fin 1 => qᴴ) = loc (0 : Fin 1) qᴴ := by
    rw [← tpv_update_one]
    congr 1
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [tpv_one, e1] at h
  have e2 : G.chn (ext1 fun _ : Fin 1 => (1 : Matrix (Fin d) (Fin d) ℂ)) (ext1 fun _ : Fin 1 => qᴴ)
      0 1 Q = G.Phi Q 1 qᴴ := by
    show G.Phi Q (ext1 _ (0 + ((0 : ℕ) : ℤ))) (ext1 _ (0 + ((0 : ℕ) : ℤ))) = _
    rw [ext1_nat _ 0 (by norm_num), ext1_nat _ 0 (by norm_num)]
  rw [e2] at h
  unfold Tb tauA
  rw [Kpz.Rows.Finite.trace_mul_ptrA, conjTranspose_loc]
  have e3 : siteHom α (Cfg d 1) (loc 0 qᴴ)
      * ((G.Ug)ᴴ * (auxHom α (Cfg d 1) Q * siteHom α (Cfg d 1) 1) * G.Ug)
      = siteHom α (Cfg d 1) (loc 0 qᴴ) * (G.Ug)ᴴ
        * (auxHom α (Cfg d 1) Q * siteHom α (Cfg d 1) 1) * G.Ug := by
    simp only [Matrix.mul_assoc]
  rw [e3, h]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp

/-- **lem:charge-row (ii)** for a general channel: `⟨q_0, b_n⟩ = d^{-1} Tr(q^* 𝒯_b(N^n Q))` for
`n ≥ 0` and `0` for `n < 0`, with the one-site channel `N`. -/
theorem inner_qv_bn_channel (hq : trace q = 0) (n : ℤ) :
    ⟪qv q 0, G.bn Q n⟫_ℂ = if 0 ≤ n then ((d : ℂ) ^ 1)⁻¹
      * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb (G.channel^[n.toNat] Q) 1) else 0 := by
  split_ifs with hn
  · have hc : (0 : ℤ) + ((1 : ℕ) : ℤ) - 1 ≤ n := by omega
    unfold qv
    rw [inner_emb_left, G.toMat_bn_channel hc, inner_emb,
      show n - ((0 : ℤ) + ((1 : ℕ) : ℤ) - 1) = n by push_cast; ring]
  · refine inner_eq_zero_of _ _ fun w => ?_
    by_cases h : (qv q 0 : Word d → ℂ) w = 0
    · left; exact h
    · right
      have hs := qv_support hq h
      refine G.bn_mem n w fun h' => ?_
      have := h' (show (0 : ℤ) ∈ (w.support : Set ℤ) by rw [hs]; simp)
      simp only [Set.mem_Iic] at this; omega

/-- **lem:charge-row (ii)**: `⟨q_0, b_n⟩ = λ^n A_1` for `n ≥ 0` and `0` for `n < 0`,
`A_1 = d^{-1} Tr(q^* 𝒯_b(Q))`. -/
theorem inner_qv_bn (hC : G.ChargeGate Q q lam) (hq : trace q = 0) (n : ℤ) :
    ⟪qv q 0, G.bn Q n⟫_ℂ = if 0 ≤ n
      then lam ^ n.toNat * (((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb Q 1)) else 0 := by
  rw [G.inner_qv_bn_channel hq, G.channel_iterate hC, G.Tb_smul_left, Matrix.mul_smul, trace_smul,
    smul_eq_mul, mul_left_comm]

/-- `j_x ⊥ ℋ_{(-∞,x]}`: every word of `j_x` has a letter at `x+1`. -/
lemma inner_jv_eq_zero_of_mem (η : Bond d) {x : ℤ} {v : Hs d} (hv : v ∈ HL (Set.Iic x)) :
    ⟪η.jv q x, v⟫_ℂ = 0 := by
  refine inner_eq_zero_of _ _ fun w => ?_
  by_cases h : (η.jv q x : Word d → ℂ) w = 0
  · left; exact h
  · right
    have h1 : x + 1 ∈ w.support := by
      by_contra h'
      exact h (emb_apply_of_ptr (j := 1) Bond.ptr_jcur2_right (by simpa using h'))
    refine hv w fun hs => ?_
    have := hs (Finset.mem_coe.2 h1)
    simp only [Set.mem_Iic] at this; omega

/-- **lem:charge-row (iii)** for a general channel: `⟨j_0, b_n⟩ = d^{-2} Tr(j^* 𝒯_b(N^{n-1} Q))`
for `n ≥ 1` and `0` for `n ≤ 0`, with the one-site channel `N`. -/
theorem inner_jv_bn_channel (η : Bond d) (n : ℤ) :
    ⟪η.jv q 0, G.bn Q n⟫_ℂ = if 1 ≤ n then ((d : ℂ) ^ 2)⁻¹
      * trace ((η.jcur2 q)ᴴ * G.Tb (G.channel^[(n - 1).toNat] Q) 1) else 0 := by
  split_ifs with hn
  · have hc : (0 : ℤ) + ((2 : ℕ) : ℤ) - 1 ≤ n := by omega
    unfold Bond.jv
    rw [inner_emb_left, G.toMat_bn_channel hc, inner_emb,
      show n - ((0 : ℤ) + ((2 : ℕ) : ℤ) - 1) = n - 1 by push_cast; ring]
  · exact inner_jv_eq_zero_of_mem η (HL_mono (Set.Iic_subset_Iic.2 (by omega)) (G.bn_mem n))

/-- **lem:charge-row (iii)**: `⟨j_0, b_n⟩ = λ^{n-1} g` for `n ≥ 1` and `0` for
`n ≤ 0`, `g = d^{-2} Tr(j^* 𝒯_b(Q))`. -/
theorem inner_jv_bn (η : Bond d) (hC : G.ChargeGate Q q lam) (n : ℤ) :
    ⟪η.jv q 0, G.bn Q n⟫_ℂ = if 1 ≤ n
      then lam ^ (n - 1).toNat * (((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb Q 1)) else 0 := by
  rw [G.inner_jv_bn_channel η, G.channel_iterate hC, G.Tb_smul_left, Matrix.mul_smul, trace_smul,
    smul_eq_mul, mul_left_comm]

/-! ### The overlap series -/

/-- The overlap sequence `o_n = λ^{n-1} g` for `n ≥ 1`, `0` for `n ≤ 0`. -/
def ovG (lam g : ℂ) (n : ℤ) : ℂ := if 1 ≤ n then lam ^ (n - 1).toNat * g else 0

lemma ovG_nonpos (lam g : ℂ) {n : ℤ} (hn : n ≤ 0) : ovG lam g n = 0 := by
  unfold ovG; rw [if_neg (by omega)]

/-- `⟨𝗑, T 𝖲^m e⟩ = χ^{-1}(⟨j_0, b_{m-1}⟩ - ⟨j_0, b_m⟩)`, from lem:charge-row (i) and
`⟨j_0, q_m⟩ = 0`. -/
theorem inner_xv_Trow_Sh_ev_of_comm (η : Bond d)
    (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) (hc : η.Conserves q)
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (m : ℤ) :
    ⟪η.xv q, G.Trow (Sh m (ev q))⟫_ℂ
      = ((chi q : ℝ) : ℂ)⁻¹ * (⟪η.jv q 0, G.bn Q (m - 1)⟫_ℂ - ⟪η.jv q 0, G.bn Q m⟫_ℂ) := by
  have hchi := chi_pos hqH hq0
  have hjq : ⟪η.jv q 0, qv q m⟫_ℂ = 0 := by
    rw [← inner_conj_symm, Bond.inner_qv_jv hc hq, map_zero]
  rw [Bond.xv_eq]
  unfold ev
  rw [map_smul, Sh_qv, zero_add, map_smul, G.Trow_qv_of_comm hC, inner_smul_left,
    inner_smul_right, inner_sub_right, inner_add_right, hjq, zero_add, conj_inv_sqrt]
  have hs : ((Real.sqrt (chi q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hchi)
  have hsq : ((Real.sqrt (chi q) : ℝ) : ℂ) * ((Real.sqrt (chi q) : ℝ) : ℂ) = ((chi q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hchi.le]
  rw [← hsq, mul_inv, ← mul_assoc]

/-- `⟨𝗑, T 𝖲^m e⟩ = χ^{-1}(o_{m-1} - o_m)`: the summands of the field `overlap` (proof of
thm:floor), from lem:charge-row (i), (iii) and `⟨j_0, q_m⟩ = 0`. -/
theorem inner_xv_Trow_Sh_ev (η : Bond d) (hC : G.ChargeGate Q q lam) (hc : η.Conserves q)
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (m : ℤ) :
    ⟪η.xv q, G.Trow (Sh m (ev q))⟫_ℂ
      = ((chi q : ℝ) : ℂ)⁻¹ * (ovG lam (((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb Q 1)) (m - 1)
        - ovG lam (((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb Q 1)) m) := by
  rw [G.inner_xv_Trow_Sh_ev_of_comm η hC.comm hc hqH hq0 hq, G.inner_jv_bn η hC,
    G.inner_jv_bn η hC]
  rfl

/-- Absolute summability of the overlap summands when `g = 0` or `|λ| < 1`. -/
lemma summable_ovG {lam g : ℂ} (h : g = 0 ∨ ‖lam‖ < 1) (c : ℂ) :
    Summable fun m : ℤ => ‖c * (ovG lam g (m - 1) - ovG lam g m)‖ := by
  rcases h with h | h
  · have : ∀ m : ℤ, ‖c * (ovG lam g (m - 1) - ovG lam g m)‖ = 0 := fun m => by
      unfold ovG; rw [h]; simp
    simp only [this]; exact summable_zero
  · have hgeo : Summable fun n : ℕ => ‖lam‖ ^ n := summable_geometric_of_lt_one (norm_nonneg _) h
    have hpos : ∀ n : ℕ, ‖c * (ovG lam g ((n : ℤ) - 1) - ovG lam g n)‖
        ≤ ‖c‖ * ‖g‖ * (‖lam‖ ^ (n - 2) + ‖lam‖ ^ (n - 1)) := fun n => by
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [mul_add]
      refine add_le_add ?_ ?_
      · unfold ovG
        split_ifs with h1
        · rw [norm_mul, norm_pow, mul_comm, show ((n : ℤ) - 1 - 1).toNat = n - 2 by omega]
        · rw [norm_zero]; positivity
      · unfold ovG
        split_ifs with h1
        · rw [norm_mul, norm_pow, mul_comm, show ((n : ℤ) - 1).toNat = n - 1 by omega]
        · rw [norm_zero]; positivity
    have hs2 : Summable fun n : ℕ => ‖lam‖ ^ (n - 2) :=
      (summable_nat_add_iff 2).1 (by simpa using hgeo)
    have hs1 : Summable fun n : ℕ => ‖lam‖ ^ (n - 1) :=
      (summable_nat_add_iff 1).1 (by simpa using hgeo)
    have hnat : Summable fun n : ℕ => ‖c * (ovG lam g ((n : ℤ) - 1) - ovG lam g n)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos ((hs2.add hs1).mul_left _)
    refine Summable.of_nat_of_neg_add_one hnat ?_
    have : ∀ n : ℕ, ‖c * (ovG lam g (-((n : ℤ) + 1) - 1) - ovG lam g (-((n : ℤ) + 1)))‖ = 0 :=
      fun n => by rw [ovG_nonpos _ _ (by omega), ovG_nonpos _ _ (by omega)]; simp
    simp only [this]; exact summable_zero

lemma ph_neg_eq (k : ℝ) (m : ℤ) : Fibre.ph k (-m) = Complex.exp (-(k : ℂ) * Complex.I) ^ m := by
  unfold Fibre.ph
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast; ring

/-- **The overlap series** (proof of thm:floor, with lem:charge-row (i), (iii)), at
every `k`: `⟨x_k, T(k) e_k⟩ = Σ_m e^{-ikm} χ^{-1}(o_{m-1} - o_m)`, `o_n = ⟨j_0, b_n⟩`, when
`g = 0` or `|λ| < 1`. -/
theorem hasSum_overlap_fib (η : Bond d) (hC : G.ChargeGate Q q lam) (hc : η.Conserves q)
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (hs : ((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb Q 1) = 0 ∨ ‖lam‖ < 1) (k : ℝ) :
    HasSum (fun m : ℤ => Complex.exp (-(k : ℂ) * Complex.I) ^ m
        * (((chi q : ℝ) : ℂ)⁻¹
          * (ovG lam (((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb Q 1)) (m - 1)
            - ovG lam (((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb Q 1)) m)))
      ⟪η.xk q k, G.Tf k (ek q k)⟫_ℂ := by
  have hcm := G.inner_xv_Trow_Sh_ev η hC hc hqH hq0 hq
  have hsum : Summable fun m : ℤ => ‖⟪η.xv q, G.Trow (Sh m (ev q))⟫_ℂ‖ := by
    simp only [hcm]; exact summable_ovG hs _
  have h := fiber_ip_op G.shComm_Trow (η.hasFib_xv hc k) (hasFib_ev hq k) hsum
  simp only [hcm, ph_neg_eq] at h
  exact h

/-- The series `⟨e_k, T(k) e_k⟩ = Σ_m e^{-ikm} ⟨e, T 𝖲^m e⟩` (proof of prop:window),
at every `k`, when the coefficients are absolutely summable. -/
theorem hasSum_inner_ek_fib (hq : trace q = 0) (k : ℝ)
    (hsum : Summable fun m : ℤ => ‖⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ‖) :
    HasSum (fun m : ℤ => Complex.exp (-(k : ℂ) * Complex.I) ^ m * ⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ)
      ⟪ek q k, G.Tf k (ek q k)⟫_ℂ := by
  have h := fiber_ip_op G.shComm_Trow (hasFib_ev hq k) (hasFib_ev hq k) hsum
  simp only [ph_neg_eq] at h
  exact h

end Gate

end Kpz.Rows
