import Kpz.Setting.SwapDefinition
import Kpz.Fibre.Package

/-!
# The permutation chain as an instance of the general chain

The `SU(d)` permutation chain is the general chain of `Kpz/Setting` (`Kpz.Setting.Bond`) with the swap bond
`h = P_{01}` on two sites (`swapBond`). The swap is unitary, so `M = 1` in the bound on bond
commutators (`norm_Kb_le`: `‖[P_{X,X+1}, v]‖ ≤ 2‖v‖`), and it conserves every one-site charge
(`swap_conserves`). The interval Hamiltonian of the swap bond is the Hamiltonian
`H_I = Σ_x P_{x,x+1}` of `Kpz.Rows.Finite` (`HZ_swap`), its current `i[h, 1 ⊗ q]` is the current
`j_x = i(q_x - q_{x+1})P_{x,x+1}` of eq:current (`jv_swap`, `xv_swap`), and `ι = 2`
(`iota_swap`, lem:ward: `I_k(ℝ) = 2`).

The objects of the permutation chain are the general ones at the swap bond:

* `Kloc`, `KΛloc`, `KΛ`: the Liouvillian on local vectors and its finite-volume versions;
  `U t`, `UΛ b L t`: the dynamics and the finite-volume dynamics;
* `ct q t x = Re ⟨q_x, U_t q_0⟩/χ`, `Ik q k = μ^𝗑_k`, `Sk q k = μ^e_k`, and the probability
  measures `SkP`, `IkP = I_k/2`.

The other objects (`Kfun`, `Kb`, `phi`, `muB`, ...) are used in the form `(swapBond d).Kfun`.

The statements below are the general ones specialized to the swap bond, with the constants of
the permutation chain (`M = 1`, `ι = 2`) and with the current written as in eq:current.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows

variable {d : ℕ} [NeZero d]

variable {q : Matrix (Fin d) (Fin d) ℂ}

/-- The current spectral measure `I_k = μ^𝗑_k`. -/
abbrev Ik (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Measure ℝ := (swapBond d).Ik q k

/-- The charge structure factor `S_k = μ^e_k`. -/
abbrev Sk (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Measure ℝ := (swapBond d).Sk q k

/-- `I_k = μ^𝗑_k` with the current `𝗑` of eq:current. -/
lemma Ik_eq_muB (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Ik q k = (swapBond d).muB (xv q) k := by
  rw [← xv_swap]; rfl

/-- `S_k` as a probability measure. -/
abbrev SkP (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) : ProbabilityMeasure ℝ :=
  (swapBond d).SkP hqH hq0 hq k

/-! ### The general results at the swap bond -/

theorem K_emb_frame (b : ℤ) (L : ℕ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) {a : ℤ} {r : ℕ}
    (hY : emb b L Y ∈ HL (Iv a r)) (hb : b ≤ a - 1) (hL : a + r + 1 ≤ b + L) :
    (swapBond d).Kfun (emb b L Y) = emb b L (Kpz.Rows.Finite.HI d L * Y - Y * Kpz.Rows.Finite.HI d L) := by
  rw [← HZ_swap b L]; exact (swapBond d).K_emb_frame b L Y hY hb hL

/-- `K` of a matrix supported on `[a, a+r)`, computed in the frame `[a-1, a+r+1)`. -/
theorem K_emb (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (swapBond d).Kfun (emb a r Y) = emb (a - 1) (r + 2)
      (Kpz.Rows.Finite.HI d (r + 2) * toMat (a - 1) (r + 2) (emb a r Y)
        - toMat (a - 1) (r + 2) (emb a r Y) * Kpz.Rows.Finite.HI d (r + 2)) := by
  rw [← HZ_swap (a - 1) (r + 2), ← (swapBond d).KΛ_eq_emb]
  exact (swapBond d).Kfun_eq (emb_mem a Y) (b := a - 1) (L := r + 2) le_rfl (by push_cast; omega)

theorem KΛ_eq_emb (b : ℤ) (L : ℕ) (v : Hs d) :
    KΛ b L v = emb b L (Kpz.Rows.Finite.HI d L * toMat b L v - toMat b L v * Kpz.Rows.Finite.HI d L) := by
  rw [← HZ_swap b L]; exact (swapBond d).KΛ_eq_emb b L v

theorem KΛ_emb (b : ℤ) (L : ℕ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    KΛ b L (emb b L Y) = emb b L (Kpz.Rows.Finite.HI d L * Y - Y * Kpz.Rows.Finite.HI d L) := by
  rw [← HZ_swap b L]; exact (swapBond d).KΛ_emb b L Y

/-- lem:K(ii) for the bond commutator: `‖[P_{X,X+1}, v]‖ ≤ 2‖v‖`. -/
theorem norm_Kb_le (b : ℤ) (L : ℕ) (X : ℤ) (v : Hs d) : ‖(swapBond d).Kb b L X v‖ ≤ 2 * ‖v‖ := by
  have h := (swapBond d).norm_Kb_le b L X v
  rwa [swapBond_M, mul_one] at h

/-- lem:K(ii): `‖K^n v‖ ≤ 2^n (r+n)!/r! ‖v‖` for `v ∈ ℋ_{[a,a+r)}`. -/
theorem norm_Kloc_pow_le {a : ℤ} {r : ℕ} (v : Loc d) (hv : (v : Hs d) ∈ HL (Iv a r)) (n : ℕ) :
    ‖(((Kloc (d := d)) ^ n) v : Hs d)‖ ≤ 2 ^ n * ((r + n).factorial / r.factorial : ℝ) * ‖(v : Hs d)‖ := by
  have h := (swapBond d).norm_Kloc_pow_le v hv n
  rwa [swapBond_M, mul_one] at h

/-- lem:K(ii) in finite volume, uniformly in the frame. -/
theorem norm_KΛ_pow_le (b : ℤ) (L n : ℕ) (a : ℤ) (r : ℕ) (v : Hs d) (hv : v ∈ HL (Iv a r)) :
    ‖(KΛ b L ^ n) v‖ ≤ 2 ^ n * ((r + n).factorial / r.factorial : ℝ) * ‖v‖ := by
  have h := (swapBond d).norm_KΛ_pow_le b L n a r v hv
  rwa [swapBond_M, mul_one] at h

/-- The Lieb–Robinson tail bound for the permutation chain. -/
theorem tail_U {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) (t : ℝ) :
    ‖U t O - EL (Ns y) (U t O)‖ ≤ ‖O‖ * (8 * |t|) ^ n / n.factorial * Real.exp (8 * |t|) := by
  have h := (swapBond d).tail_U hO n y hy t
  rwa [swapBond_M, mul_one] at h

theorem tail_U_exp {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) (t : ℝ) :
    ‖U t O - EL (Ns y) (U t O)‖ ≤ ‖O‖ * Real.exp (32 * |t| - n) := by
  have h := (swapBond d).tail_U_exp hO n y hy t
  rwa [swapBond_M, mul_one] at h

theorem tailΛ (b : ℤ) (L : ℕ) {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) (t : ℝ) :
    ‖UΛ b L t O - EL (Ns y) (UΛ b L t O)‖
      ≤ ‖O‖ * (8 * |t|) ^ n / n.factorial * Real.exp (8 * |t|) := by
  have h := (swapBond d).tailΛ b L hO n y hy t
  rwa [swapBond_M, mul_one] at h

/-- The continuity equation `d/dt U_t q_x = U_t (j_{x-1} - j_x)`. -/
theorem hasDerivAt_U_qv (x : ℤ) (t : ℝ) :
    HasDerivAt (fun t => U t (qv q x)) (U t (jv q (x - 1) - jv q x)) t := by
  simpa only [jv_swap] using (swapBond d).hasDerivAt_U_qv (swap_conserves q) x t

/-- lem:symmetries: `Σ_x c_t(x) = 1`. -/
theorem ct_sum (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    ∑' x : ℤ, ct q t x = 1 :=
  (swapBond d).ct_sum (swap_conserves q) hqH hq0 hq t

/-- `c_t(x) = ⟨q_x, U_t q_0⟩/χ`: the correlation is real. -/
theorem ct_eq (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    ((ct q t x : ℝ) : ℂ) = ⟪qv q x, U t (qv q 0)⟫_ℂ / (chi q : ℂ) :=
  (swapBond d).ct_eq hqH t x

lemma xv_mem_L0 : xv q ∈ L0 d := by
  rw [← xv_swap]; exact (swapBond d).xv_mem_L0 (swap_conserves q)

theorem charFun_Ik (k t : ℝ) : charFun (Ik q k) t = (swapBond d).phi (xv q) (xv q) k t := by
  rw [← xv_swap]; exact (swapBond d).charFun_Ik (swap_conserves q) k t

/-- lem:charge-current for `e`: `K e = i(𝗑 - 𝖲^{-1}𝗑)`. -/
lemma Kfun_ev : (swapBond d).Kfun (ev q) = Complex.I • (xv q - Sh (-1) (xv q)) := by
  rw [← xv_swap]; exact (swapBond d).Kfun_ev (swap_conserves q)

/-- lem:ward: `I_k(ℝ) = 2`. -/
theorem Ik_univ (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    Ik q k Set.univ = 2 := by
  rw [(swapBond d).Ik_univ (swap_conserves q) hqH hq0 k, iota_swap hqH hq0 hq]
  simp

lemma half_Ik_prob (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Ik q k) := by
  constructor
  rw [Measure.smul_apply, Ik_univ hqH hq0 hq, smul_eq_mul,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- `I_k/2` as a probability measure. -/
def IkP (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Ik q k, half_Ik_prob hqH hq0 hq k⟩

/-- **Weak continuity of `k ↦ I_k`** (lem:measures-everywhere). -/
theorem continuous_IkP (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    Continuous (IkP hqH hq0 hq) := by
  have hι : 0 < (swapBond d).iota q := by rw [iota_swap hqH hq0 hq]; norm_num
  have e : IkP hqH hq0 hq = (swapBond d).IkP (swap_conserves q) hqH hq0 hι := by
    funext k
    apply Subtype.ext
    show (2 : ℝ≥0∞)⁻¹ • Ik q k = (ENNReal.ofReal ((swapBond d).iota q))⁻¹ • (swapBond d).Ik q k
    rw [iota_swap hqH hq0 hq, ENNReal.ofReal_ofNat]
  rw [e]
  exact (swapBond d).continuous_IkP (swap_conserves q) hqH hq0 hι

/-- eq:ward: `ω² dS_k = D_k² dI_k`. -/
theorem Sk_ward (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    (Sk q k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (Dk k ^ 2) • Ik q k :=
  (swapBond d).Sk_ward (swap_conserves q) hqH hq0 hq k

theorem Sk_ward' (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂(Sk q k) ≠ ∞ ∧
      (Sk q k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (Dk k ^ 2) • Ik q k :=
  (swapBond d).Sk_ward' (swap_conserves q) hqH hq0 hq k

/-- `∫ ω² dS_k = 2 D_k² ≤ 8`, uniformly in `k`. -/
lemma Sk_integral_sq_le (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    ∫ ω, ω ^ 2 ∂(Sk q k) ≤ 8 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg ω)
    (Continuous.aestronglyMeasurable (by fun_prop)),
    (swapBond d).Sk_lintegral_sq (swap_conserves q) hqH hq0 hq, iota_swap hqH hq0 hq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (by norm_num)]
  linarith [Dk_sq_le k]

/-- The measure-level fields of `Kpz.Chain` for the permutation chain, with `ι = 2`. -/
theorem chainData (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    GenChainData 2 (Ik q) (Sk q) (ct q) := by
  have h := (swapBond d).chainData (swap_conserves q) hqH hq0 hq
  rwa [iota_swap hqH hq0 hq] at h

end Kpz.Setting
