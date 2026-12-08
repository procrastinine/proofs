import Kpz.Rows.Localize
import Kpz.LaxChain.Interface

/-!
# The fibre fields of `Kpz.Fibre` for the concrete objects

For the fibre Hilbert space `H = ↥(Kf d)` and the concrete objects

  `x = xk q k`, `e = ek q k`, `T s = (symGate s 0).Tf k`, `Tu s r = (symGate s r).Tf k`,

every field of `Kpz.Fibre c H k I S` that does not involve the spectral projections `P` holds
for **every** real `k` (no exceptional null set), with the constants `fibConsts`.

* `RowFields c H k x e T Tu`: the conjunction of those fields, copied verbatim from
  `Kpz/LaxChain/Interface.lean` (`T_norm`, `T_comm`, `one_row`, `localize_mixed`, `Tu_norm`, `overlap`).
* `fibre_fields`: there is `c : Consts` with `c.d = d` such that `RowFields c …` holds for the
  concrete objects at every `k` (inputs: ext:endsym `Kpz.Inputs.EndSym`, ext:pieri
  `Kpz.Inputs.PieriRule`; `q` real diagonal, traceless, nonzero).
* `window_fib`: the field `window` in the exact interface form, for any family `P`, from the
  Ward part `D_k ‖P[-v,v](x - T_s x)‖ ≤ v ‖e - T_s e‖` (supplied by `ward_fib`, `Kpz/Fibre/SwapDynamics.lean`) at
  `k` with `D_k ≠ 0`.

The structure `Kpz.Fibre` itself is not constructed here (it needs `P`, `I`, `S`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.CurrentBound Kpz.Rows

open Kpz.Lax

/-- The constants of the interface: `C_⋆ = Cst d`, `C_blk = 2√2 · CblkB d` (cor:mixed applies
prop:block to two bonds), `ε₀ = eps0B d`, `s₀ = Kpz.CurrentBound.s0 d`, and the constant `C_loc` of
prop:localize-products in the fibre. -/
def fibConsts (d : ℕ) (hd : 2 ≤ d) (Cloc : ℝ) (hCloc : 0 < Cloc) : Consts where
  d := d
  two_le_d := hd
  Cstar := Cst d
  Cblk := 2 * Real.sqrt 2 * CblkB d
  eps0 := eps0B d
  Cloc := Cloc
  s0 := Kpz.CurrentBound.s0 d
  Cstar_pos := Cst_pos (by omega)
  Cblk_nonneg := by have := CblkB_pos hd; positivity
  eps0_pos := eps0B_pos hd
  Cloc_pos := hCloc

lemma lam_fibConsts (d : ℕ) (hd : 2 ≤ d) (Cloc : ℝ) (hCloc : 0 < Cloc) (R₀ s J : ℕ) :
    lam (fibConsts d hd Cloc hCloc) R₀ s J = lamB d (R₀ + 1) s J := by
  unfold lam lamB fibConsts
  push_cast
  rfl

/-- The fields of `Kpz.Fibre c H k I S` that do not involve `P`, `I`, `S` (verbatim from
`Kpz/LaxChain/Interface.lean`), for given `x`, `e`, `T`, `Tu`. -/
structure RowFields (c : Consts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℝ) (x e : H) (T : ℕ → (H →L[ℂ] H)) (Tu : ℕ → ℚ → (H →L[ℂ] H)) :
    Prop where
  T_norm : ∀ s, 1 ≤ s → ‖T s‖ ≤ 1
  T_comm : ∀ s t, 1 ≤ s → 1 ≤ t → T s * T t = T t * T s
  one_row : ∀ s n : ℕ, c.s0 ≤ s → 1 ≤ s → 1 ≤ n →
    ‖⟪x, (T s ^ n) x⟫_ℂ‖ ≤ 4 * rho c.d ^ n + 8 * alpha c.d s n
  localize_mixed : ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
    cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) →
    ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      (R₀ : ℝ) ≤ max 2 (c.Cloc * β * (Real.log Υ) ^ 2 * (1 + (cost G : ℝ))) ∧
      ∃ o : H,
        ‖ContinuousLinearMap.adjoint (prodOp T G) (prodOp T G x) - o‖ ≤ ((Υ : ℝ) ^ β)⁻¹ ∧
        ∀ s J n : ℕ, 1 ≤ s → 2 ≤ J → lam c R₀ s J ≤ c.eps0 →
          ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 → 1 ≤ n →
          ‖⟪o, (T s ^ n) x⟫_ℂ‖ ≤ ‖o‖ * (2 * Real.sqrt 2 * rho c.d ^ n
            + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * lam c R₀ s J ^ ((J : ℝ) / 2)
            + 2 * Real.sqrt (2 * R₀) * alpha c.d s n)
  Tu_norm : ∀ s q, 1 ≤ s → ‖Tu s q‖ ≤ 1
  overlap : ∀ (s : ℕ) (q : ℚ), 1 ≤ s →
    ⟪x, Tu s q e⟫_ℂ = ∑' m : ℤ, Complex.exp (-(k : ℂ) * Complex.I) ^ m *
      (ovj c.d s (q : ℝ) (m - 1) - ovj c.d s (q : ℝ) m)

variable {d : ℕ} [NeZero d]

set_option maxHeartbeats 1600000 in
/-- There are constants `c` (depending only on `d`) such that, for every real diagonal traceless `q ≠ 0` and **every**
real `k`, the concrete fibre objects satisfy every field of `Kpz.Fibre` not involving `P`. -/
theorem fibre_fields (hd : 2 ≤ d) :
    ∃ c : Consts, c.d = d ∧ c.Cstar = Cst d ∧ c.Cblk = 2 * Real.sqrt 2 * CblkB d
      ∧ c.eps0 = eps0B d ∧ c.s0 = Kpz.CurrentBound.s0 d ∧
      ∀ q : Matrix (Fin d) (Fin d) ℂ, q.IsDiag → cj q = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
        RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
          (fun s r => (symGate s (r : ℝ)).Tf k) := by
  obtain ⟨Cloc, hCloc, hloc⟩ := localize_mixed_fib hd
  refine ⟨fibConsts d hd Cloc hCloc, rfl, rfl, rfl, rfl, rfl, fun q hqd hqr hq0 hq k => ?_⟩
  have hqH : qᴴ = q := conjTranspose_of_diag_real hqd hqr
  refine ⟨fun s _ => (symGate s 0).norm_Tf_le k, fun s t hs ht => Tf_comm hd hs ht k,
    fun s n hs0 hs _ => one_row_fib hd hqH hq0 hq hs0 hs k, ?_,
    fun s r _ => (symGate s (r : ℝ)).norm_Tf_le k, fun s r hs => overlap_fib hd hqH hq0 hq hs (r : ℝ) k⟩
  intro G β Υ hG hβ hΥ hcost hsΥ
  obtain ⟨R₀, hR2, hRle, o, herr, hmix⟩ := hloc q hqd hqr hq0 hq k G β Υ hG hβ hΥ hcost hsΥ
  refine ⟨R₀, hR2, hRle, o, herr, fun s J n hs hJ hlam hJs hn => ?_⟩
  rw [lam_fibConsts] at hlam ⊢
  have := hmix s J n hs hJ hlam hJs hn
  refine this.trans (le_of_eq ?_)
  show _ = ‖o‖ * (2 * Real.sqrt 2 * rho d ^ n
    + 2 * Real.sqrt 2 * CblkB d * Real.sqrt ((R₀ : ℝ) + 1) * lamB d (R₀ + 1) s J ^ ((J : ℝ) / 2)
    + 2 * Real.sqrt (2 * R₀) * alpha d s n)
  rfl

/-- **Field `window`** in the interface form, for any family `P`, at a wavevector with
`D_k ≠ 0`, from the Ward part of prop:window: `D_k ‖P[-v,v](x_k - T_s(k)x_k)‖ ≤ v ‖e_k - T_s(k)e_k‖`
(which follows from `K(k)e_k = c_k x_k`, `|c_k| = D_k` (lem:ward), the commutation of `T_s(k)` and
`E_v(k) = P[-v,v]` with `K(k)`, and `‖K(k)E_v(k)‖ ≤ v`; this part is `ward_fib` in `Kpz/Fibre/SwapDynamics.lean`). -/
theorem window_fib (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {k : ℝ} (hk : Dk k ≠ 0) (P : Set ℝ → (Kf d →L[ℂ] Kf d))
    (hward : ∀ (s : ℕ) (v : ℝ), 1 ≤ s → 0 < v →
      Dk k * ‖P (Set.Icc (-v) v) (xk q k - (symGate s 0).Tf k (xk q k))‖
        ≤ v * ‖ek q k - (symGate s 0).Tf k (ek q k)‖) :
    ∀ (s : ℕ) (v : ℝ), 1 ≤ s → 0 < v →
      ‖P (Set.Icc (-v) v) (xk q k - (symGate s 0).Tf k (xk q k))‖ ≤ Real.sqrt 2 * (s : ℝ) ^ 2 * v :=
  fun s v hs hv => window_of_ward hd hqH hq0 hq hs hk hv.le (hward s v hs hv)

end Kpz.Fibre
