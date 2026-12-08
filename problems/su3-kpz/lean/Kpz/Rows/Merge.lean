import Kpz.Rows.Absorb
import Kpz.Rows.Products
import Kpz.Rows.SwapCommute
import Kpz.CurrentBound.Column
import Kpz.Rows.Reality
import Kpz.Rows.Bridge
import Kpz.Setting.Gauge
import Kpz.CurrentBound.OneRowInputs
import Kpz.Rows.Finite.RowK

/-!
# The rows on `ℋ` (`Kpz.Rows`) and the finite row estimates (`Kpz.Rows.Finite`)

The coefficients `⟨O, T_s^n 𝖲^m 𝗑⟩` of the rows on `ℋ = ℓ²(words)` are the finite-volume
coefficients of `Kpz.Rows.Finite`, so the finite estimates of lem:column and cor:mixed apply to the rows on
`ℋ`:

* `padR_eq`, `inner_colCoef`, `inner_colCoefM1`: the coefficients `⟨O, T_s^n 𝖲^m 𝗑⟩` on `ℋ` are
  the finite-volume coefficients `colCoef`, `colCoefM1`.
* `column_disc` (lem:column, the disc bound) and `mixed_disc` (the finite input of cor:mixed),
  stated for the rows on `ℋ`.

The two namespaces are not opened together (both contain a lemma `trace_mul_ptrA`).
-/

noncomputable section

open Matrix Finset
open scoped InnerProductSpace

namespace Kpz.Rows

open Kpz.CurrentBound

open Kpz.Lax

variable {d : ℕ} [NeZero d]

/-! ### The column coefficients -/

/-- The two namespaces' extensions by the identity on `k` sites to the right agree. -/
theorem padR_eq {n : ℕ} (k : ℕ) (M : Matrix (Cfg d n) (Cfg d n) ℂ) :
    Kpz.Rows.padR k M = Kpz.Rows.Finite.padR k M := by
  ext X Y
  rw [Kpz.Rows.Finite.padR_apply]
  unfold Kpz.Rows.padR
  congr 1
  by_cases h : (fun i => X (Fin.natAdd n i)) = (fun i => Y (Fin.natAdd n i))
  · rw [if_pos h]
    exact Finset.prod_eq_one fun j _ => by rw [Matrix.one_apply, if_pos (congrFun h j)]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Matrix.one_apply, if_neg hj])

/-- lem:column: for `O` on the sites `[-R, 0]` with matrix `M` and `m ≥ 0`,
`⟨O, T_s^n 𝖲^m 𝗑⟩ = colCoef s n R q M m`. -/
theorem inner_colCoef {s R : ℕ} (m : ℕ) (q : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (n : ℕ) :
    ⟪Kpz.Setting.emb (-(R : ℤ)) (R + 1) M,
        ((Kpz.Rows.symGate s 0).Trow ^ n) (Kpz.Setting.Sh (m : ℤ) (Kpz.Rows.xv q))⟫_ℂ
      = Kpz.CurrentBound.colCoef s n R q M m := by
  rw [Kpz.Rows.inner_column_colCoef_emb, padR_eq]
  rfl

/-- The coefficient `m = -1`: `⟨O, T_s^n 𝖲^{-1} 𝗑⟩ = colCoefM1 s n R q M` (`R ≥ 1`). -/
theorem inner_colCoefM1 {s R : ℕ} (hR : 1 ≤ R) (q : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (n : ℕ) :
    ⟪Kpz.Setting.emb (-(R : ℤ)) (R + 1) M,
        ((Kpz.Rows.symGate s 0).Trow ^ n) (Kpz.Setting.Sh (-1) (Kpz.Rows.xv q))⟫_ℂ
      = Kpz.CurrentBound.colCoefM1 s n R q M := by
  rw [Kpz.Rows.inner_column_colCoefM1_emb hR, padR_eq]
  rfl

/-- **lem:column, the disc bound, for the rows on `ℋ`.** `O` is supported on `[-R, 0]` with
matrix `M`, every word of `M` has a traceless letter at site `0` (`hO`) and `M` has no one-site
part (`hO1`). Then `f(ζ) = Σ_{m ≥ 1} ⟨O, T_s^n 𝖲^m 𝗑⟩ ζ^m` converges on the open unit disc and
`|f(ζ)| ≤ 2√(2R) α_n ‖O‖`. -/
theorem column_disc (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) (s n R : ℕ) (M : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr M = 0) (hO1 : Kpz.CurrentBound.ptrLeft M R = 0) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => ⟪Kpz.Setting.emb (-(R : ℤ)) (R + 1) M,
        ((Kpz.Rows.symGate s 0).Trow ^ n) (Kpz.Setting.Sh ((m + 1 : ℕ) : ℤ) (Kpz.Rows.xv q))⟫_ℂ * ζ ^ (m + 1)) g
      ∧ ‖g‖ ≤ 2 * Real.sqrt (2 * R) * Kpz.alpha d s n * nrmA M := by
  obtain ⟨g, hg, hb⟩ := Kpz.CurrentBound.column hd hqH hq0 hqt s n R M hO hO1 hζ
  refine ⟨g, ?_, hb⟩
  simpa only [inner_colCoef] using hg

/-- **cor:mixed, finite input, for the rows on `ℋ`**: under the hypotheses of prop:block for
`r = R + 2` sites, the coefficients `m = -1`, `m = 0` and the disc function of `m ≥ 1` are
bounded together by `‖O‖ (2√2 ρ_d^n + 2√2 C_blk √r λ^{J/2} + 2√(2R) α_n)`. -/
theorem mixed_disc (hd : 2 ≤ d) {s J R : ℕ} (hJ : 2 ≤ J) (hR : 1 ≤ R)
    (hlam : lamB d (R + 2) s J ≤ eps0B d)
    (hJs : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (M : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (hO : (siteMU (Fin.last R)).ptr M = 0)
    (hO1 : Kpz.CurrentBound.ptrLeft M R = 0) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => ⟪Kpz.Setting.emb (-(R : ℤ)) (R + 1) M,
        ((Kpz.Rows.symGate s 0).Trow ^ n) (Kpz.Setting.Sh ((m + 1 : ℕ) : ℤ) (Kpz.Rows.xv q))⟫_ℂ * ζ ^ (m + 1)) g
      ∧ ‖⟪Kpz.Setting.emb (-(R : ℤ)) (R + 1) M,
            ((Kpz.Rows.symGate s 0).Trow ^ n) (Kpz.Setting.Sh (-1) (Kpz.Rows.xv q))⟫_ℂ‖
        + ‖⟪Kpz.Setting.emb (-(R : ℤ)) (R + 1) M,
            ((Kpz.Rows.symGate s 0).Trow ^ n) (Kpz.Setting.Sh ((0 : ℕ) : ℤ) (Kpz.Rows.xv q))⟫_ℂ‖ + ‖g‖
        ≤ nrmA M * (2 * Real.sqrt 2 * rho d ^ n
          + 2 * Real.sqrt 2 * CblkB d * Real.sqrt ((R + 2 : ℕ) : ℝ)
            * lamB d (R + 2) s J ^ ((J : ℝ) / 2)
          + 2 * Real.sqrt (2 * R) * Kpz.alpha d s n) := by
  obtain ⟨g, hg, hb⟩ := Kpz.CurrentBound.mixed_input hd hJ hR hlam hJs hqH hq0 hqt M hO hO1 n hζ
  refine ⟨g, ?_, ?_⟩
  · simpa only [inner_colCoef] using hg
  · rw [inner_colCoefM1 hR, inner_colCoef]
    exact hb

end Kpz.Rows
