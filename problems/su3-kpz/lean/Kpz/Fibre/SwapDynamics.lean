import Kpz.Fibre.Fields
import Kpz.Rows.SwapRowK
import Kpz.Fibre.Overlap

/-!
# The fibre dynamics of the permutation chain

The fibre dynamics, its spectral projections and the fibre form of lem:ward are those of
`Kpz/Fibre/Dynamics.lean` and `Kpz/Fibre/Fields.lean` at the swap bond:
`(swapBond d).Uf t k`, `(swapBond d).Pk k`, `(swapBond d).uGroup_Uf`, `(swapBond d).inner_Uf`.
This file states the facts specific to the permutation chain:

* `xk_swap`: the fibre `x_k` of the general current is the fibre `Kpz.Fibre.xk q k` of the current
  of eq:current;
* `Tf_Uf`, `Tf_Pk`: the fibre rows `T_{s,u}(k) = (symGate s u).Tf k` of every rapidity commute with the
  fibre dynamics and with its spectral projections (lem:row-K in the fibre);
* `inner_xk_Uf`, `tendsto_weak_deriv_ek`, `ward_fib`: the general statements written with
  `Kpz.Fibre.xk`; `ward_fib` is the Ward part of prop:window for the rows `T_s(k)`, the hypothesis
  of `Kpz.Fibre.window_fib`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Inputs Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The fibre `x_k` of the current of the swap bond is the fibre of the current of
eq:current. -/
theorem xk_swap (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : (swapBond d).xk q k = xk q k := by
  unfold Bond.xk Kpz.Fibre.xk; rw [xv_swap]

/-- lem:row-K in the fibre: the fibre rows (every rapidity) commute with the fibre dynamics. -/
theorem Tf_Uf (s : ℕ) (u t k : ℝ) :
    (symGate (d := d) s u).Tf k * (swapBond d).Uf t k = (swapBond d).Uf t k * (symGate s u).Tf k :=
  fibOp_comm ((swapBond d).fibred_U t k)
    (by rw [(swapBond d).adjoint_U]; exact (swapBond d).fibred_U (-t) k)
    (ContinuousLinearMap.ext fun v => Trow_U s u t v)

/-- The rows of every rapidity commute with the spectral projections of the fibre dynamics
(lem:row-K). -/
theorem Tf_Pk (s : ℕ) (u k : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    (symGate (d := d) s u).Tf k * (swapBond d).Pk k B = (swapBond d).Pk k B * (symGate s u).Tf k :=
  (swapBond d).Pk_comm k (fun t => Tf_Uf s u t k) hB

/-- `⟨x_k, U_t(k) x_k⟩ = Σ_m e^{-ikm} ⟨𝗑, U_t 𝖲^m 𝗑⟩`. -/
theorem inner_xk_Uf (k t : ℝ) :
    ⟪xk q k, (swapBond d).Uf t k (xk q k)⟫_ℂ = (swapBond d).phi (xv q) (xv q) k t := by
  rw [← xk_swap, ← xv_swap]; exact (swapBond d).inner_xk_Uf (swap_conserves q) k t

/-- **lem:ward in the fibre, weak form**: for every `a ∈ 𝒦_f`,
`⟨a, U_t(k) e_k - e_k⟩ / t → (e^{-ik} - 1) ⟨a, x_k⟩` as `t → 0`. -/
theorem tendsto_weak_deriv_ek (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ)
    (a : Kf d) :
    Tendsto (fun t : ℝ => ⟪a, (swapBond d).Uf t k (ek q k) - ek q k⟫_ℂ / t) (𝓝[≠] 0)
      (𝓝 (ck k * ⟪a, xk q k⟫_ℂ)) := by
  rw [← xk_swap]; exact (swapBond d).tendsto_weak_deriv_ek (swap_conserves q) hqH hq0 hq k a

/-- **lem:ward in the fibre**: `t ↦ U_t(k) e_k` is differentiable at `0` in norm with derivative
`(e^{-ik} - 1) x_k = i c_k x_k`, i.e. `K(k) e_k = c_k x_k`, for every `k`. -/
theorem hasDerivAt_Uf_ek (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    HasDerivAt (fun t : ℝ => (swapBond d).Uf t k (ek q k)) (ck k • xk q k) 0 := by
  rw [← xk_swap]; exact (swapBond d).hasDerivAt_Uf_ek (swap_conserves q) hqH hq0 hq k

/-- **The Ward part of prop:window** for the rows `T_s(k)`: for every spectral resolution `P`
of the fibre dynamics at `k`, `D_k ‖P[-v,v](x_k - T_s(k)x_k)‖ ≤ v ‖e_k - T_s(k)e_k‖`. -/
theorem ward_fib (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {k : ℝ}
    {P : Set ℝ → (Kf d →L[ℂ] Kf d)} (hS : SpecRes (fun t : ℝ => (swapBond d).Uf t k) P)
    (s : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Dk k * ‖P (Set.Icc (-v) v) (xk q k - (symGate s 0).Tf k (xk q k))‖
      ≤ v * ‖ek q k - (symGate s 0).Tf k (ek q k)‖ := by
  rw [← xk_swap]
  exact (swapBond d).ward_fib (swap_conserves q) hqH hq0 hq hS (fun t => Tf_Uf s 0 t k) hv

end Kpz.Fibre
