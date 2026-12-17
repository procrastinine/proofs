import Kpz.ThermalCurrent.VertexPrefix
import Kpz.ThermalCurrent.VertexSpinSpan

/-!
# Approximate invariance of a spin multiplet over a full interval

The local error remains linear in the interval length. Removing all
gates after the insertion and commuting the insertion through
earlier gates controls this growth in operator norm.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

variable [NeZero d] [Nonempty α]

theorem sweep_spin
    (h : LinearGate V H c (R.Rg (r:=n))) (hz : ∀ i : Fin n, Valid (R.Rg i))
    (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (j : Fin n) (b : Fin N) :
    ∃ Y : Joint α d n, Multiplet (spins V j) Y ∧
      ‖R.Ugᴴ * siteHom α _ (spins V j b) * R.Ug - Y‖ ≤
        (1+2*(n:ℝ)) * ε * (cost V)^2 * ‖V.T b‖ := by
  obtain ⟨Y,hy,he⟩ := h.one_spin hz hε hc j b
  have hd := spin_trim R hz j (V.T b) (fun i hij => h.gate_bound hc i j hij)
  refine ⟨Y,hy,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hd he).trans ?_)⟩
  have hj : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast j.isLt.le
  have hv := cost_nonneg V
  calc _ ≤ 2 * ‖V.T b‖ * (n * (ε * cost V * cost V)) + ε * cost V ^ 2 * ‖V.T b‖ := by
            gcongr
       _ = _ := by ring

theorem ad_sweep_bound {U D B Y : Joint α d n} (hu : Uᴴ * U = 1) :
    ‖Uᴴ * adM D B * U - adM D Y‖ ≤
      2 * ‖Uᴴ * D * U - D‖ * ‖B‖ + 2 * ‖D‖ * ‖Uᴴ * B * U - Y‖ := by
  have hc : Uᴴ * adM D B * U = adM (Uᴴ * D * U) (Uᴴ * B * U) := by
    simp only [ad_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,← Matrix.mul_assoc U Uᴴ,mul_eq_one_comm.mp hu,
      Matrix.one_mul,Matrix.one_mul]
  have he : Uᴴ * adM D B * U - adM D Y =
      adM (Uᴴ * D * U - D) (Uᴴ * B * U) + adM D (Uᴴ * B * U - Y) := by
    rw [hc,map_sub,ad_apply (_ - _)]
    simp only [ad_apply,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add
    ((ad_bound _ _).trans (mul_le_mul_of_nonneg_left (sandwich_norm hu B) (by positivity)))
    (ad_bound _ _))

end Turn
end Kpz.ThermalCurrent
