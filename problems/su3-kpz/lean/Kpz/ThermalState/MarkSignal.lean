import Kpz.ThermalState.MarkResponse

/-!
# From finite Gibbs intervals to a delayed thermal response

A finite test may depend on both box edges. Once the two sides
of the marked interval separate, the only term extending to
arbitrarily large positive separation is a delayed observation
in the free right half-line. All other terms have a summable
bound in terms of the marked width.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable {C D : ℝ} {k p : ℕ} {A : Mark → ℂ} {B : Mark → ℤ → ℂ}
    {l r : ℕ → ℕ}

theorem free_signal_limit (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ)
    (F : ∀ j, Obs d j →ₗ[ℂ] ℂ) (S : Scale (Z η β))
    (T : ℕ → ∀ j, Obs d j →ₗ[ℂ] ℂ) (n : ℤ)
    (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ha : ∀ m, ‖A m‖ ≤ C * (Mark.width m:ℝ)^k)
    (hb : ∀ m n, -(Mark.left m:ℤ) ≤ n → n < Mark.endpoint m →
      ‖B m n‖ ≤ D * (Mark.width m:ℝ)^p)
    (hf : ∀ j (Q : Obs d j), 0 ≤ Q → ntr Q = 1 → SpinInvariant V Q → ‖F j Q‖ ≤ 1)
    (hs : ∀ᶠ t in atTop, ∀ m, Mark.left m ≤ l t → Mark.right m ≤ r t →
      T t (Mark.ambient η β (l t) (r t) m).len (Mark.ambient η β (l t) (r t) m).mat =
        Mark.response η β F A B (r t) m n) :
    Tendsto (fun t => T t (l t+r t+2) (freeState η β (l t+r t+2))) atTop
      (𝓝 ((law η β S).early B n +
        ((law η β S).carrier A ha).signal (output η β F) n)) := by
  rw [← Law.signal_split _ ha hd hb (output_bound he hi β F hf)]
  obtain ⟨u,hu⟩ := eventually_atTop.1 (hs.and (hr.eventually (eventually_ge_atTop n.toNat)))
  have h₁ := hl.comp (tendsto_add_atTop_nat u)
  have h₂ := hr.comp (tendsto_add_atTop_nat u)
  apply (tendsto_add_atTop_iff_nat u).mp
  refine free_mark_limit η β S (fun t => T (t+u)) (k := k+p) h₁ h₂ (add_nonneg hc hd) ?_ ?_
  · intro t m hm hm'
    obtain ⟨hs',hr'⟩ := hu (t+u) (by omega)
    rw [hs' m hm hm']
    exact Mark.response_bound he hi β F hc hd ha hb hf (by omega) m
  · intro m
    refine ((Mark.response_tendsto η β F A B m n).comp h₂).congr' ?_
    filter_upwards [h₁.eventually (eventually_ge_atTop (Mark.left m)),
      h₂.eventually (eventually_ge_atTop (Mark.right m))] with t hm hm'
    exact ((hu (t+u) (by omega)).1 m hm hm').symm

end Kpz.ThermalState.Block
