import Kpz.ThermalRegister.ArcSpin
import Kpz.ThermalRegister.RisingVertex
import Kpz.ThermalTransport.InsideControl
import Kpz.ThermalCurrent.VertexScattering

/-!
# Thermal interior estimate for a ladder of quadratic gates

For sufficiently large fixed ratios of rapidity to width, the contraction
of the one-site spin persists through a bounded support and all sparse
increments. The constants may depend on this ratio and the physical site.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

open Kpz.ThermalVertex Kpz.ThermalRegister Kpz.ThermalTransport Kpz.ThermalState
open Kpz.Rows.Finite ShortRoot Turn

variable [NeZero d] [Nonempty α] {Λ : ℝ} {m J : ℕ}

def spreadCost (V : Rep G (Fin d)) (h : ℝ) (m : ℕ) :=
  (2*partCost V h + 2*skewCost V h + 1) * ((m+2:ℝ)*localRadius V h)

lemma spreadCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) (m : ℕ) :
    0 ≤ spreadCost V h m := by
  have hp := partCost_one hv hh
  have ht := skewCost_nonneg hv hh
  have hg := (show 0 ≤ 4*baseRadius V h by have := baseRadius_pos V h; positivity).trans
    (localRadius_ge hv hh)
  unfold spreadCost
  positivity

def gapCost (V : Rep G (Fin d)) (h Λ : ℝ) (m : ℕ) :=
  rotationCost V h * (m+2:ℝ)^2 / (allowance G Λ/2)

omit [NeZero d] in
lemma gapCost_nonneg (hv : 0 < V.cT) (hh : 0 < h) (b : Fin N)
    (hΛ : 0 < Λ) (m : ℕ) : 0 ≤ gapCost V h Λ m := by
  have hp := rotationCost_nonneg hv hh
  have ha := allowance_pos b G hΛ
  unfold gapCost
  positivity

lemma support_cost (hv : 0 < V.cT) (hh : 0 < h) (m J s : ℕ) :
    (s:ℝ)⁻¹ * (2*partCost V h + 2*skewCost V h + 1) *
      ((↑(J+(m+1):ℕ):ℝ)*localRadius V h) ≤ spreadCost V h m * (1+J:ℝ) / s := by
  have hp := partCost_one hv hh
  have ht := skewCost_nonneg hv hh
  have hg := (show 0 ≤ 4*baseRadius V h by have := baseRadius_pos V h; positivity).trans
    (localRadius_ge hv hh)
  calc
    _ ≤ (s:ℝ)⁻¹ * (2*partCost V h + 2*skewCost V h + 1) *
        (((m+2:ℝ)*(1+J))*localRadius V h) := by
      gcongr
      push_cast
      nlinarith [(Nat.cast_nonneg J : 0 ≤ (J:ℝ)),(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    _ = _ := by unfold spreadCost; ring

omit [NeZero d] in
lemma spin_size (hv : 0 < V.cT) (hh : 0 < h) (b : Fin N) (hΛ : 0 < Λ)
    (hs : gapCost V h Λ m * ((1+J:ℕ):ℝ)^2 ≤ s) :
    rotationCost V h * (1+(↑(J+(m+1):ℕ):ℝ))^2 ≤ allowance G Λ / 2 * s := by
  have ha := allowance_pos b G hΛ
  have ht := rotationCost_nonneg hv hh
  rw [gapCost,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (s:ℝ)] at hs
  refine le_trans ?_ hs
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ ht
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [(Nat.cast_nonneg J : 0 ≤ (J:ℝ)),(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

theorem adjoint_control (hv : 0 < V.cT) (hV : SingleSpin V) (hk : SpinSkew V) (b : Fin N)
    (hs : 1 ≤ s) (hΛ : 0 < Λ) (hr : Rapid V s h (Λ*s))
    (hz : (s:ℝ)^2 ≤ 2*N*Response.variance P) (hc : P.Cubic)
    {X : Fin N → Obs d n} {B : Finset (Fin n)} (ha : Adjoint V X)
    (hx : ∀ i, OnSites B (X i)) (hb : B.card ≤ m)
    (hsize : gapCost V h Λ m * ((1+J:ℕ):ℝ)^2 ≤ s) :
    Control (P.gate (Λ*s)) X B J (1-allowance G Λ/2) (spreadCost V h m * (1+J:ℝ) / s) := by
  have hu : (s:ℝ) ≤ Λ*s := by
    have ht := hr.large
    unfold width at ht
    linarith [P.pos,(Nat.cast_nonneg s : 0 ≤ (s:ℝ))]
  have hθ : 0 ≤ 1-allowance G Λ/2 := by
    unfold allowance
    linarith [min_le_left (1/2:ℝ) (G.Cadj/(192*N*Λ^2))]
  let hR : SpinRotation (P.gate (Λ*s)) V := ⟨P.T,P.hermT,P.rotate _⟩
  have hgap : Gap (P.gate (Λ*s)) V (J+(m+1)) (1-allowance G Λ/2) :=
    P.spin_gap hv hV b hs hΛ hr hz hc (spin_size hv P.pos b hΛ hsize)
  have hμ := support_cost hv P.pos m J s
  let H := P.localRules hv hk hs hu
  exact H.control_le hR ha hx hb hμ hθ hgap

theorem ladder_inside (T : Ladder V h)
    (hv : 0 < V.cT) (hV : SingleSpin V) (hk : SpinSkew V) (b : Fin N)
    {η : Bond d} {H : Two d} (he : η.h = toCfg H) (hi : Invariant V H)
    (v : Fin N → ℝ) (hΛ : 0 < Λ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ s : ℕ, 1 ≤ s → Rapid V s h (Λ*s) → ∀ β : ℝ,
        InsideBound η β (V.act v) ((T.register s).gate (Λ*s)) s D ρ 4 := by
  have hh := (T.register 1).pos
  have hθ : 0 ≤ 1-allowance G Λ/2 := by
    unfold allowance
    linarith [min_le_left (1/2:ℝ) (G.Cadj/(192*N*Λ^2))]
  have ht : 1-allowance G Λ/2 < 1 := by linarith [allowance_pos b G hΛ]
  obtain ⟨D,ρ,hD,hρ,hρ',hh'⟩ := inside_of_control he hi v
    (gapCost_nonneg hv hh b hΛ 2) (spreadCost_nonneg hv hh 2) hθ ht 2
  refine ⟨D,ρ,hD,hρ,hρ',?_⟩
  intro s hs hr
  refine hh' _ _ s hs ?_
  intro n x hx J hsize
  exact (T.register s).adjoint_control hv hV hk b hs hΛ hr
    (Response.register_variance T s) (T.register_cubic s)
    (current_adjoint (invariant_conserves_basis he hi) hx)
    (current_support η V hx) (bondSites_card hx).le hsize

end Kpz.ThermalCurrent.Quadratic
