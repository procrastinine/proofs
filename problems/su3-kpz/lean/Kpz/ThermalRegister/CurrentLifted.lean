import Kpz.ThermalRegister.CurrentScales

/-!
# Lifted spin and source estimates

The physical spin and the suffix series solve two approximate
equations with the same transition. These estimates pass both
equations to the stationary weighted space.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d₀ d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d₀)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀} {F : P.Register d u}
    {Q ρ : Mat α} {L : Law} {z : ℂ}

variable [Nonempty α] {S : Scale (Z η β)}
    (hQ : Q ∈ P.isotype)
    (H : F.Equilibrium η β (law η β S) ρ)
    (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h₀ u)


def scaled (a : ℝ) (X : P.isotype) : P.Space ρ :=
  ((a / Real.sqrt (Fintype.card α):ℝ):ℂ) • P.realize H.bounds X

lemma tested_scaled (a b : ℝ) (f : Mat α →L[ℂ] ℂ) (X : P.isotype) :
    tested H f a (scaled H b X) = ((a*b:ℝ):ℂ) * f X.val := by
  rw [scaled,tested_apply,H.read_repr]

variable {T : P.Space ρ →ₗ[ℂ] P.Space ρ}
    (hT : ∀ x, H.read (T x) = F.series η β (law η β S) z (H.read x))

include hT in
lemma lifted_spin (X : P.isotype) {a b : ℝ} {a₀ : ℂ} (ha : 0 ≤ a)
    (hb : ‖(u:ℂ)^2 • (X.val - F.series η β (law η β S) z X.val) - a₀ • X.val‖ ≤ b) :
    ‖((u^2:ℝ):ℂ) • (scaled H a X - T (scaled H a X)) - a₀ • scaled H a X‖ ≤ 2*a*b := by
  rw [scaled,map_smul,← smul_sub,smul_comm ((u^2:ℝ):ℂ),smul_comm a₀,← smul_sub]
  apply weighted_scaled H _ ha
  rw [map_sub,map_smul,map_smul,map_sub,hT,H.read_repr,Complex.ofReal_pow]
  exact hb

private lemma scale_source {X : Type} [AddCommGroup X] [Module ℂ X]
    {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (D s : ℝ) (x y : X) (T : X →ₗ[ℂ] X) :
    ((s⁻¹ / D:ℝ):ℂ) • x -
      ((u^2:ℝ):ℂ) • (((c/s/u^2/D:ℝ):ℂ) • y - T (((c/s/u^2/D:ℝ):ℂ) • y)) =
      - (((c/s/D:ℝ):ℂ) • ((y - T y) - ((c⁻¹:ℝ):ℂ) • x)) := by
  have h₁ : (u^2:ℝ) * (c/s/u^2/D) = c/s/D := by
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
  have h₂ : c/s/D * c⁻¹ = s⁻¹/D := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_inv_cancel₀ hc.ne',one_div]
  rw [map_smul,← smul_sub,smul_smul,← Complex.ofReal_mul,h₁,
    smul_sub _ (y - T y),smul_smul,← Complex.ofReal_mul,h₂,neg_sub]

include hT in
lemma lifted_source (X Y : P.isotype) (hu : 0 < u) {b : ℝ}
    (hb : ‖Y.val - F.series η β (law η β S) z Y.val -
      (((law η β S).c⁻¹:ℝ):ℂ) • X.val‖ ≤ b) :
    ‖scaled H (s:ℝ)⁻¹ X - ((u^2:ℝ):ℂ) •
        (scaled H ((law η β S).c/s/u^2) Y - T (scaled H ((law η β S).c/s/u^2) Y))‖ ≤
      2*((law η β S).c/s)*b := by
  rw [scaled,scaled,scale_source (law η β S).cpos hu,norm_neg]
  apply weighted_scaled H _ (div_nonneg (law η β S).cpos.le (by positivity))
  rw [map_sub,map_sub,map_smul,hT,H.read_repr,H.read_repr]
  exact hb

end Kpz.ThermalRegister.Response
