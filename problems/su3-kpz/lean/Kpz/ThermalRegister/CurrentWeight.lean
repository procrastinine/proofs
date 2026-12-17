import Kpz.ThermalRegister.CurrentLifted

/-!
# The static weight and the two marked pairings

The lower bound on the spin variance keeps the coefficient of
the static overlap away from zero. Each pairing on the stationary
space is reduced to a local estimate on the physical block.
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


variable {Λ χ C B : ℝ} {b J : ℂ} {f : Mat α →L[ℂ] ℂ}

def staticWeight (P : Quadratic V α s h₀) (l : ℝ) : ℝ :=
  l * G.Cadj * variance P / (2*(s:ℝ)^2)

omit [NeZero d] [Nonempty α] in
lemma static_lower (P : Quadratic V α s h₀) {l : ℝ} (hl : 0 ≤ l)
    (hN : 0 < N) (hs : 1 ≤ s) (hg : (s:ℝ)^2 ≤ 2*N*variance P) :
    l * G.Cadj / (4*N) ≤ ‖(staticWeight P l:ℂ)‖ := by
  have hp := G.Cadj_pos
  have hq := variance_nonneg P
  rw [staticWeight,Complex.norm_of_nonneg (by positivity),div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hl hp.le)]

private lemma static_factor {l r M a : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) :
    l*r*Λ^3 * (a*M/(2*(Λ*r)^3)) = l*a*M/(2*r^2) := by field_simp

lemma tested_spin {l D : ℝ} (hΛ : 0 < Λ) (hs : 1 ≤ s) (hl : 0 ≤ l) (X : P.isotype)
    (hf : ‖f X.val - (multiplier P (Λ*s):ℂ) * J‖ ≤ D) :
    ‖(staticWeight P l:ℂ) * J - tested H f (l*(s:ℝ)^2*Λ^3) (scaled H (s:ℝ)⁻¹ X)‖ ≤
      l*s*Λ^3 * D := by
  have hr : 0 < (s:ℝ) := by positivity
  have hk : l*(s:ℝ)^2*Λ^3*(s:ℝ)⁻¹ = l*s*Λ^3 := by field_simp
  have hw : staticWeight P l = l*s*Λ^3 * multiplier P (Λ*s) :=
    (static_factor hΛ hr).symm
  rw [tested_scaled,hk,hw,Complex.ofReal_mul,mul_assoc,← mul_sub,norm_mul,
    Complex.norm_of_nonneg (by positivity),norm_sub_rev]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

private lemma pair_factor {l r : ℝ} (hl : 0 < l) (hΛ : 0 < Λ) (hr : 0 < r) :
    l⁻¹/χ*r^2*Λ^3 * (l/r/(Λ*r)^2) = Λ/r/χ := by
  by_cases hχ : χ = 0
  · simp [hχ]
  field_simp

lemma tested_pair (hΛ : 1 ≤ Λ) (hs : 1 ≤ s) (hsize : Λ^2 ≤ s)
    (hχ : 0 < χ) (X : P.isotype) (hf : ‖f X.val - (χ:ℂ)*b‖ ≤ B) :
    ‖tested H f ((law η β S).c⁻¹/χ*(s:ℝ)^2*Λ^3)
      (scaled H ((law η β S).c/s/(Λ*s)^2) X) - ((Λ/s:ℝ):ℂ)*b‖ ≤ B/χ/Λ := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  have hr : 0 < (s:ℝ) := by positivity
  have hk : ((Λ/s:ℝ):ℂ)*b = ((Λ/s/χ:ℝ):ℂ)*((χ:ℂ)*b) := by
    rw [← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ hχ.ne']
  rw [tested_scaled,pair_factor (law η β S).cpos hl hr,hk,← mul_sub,norm_mul,
    Complex.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans
    (Band.paired hΛ hs' hsize hχ.le ((norm_nonneg _).trans hf))

end Kpz.ThermalRegister.Response
