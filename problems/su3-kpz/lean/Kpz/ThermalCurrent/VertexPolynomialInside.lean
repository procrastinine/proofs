import Kpz.ThermalCurrent.VertexPolynomial
import Kpz.ThermalCurrent.VertexScattering
import Kpz.ThermalTransport.InsideControl

/-!
# Interior estimate for a polynomial gate

The sufficient sparse contraction applies at quadratic cost in the
number of selected sites. The physical state may have any inverse
temperature and the size of the gate may be scaled by a fixed factor.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

open Turn
variable [NeZero d] {η : Bond d} {s : ℕ} {σ B C K θ : ℝ} {L : ℕ}

def polynomialConstant (V : Rep G (Fin d)) (B C : ℝ) (L : ℕ) :=
  polyCost V B L * C * (3 * (4 * deg V))

omit [NeZero d] in
theorem polynomialConstant_nonneg (V : Rep G (Fin d)) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (L : ℕ) : 0 ≤ polynomialConstant V B C L := by
  have hh := polyCost_nonneg V hB L
  have hd := deg_nonneg V
  unfold polynomialConstant
  positivity

omit [NeZero d] in
theorem polynomial_scale (V : Rep G (Fin d)) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (L J : ℕ) (hs : 1 ≤ s) (hσ : 0 < σ) (hr : (s:ℝ) ≤ C * σ) :
    polyCost V B L / σ * ((↑(J+3:ℕ):ℝ)*(4*deg V)) ≤
      polynomialConstant V B C L * (1+(J:ℝ)) / s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hd := polyCost_nonneg V hB L
  have hv := deg_nonneg V
  have hq : polyCost V B L / σ ≤ polyCost V B L * C / s := by
    rw [div_le_div_iff₀ hσ hs',mul_assoc]
    exact mul_le_mul_of_nonneg_left hr hd
  have hz : (↑(J+3:ℕ):ℝ) ≤ 3*(1+(J:ℝ)) := by
    push_cast
    linarith [(Nat.cast_nonneg J : 0 ≤ (J:ℝ))]
  calc _ ≤ polyCost V B L * C / s * (3*(1+(J:ℝ))*(4*deg V)) := by
            exact mul_le_mul hq (mul_le_mul_of_nonneg_right hz (by positivity))
              (by positivity) (by positivity)
       _ = _ := by unfold polynomialConstant; ring

theorem polynomial_control [Nonempty α] (hr : Rotates R A V) (hu : Turn.Valid R.R)
    (hi : ∀ a, η.Conserves (V.T a)) (hs : 1 ≤ s) (hC : 0 ≤ C) (hσ : 0 < σ)
    (hratio : (s:ℝ) ≤ C * σ) (hb : ‖scaledPair A V σ‖ ≤ B)
    (hp : ∃ c : ℕ → ℂ, (∀ j ∈ range (L+1), ‖c j‖ ≤ B) ∧
      R.R = ∑ j ∈ range (L+1), c j • (scaledPair A V σ)^j)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hg : ∀ m : ℕ, K * ((1+m:ℕ):ℝ)^2 ≤ s → Gap R V m θ)
    {x : ℕ} (hx : x+2 ≤ n) (J : ℕ) (hsize : K * 4^2 * ((1+J:ℕ):ℝ)^2 ≤ s) :
    Control R (currents η V n x) (bondSites hx) J θ
      (polynomialConstant V B C L * (1+(J:ℝ)) / s) := by
  refine (polynomial_rules hr hu hσ hb hp).current_control hr hi hx
    (polynomial_scale V ((norm_nonneg _).trans hb) hC L J hs hσ hratio) hθ (hg (J+3) ?_)
  refine le_trans ?_ hsize
  rw [mul_assoc K,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hK
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [(Nat.cast_nonneg J : 0 ≤ (J:ℝ))]

end Sparse

open Turn Sparse

theorem polynomial_inside [NeZero d] {η : Bond d} {h : Two d} {B C K θ : ℝ}
    (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1) (L : ℕ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Rep G α} {R : Gate α d},
      Rotates R A V → Turn.Valid R.R → ∀ {s : ℕ} {σ : ℝ}, 1 ≤ s → 0 < σ → (s:ℝ) ≤ C * σ →
      ‖scaledPair A V σ‖ ≤ B →
      (∃ c : ℕ → ℂ, (∀ j ∈ range (L+1), ‖c j‖ ≤ B) ∧
        R.R = ∑ j ∈ range (L+1), c j • (scaledPair A V σ)^j) →
      (∀ m : ℕ, K * ((1+m:ℕ):ℝ)^2 ≤ s → Gap R V m θ) →
      ∀ β : ℝ, InsideBound η β (V.act v) R s D ρ 4 := by
  obtain ⟨D,ρ,hD,hρ,hρ',hh⟩ := inside_of_control he hi v
    (show 0 ≤ K*4^2 by positivity) (polynomialConstant_nonneg V hB hC L) hθ hθ' 2
  refine ⟨D,ρ,hD,hρ,hρ',?_⟩
  intro α _ _ _ A R hr hu s σ hs hσ hratio hb hp hg
  exact hh α R s hs (polynomial_control hr hu (invariant_conserves_basis he hi)
    hs hC hσ hratio hb hp hK hθ hg)

end Kpz.ThermalCurrent
