import Kpz.ThermalCurrent.VertexScattering
import Kpz.ThermalCurrent.FamilyGap

/-!
# Local rules for a rational Lax family

At zero rapidity, the two eigenvalues give a skew unitary whose
register coefficients are scaled generators. The quadratic lower
bound on the normalizing factor yields a local cost linear in the
number of active sites and inversely proportional to s.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

namespace Sparse

open Turn Filter

variable [NeZero d] {η : Bond d} {B : FamilySize F} {J x : ℕ} {θ : ℝ}

def localRate (F : LaxData S ι) (s : ℕ) :=
  scale F s * |F.κX| * d * Turn.cost S.V

omit [NeZero d] in
theorem localRate_nonneg (F : LaxData S ι) (s : ℕ) : 0 ≤ localRate F s := by
  have h := cost_nonneg S.V
  unfold localRate scale
  positivity

theorem lax_rules [Nonempty (ι s)] :
    Rules (laxGate F h₁ s hs 0) (F.aux s) (2*deg S.V) (localRate F s) := by
  let z : ℂ := (scale F s : ℂ) * Complex.I * F.κX
  let c : ℂ := (scale F s : ℂ) * Complex.I * F.c s
  have hl : ∀ n, Linear (F.aux s) S.V z c ((laxGate F h₁ s hs 0).Rg (r:=n)) :=
    lax_linear F h₁ hs
  have h := rules (lax_rotates F h₁ hs 0) hl (lax_valid F h₁ hs)
  have h₀ : 0 ≤ scale F s := by unfold scale; positivity
  unfold z at h
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg h₀,
    Complex.norm_real,Real.norm_eq_abs] at h
  exact h

variable {F}

def localConstant (B : FamilySize F) :=
  1 + (Real.sqrt B.lo)⁻¹ * |F.κX| * d * Turn.cost S.V * (3 * (2*deg S.V))

omit [NeZero d] in
theorem localConstant_pos (B : FamilySize F) : 0 < localConstant B := by
  have h₁ := cost_nonneg S.V
  have h₂ := deg_nonneg S.V
  unfold localConstant
  positivity

omit [NeZero d] in
theorem local_small (hb : B.Good s) (J : ℕ) :
    localRate F s * ((↑(J+3:ℕ):ℝ)*(2*deg S.V)) ≤ localConstant B * (1+(J:ℝ)) / s := by
  have hd := deg_nonneg S.V
  have hc := cost_nonneg S.V
  have hz : (↑(J+3:ℕ):ℝ) ≤ 3*(1+(J:ℝ)) := by
    push_cast
    linarith [(Nat.cast_nonneg J : 0 ≤ (J:ℝ))]
  unfold localRate localConstant
  calc _ ≤ (Real.sqrt B.lo)⁻¹ / s * |F.κX| * d * Turn.cost S.V *
              (3*(1+(J:ℝ))*(2*deg S.V)) := by
             gcongr
             exact scale_le hb
       _ = ((Real.sqrt B.lo)⁻¹ * |F.κX| * d * Turn.cost S.V * (3 * (2*deg S.V))) *
            (1+(J:ℝ)) / s := by ring
       _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

theorem lax_control [Nonempty (ι s)] (hi : ∀ a, η.Conserves (S.V.T a))
    (hb : B.Good s) (hx : x+2 ≤ n) (hθ : 0 ≤ θ)
    (hgap : Gap (laxGate F h₁ s hs 0) S.V (J+3) θ) :
    Control (laxGate F h₁ s hs 0) (currents η S.V n x) (bondSites hx) J θ
      (localConstant B * (1+(J:ℝ)) / s) :=
  (lax_rules F h₁ hs).current_control (lax_rotates F h₁ hs 0)
    hi hx (local_small hb J) hθ hgap

end Sparse
end Kpz.ThermalCurrent
