import Kpz.ThermalCurrent.VertexSweepSpin
import Kpz.ThermalCurrent.VertexBond

/-!
# Approximate invariance of the physical current multiplet

A current is a commutator of a bond and a spin. Combining the
Sutherland estimate for the bond with spin transport bounds the
part of a scattered current outside the original multiplet.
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

variable [NeZero d] {η : Bond d} {x : ℕ}

def currents (η : Bond d) (V : Rep G (Fin d)) (n x : ℕ) (a : Fin N) : Obs d n :=
  padL d 0 n x 2 (η.jcur2 (V.T a))

theorem currents_eq (hx : x+2 ≤ n) (V : Rep G (Fin d)) (b : Fin N) :
    currents η V n x b =
      Complex.I • adM (padL d 0 n x 2 η.h) (spins V (⟨x+1,hx⟩ : Fin n) b) := by
  rw [currents, Bond.jcur2, map_smul, map_sub, padL_mul hx,padL_mul hx,
    padL_loc hx 0 1 ⟨x+1,hx⟩ (by simp), ad_apply,spins]

theorem currents_site (α : Type) [Fintype α] [DecidableEq α]
    (hx : x+2 ≤ n) (V : Rep G (Fin d)) (b : Fin N) :
    siteHom α _ (currents η V n x b) =
      Complex.I • adM (siteHom α _ (padL d 0 n x 2 η.h))
        (siteHom α _ (spins V (⟨x+1,hx⟩ : Fin n) b)) := by
  rw [currents_eq hx]
  simp only [ad_apply,map_smul,map_sub,map_mul]

theorem current_of_spin {Y : Joint α d n} (hx : x+2 ≤ n)
    (hy : Multiplet (spins V (⟨x+1,hx⟩ : Fin n)) Y) :
    Multiplet (currents η V n x)
      (Complex.I • adM (siteHom α _ (padL d 0 n x 2 η.h)) Y) := by
  obtain ⟨B,rfl⟩ := hy
  refine ⟨B,?_⟩
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ad_mul,ad_eq_zero (aux_site_comm _ _).symm,Matrix.zero_mul,zero_add,
    currents_site α hx,mul_smul_comm]


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} {F : LaxData S ι}
    (h₁ : F.R1) (hs : 1 ≤ s) {B : FamilySize F}

def currentCost (η : Bond d) (B : FamilySize F) :=
  4 * (Real.sqrt B.lo)⁻¹ + 2 * ‖η.h‖ * coeffCost B * (cost S.V)^2

theorem currentCost_nonneg (η : Bond d) (B : FamilySize F) :
    0 ≤ currentCost η B := by
  have hc := coeffCost_nonneg B
  unfold currentCost
  positivity

theorem current_error (hb : B.Good s) (n : ℕ) (a : Fin N) :
    2 * (2 * scale F s) * ‖S.V.T a‖ +
      2 * ‖η.h‖ * ((1+2*(n:ℝ)) * (coeffCost B / s) * (cost S.V)^2 * ‖S.V.T a‖) ≤
    (currentCost η B * (1+2*(n:ℝ)) / s) * ‖S.V.T a‖ := by
  have h : scale F s ≤ (1+2*(n:ℝ))*((Real.sqrt B.lo)⁻¹ / s) :=
    (scale_le hb).trans (le_mul_of_one_le_left (by positivity) (by simp))
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _)) _).trans ?_
  unfold currentCost
  exact le_of_eq (by ring)

theorem sweep_current [Nonempty (ι s)] (he : η.h = toCfg S.h) (h₂ : F.R2)
    (hb : B.Good s) (hx : x+2 ≤ n) (b : Fin N) :
    let U := (laxGate F h₁ s hs 0).Ug (r:=n)
    ∃ Y : Joint (ι s) d n, Multiplet (currents η S.V n x) Y ∧
      ‖Uᴴ * siteHom _ _ (currents η S.V n x b) * U - Y‖ ≤
        (currentCost η B * (1+2*(n:ℝ)) / s) * ‖S.V.T b‖ := by
  let j : Fin n := ⟨x+1,hx⟩
  let D := siteHom (ι s) _ (padL d 0 n x 2 η.h)
  have hc : 0 ≤ coeffCost B / s := div_nonneg (coeffCost_nonneg B) (Nat.cast_nonneg _)
  obtain ⟨Y,hy,hs'⟩ := sweep_spin (lax_linear F h₁ hs n) (lax_valid F h₁ hs)
    hc (coefficient_comm hb) j b
  refine ⟨_,current_of_spin hx hy,?_⟩
  rw [currents_site _ hx,mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,Complex.norm_I,one_mul]
  have hd : ‖D‖ ≤ ‖η.h‖ := (norm_siteHom _ _).trans (Kpz.Experiment.norm_padL_le hx _ _)
  have hp : 0 ≤ scale F s := by unfold scale; positivity
  refine (ad_sweep_bound (laxGate F h₁ s hs 0).Ug_unitary.1).trans
    (le_trans ?_ (current_error (η:=η) hb n b))
  exact add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left (lax_bond F h₁ hs he h₂ hx) (by norm_num))
    ((norm_siteHom _ _).trans (spins_bound _ _ _)) (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hs' (norm_nonneg _) (by positivity))

end Turn
end Kpz.ThermalCurrent
