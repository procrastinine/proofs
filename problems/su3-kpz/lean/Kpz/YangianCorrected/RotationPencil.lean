import Kpz.YangianCorrected.RegisterPencil
import Kpz.YangianCorrected.PhysicalSymbol

/-!
# Eliminating the large register term in the exchange equation

Conservation at level zero changes the leading operator into a
physical spin. The resulting three equations have bounded coefficients
on an interval of fixed size.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [Ring A] [Algebra ℂ A] {s : ℕ}

lemma pencil_cartesian {P : PowerSeries A} {q u v : Triple A}
    (h : ∀ a, pencil (q a) (u a) * P = P * pencil (q a) (v a)) (i : Fin 3) :
    pencil (cartesian q i) (cartesian u i) * P =
      P * pencil (cartesian q i) (cartesian v i) := by
  have hc (x y : A) (c : ℂ) : pencil (c • x) (c • y) = c • pencil x y := by
    rw [pencil,pencil,C_scaled,C_scaled,mul_smul_comm,smul_add]
  have ha (x y z w : A) : pencil (x+y) (z+w) = pencil x z + pencil y w := by
    rw [pencil,pencil,pencil,map_add,map_add,mul_add];abel
  have hs (x y z w : A) : pencil (x-y) (z-w) = pencil x z - pencil y w := by
    rw [pencil,pencil,pencil,map_sub,map_sub,mul_sub];abel
  rw [cartesian,cartesian,cartesian,hc,hc,smul_mul_assoc,mul_smul_comm]
  fin_cases i <;> simp [axes,← neg_smul,ha,hs,hc,add_mul,mul_add,
    sub_mul,mul_sub,h]

lemma regular_swap {P : PowerSeries A} {T Q W Z : A}
    (hs : 0 < s) (hr : Commute (C (T + Q)) P)
    (he : pencil (slope s • T) (Complex.I • Z + Complex.I • Z -
          (Complex.I • W + Complex.I • W)) * P =
      P * pencil (slope s • T) (Complex.I • Z + Complex.I • Z +
          (Complex.I • W + Complex.I • W))) :
    pencil Q ((s:ℂ)⁻¹ • (W-Z)) * P =
      P * pencil Q ((s:ℂ)⁻¹ • (-(Z+W))) := by
  apply smul_right_injective (PowerSeries A) (slope_ne hs)
  have hi : slope s * (s:ℂ)⁻¹ = Complex.I + Complex.I := by
    have hh : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    unfold Braid.slope
    field_simp
    ring
  replace hr := hr.eq
  simp only [pencil,map_add,map_sub,map_neg,C_scaled,smul_add,smul_sub,smul_neg,
    mul_smul_comm,smul_mul_assoc,smul_smul,hi,add_smul,mul_neg,
    add_mul,mul_add,sub_mul,mul_sub] at hr he ⊢
  linear_combination (norm := module) (slope s) • hr - he

lemma reduced_equation {P : PowerSeries A} {T Q Z : Cartesian A}
    (hs : 0 < s)
    (h : Sends (basis T + basis Q) (Braid.slope s • basis T)
      (-double Z + twist (basis T) (basis Q))
      (-double Z - twist (basis T) (basis Q)) P) (i : Fin 3) :
    pencil (Q i) ((s:ℂ)⁻¹ • (cross T Q i - Z i)) * P =
      P * pencil (Q i) ((s:ℂ)⁻¹ • (-(Z i + cross T Q i))) := by
  have hb (a : Axis) :
      pencil (basis Q a) ((s:ℂ)⁻¹ • (basis (cross T Q) a - basis Z a)) * P =
        P * pencil (basis Q a) ((s:ℂ)⁻¹ • (-(basis Z a + basis (cross T Q) a))) := by
    apply regular_swap hs (h.stable a)
    simpa only [← double_cross, double,level,Pi.add_apply,Pi.sub_apply,
      Pi.neg_apply,Pi.smul_apply,neg_smul,← neg_add,neg_neg,sub_neg_eq_add,
      sub_eq_add_neg] using h.swap a
  have hd (c : ℂ) (u v : Cartesian A) :
      basis (c • (u - v)) = fun a => c • (basis u a - basis v a) := by
    funext a
    cases a <;> simp [basis,smul_comm Complex.I c,smul_sub,smul_add] <;> abel
  have he (c : ℂ) (u v : Cartesian A) :
      basis (c • (-(u + v))) = fun a => c • (-(basis u a + basis v a)) := by
    funext a
    cases a <;> simp [basis,smul_comm Complex.I c,smul_sub,smul_add] <;> abel
  have hg := pencil_cartesian (q:=basis Q)
    (u:=basis ((s:ℂ)⁻¹ • (cross T Q-Z))) (v:=basis ((s:ℂ)⁻¹ • (-(Z+cross T Q))))
    (P:=P) (by rw [hd,he];exact hb) i
  simpa only [cartesian_basis,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] using hg

variable {α : Type} [Fintype α] [DecidableEq α]

def jointAux (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :=
  auxHom (SymIdx 2 s) α ∘ spin s

def jointQ (s : ℕ) (Q : Cartesian (Mat α)) := siteHom (SymIdx 2 s) α ∘ Q

lemma mapped_basis {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (Q : Cartesian A) :
    basis (f ∘ Q) = f ∘ basis Q := by
  funext a
  cases a <;> simp [basis]

theorem exchanges {M : ℕ → Block (Mat α)} {Q Z : Cartesian (Mat α)}
    (hs : 0 < s) (h : Solution (basis Q) (-double Z) M) (i : Fin 3) :
    pencil (jointQ s Q i)
        ((s:ℂ)⁻¹ • (cross (jointAux α s) (jointQ s Q) i - jointQ s Z i)) * formal M s =
      formal M s * pencil (jointQ s Q i)
        ((s:ℂ)⁻¹ • (-(jointQ s Z i + cross (jointAux α s) (jointQ s Q) i))) := by
  refine reduced_equation hs ?_ i
  have he : basis (jointAux α s) = regSpin α s := by
    rw [jointAux,mapped_basis,spin,basis_cartesian];rfl
  have hh : -double (jointQ s Z) = sitSpin s (-double Z) := by
    rw [jointQ,double,level,mapped_basis]
    funext a
    simp [sitSpin,double,level]
  rw [he,hh,jointQ,mapped_basis]
  exact formal_sends h hs

end Kpz.Yangian.Corrected.Symmetric.Rotation

