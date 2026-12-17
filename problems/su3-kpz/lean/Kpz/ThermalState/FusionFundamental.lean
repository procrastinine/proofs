import Kpz.ThermalState.FusionPrincipal

/-!
# Normalization of the physical source and the fundamental Green function
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def massFactor (a : Jet.Plane d) (n : ℕ) : ℝ := size d n + amplitude a

lemma massFactor_eq (a : Jet.Plane d) (n : ℕ) :
    massFactor a n = ((n:ℝ)+1+d-height a)*(n+1+height a) := by
  unfold massFactor size amplitude
  ring

lemma mass_complement (a : Jet.Plane d) (n : ℕ) :
    (massFactor a n:ℂ)*(1-(base (a,n):ℂ)) = (size d n:ℂ) := by
  have he := base_odds a n
  have hs : (size d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos _ _).ne'
  have hh := congrArg (fun x => (size d n:ℂ)*x) he
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ hs,one_mul] at hh
  rw [massFactor,Complex.ofReal_add,add_mul,hh]
  ring

lemma restore (X : Layers d) (a : Jet.Plane d) (n : ℕ) (z : ℂ) :
    (massFactor a n:ℂ)*reduced d (view (weighted X) a) n z = view X a n z := by
  have hs : (size d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos _ _).ne'
  rw [reduced,view,weighted,map_smul,smul_eq_mul,←mul_div_assoc,←mul_assoc,
    mass_complement,mul_div_cancel_left₀ _ hs]
  rfl

/-- The rational continuation of 2π times the fundamental Green function. -/
def fundamental (a : Jet.Plane d) : ScalarField :=
  fun n z => (massFactor a n:ℂ)*reduced d (view (seed d) a) n z

lemma fundamental_real (a : Jet.Plane d) (n : ℕ) (u : ℝ) :
    fundamental a n u = (2 * π * green d (height a) 0 (n+1) u : ℝ) := by
  have hs : (size d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos _ _).ne'
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [fundamental,reduced,view_seed_real,poleProduct_eq,poleProduct_eq,
    massFactor_eq,green,rational,ite_eq_left rfl,mul_one,denominator,denominator]
  have he : (axis n a:ℂ) = n+1+(height a:ℂ) := by unfold axis height;push_cast;ring
  push_cast
  rw [he]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem LaplaceData.box {X : Layers d} {M : Means}
    (h : LaplaceData X M 1 1) (he : TraceRelation d M) (a : Jet.Plane d) :
    view X a = fundamental a := by
  funext n z
  rw [←restore,h.identify he,Resolvent.fundamental,fundamental]

theorem LaplaceData.remainder {X : Layers d} {M : Means} {b m : ℕ}
    (h : LaplaceData X M b m) (he : TraceRelation d M) (hd : 2 ≤ d) (hb : b < d)
    (a : Jet.Plane d) :
    ∃ E : ScalarField, Fraction 5 E ∧
      ∀ n z, view X a n z - ratio d b m * fundamental a n z =
        (massFactor a n:ℂ) * E n z := by
  refine ⟨_,(h.total he hd hb a).difference a,?_⟩
  intro n z
  rw [Pi.sub_apply,Pi.sub_apply,mul_sub,restore,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,fundamental]
  ring

end Kpz.ThermalState.Fusion
