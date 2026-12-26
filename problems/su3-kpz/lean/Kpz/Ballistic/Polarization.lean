import Kpz.Ballistic.Extraction
import Kpz.ThermalTransport.Charge

/-!
# The quadratic form of ballistic weights

The unsymmetrized current correlation is sesquilinear. After taking
real parts and reading the zero-frequency atom we get a real
bilinear pairing. On the diagonal its values are nonnegative.
-/

noncomputable section

open Matrix Filter Kpz.ThermalTransport
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Ballistic

namespace Drude

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H)

def cross (a b : E.core) (t : ℝ) := (E.phi a b 0 t).re

lemma add_left (a b c : E.core) : cross E (a+b) c = cross E a c + cross E b c := by
  funext t
  simp only [cross,Submodule.coe_add,Equilibrium.phi,inner_add_left,mul_add,
    (E.summable_phi a.2 c.2 0 t).tsum_add (E.summable_phi b.2 c.2 0 t),
    Complex.add_re,Pi.add_apply]

lemma add_right (a b c : E.core) : cross E a (b+c) = cross E a b + cross E a c := by
  funext t
  simp only [cross,Submodule.coe_add,Equilibrium.phi,map_add,inner_add_right,mul_add,
    (E.summable_phi a.2 b.2 0 t).tsum_add (E.summable_phi a.2 c.2 0 t),
    Complex.add_re,Pi.add_apply]

lemma smul_left (a b : E.core) (r : ℝ) : cross E ((r:ℂ) • a) b = r • cross E a b := by
  funext t
  simp only [cross,Submodule.coe_smul_of_tower,Equilibrium.phi,inner_smul_left,Complex.conj_ofReal,
    mul_left_comm _ (r:ℂ),tsum_mul_left,Complex.re_ofReal_mul,Pi.smul_apply,smul_eq_mul]

lemma smul_right (a b : E.core) (r : ℝ) : cross E a ((r:ℂ) • b) = r • cross E a b := by
  funext t
  simp only [cross,Submodule.coe_smul_of_tower,Equilibrium.phi,map_smul,inner_smul_right,
    mul_left_comm _ (r:ℂ),tsum_mul_left,Complex.re_ofReal_mul,Pi.smul_apply,smul_eq_mul]

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    (J : M → E.core) (ha : ∀ a b, J (a+b) = J a + J b)
    (hs : ∀ (r : ℝ) a, J (r • a) = (r:ℂ) • J a)

def pair : LinearMap.BilinForm ℝ M where
  toFun a :=
    { toFun := fun b => Extraction.read (cross E (J a) (J b))
      map_add' := fun b c => by rw [ha,add_right,map_add]
      map_smul' := fun r b => by rw [hs,smul_right,map_smul]; rfl }
  map_add' a b := by
    ext c
    change Extraction.read (cross E (J (a+b)) (J c)) = _ + _
    rw [ha,add_left,map_add]
    rfl
  map_smul' r a := by
    ext c
    change Extraction.read (cross E (J (r • a)) (J c)) = _
    rw [hs,smul_left,map_smul]
    rfl

def form : QuadraticForm ℝ M := (pair E J ha hs).toQuadraticMap

theorem value (a : M) : form E J ha hs a = (E.μ (J a) 0).real {0} := by
  rw [← Extraction.atom]
  simp only [E.transform (J a).2]
  rfl

end Drude

end Kpz.Ballistic
