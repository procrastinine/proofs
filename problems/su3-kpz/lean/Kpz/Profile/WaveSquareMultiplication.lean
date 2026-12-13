module

public import Kpz.Profile.WaveSquareFourier
public import Kpz.Profile.WaveSquareAct

/-!
# Multiplication by a continuous function of the spectral parameter

The map into operators on the circle is a contraction. Multiplication
on either side of an integral operator changes the corresponding
variable of the kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev Symbol := C(Point,ℂ)

namespace Symbol

variable (f g : Symbol) (u : Space)

lemma member : MemLp (fun x => f x * u x) 2 law := by
  exact MemLp.of_le_mul (Lp.memLp u)
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (.of_forall fun x => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)))

def act := (member f u).toLp _

lemma act_ae : act f u =ᵐ[law] fun x => f x * u x :=
  (member f u).coeFn_toLp

lemma act_bound : ‖act f u‖ ≤ ‖f‖*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [act_ae f u] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

def linear (f : Symbol) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    ({toFun := act f
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [act_ae f (u+v),act_ae f u,act_ae f v,
          Lp.coeFn_add u v,Lp.coeFn_add (act f u) (act f v)] with x h hu hv ha hb
        rw [h,hb,ha,Pi.add_apply,Pi.add_apply,hu,hv,mul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [act_ae f (c • u),act_ae f u,Lp.coeFn_smul c u,
          Lp.coeFn_smul c (act f u)] with x h hu ha hb
        simp only [h,ha,hb,Pi.smul_apply,hu,RingHom.id_apply,smul_eq_mul]
        ring } : Space →ₗ[ℂ] Space) ‖f‖ (act_bound f)

lemma linear_apply : linear f u = act f u := rfl

lemma linear_norm : ‖linear f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (act_bound f)

lemma linear_one : linear 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  change act 1 u =ᵐ[law] fun x => u x
  simpa only [ContinuousMap.one_apply,one_mul] using act_ae 1 u

lemma linear_add : linear (f+g) = linear f + linear g := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [act_ae (f+g) u,act_ae f u,act_ae g u,
    Lp.coeFn_add (act f u) (act g u)] with x h hf hg ha
  change act (f+g) u x = (act f u + act g u) x
  rw [h,ha,Pi.add_apply,hf,hg,ContinuousMap.add_apply,add_mul]

lemma linear_mul : linear (f*g) = linear f * linear g := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [act_ae (f*g) u,act_ae f (act g u),act_ae g u] with x h hf hg
  change act (f*g) u x = act f (act g u) x
  rw [h,hf,hg,ContinuousMap.mul_apply,mul_assoc]

lemma linear_const (z : ℂ) : linear (ContinuousMap.const Point z) = z • (1 : Op Space) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [act_ae (ContinuousMap.const Point z) u,Lp.coeFn_smul z u] with x h hs
  change act (ContinuousMap.const Point z) u x = (z • u) x
  rw [h,hs]
  rfl

def multiplier : Symbol →ₐ[ℂ] Op Space where
  toFun := linear
  map_zero' := by simpa using linear_const 0
  map_add' := linear_add
  map_one' := linear_one
  map_mul' := linear_mul
  commutes' := fun z => by
    change linear (ContinuousMap.const Point z) = _
    rw [Algebra.algebraMap_eq_smul_one]
    exact linear_const z

lemma multiplier_norm : ‖multiplier f‖ ≤ ‖f‖ := linear_norm f

lemma continuous_multiplier : Continuous multiplier :=
  (multiplier.toLinearMap.mkContinuous 1 (fun f => by
    rw [one_mul]; exact multiplier_norm f)).continuous

lemma apply_ae : (multiplier f u) =ᵐ[law] fun x => f x * u x := act_ae f u

lemma apply_toLp :
    multiplier f (ContinuousMap.toLp 2 law ℂ g) = ContinuousMap.toLp 2 law ℂ (f*g) := by
  apply Lp.ext
  filter_upwards [apply_ae f (ContinuousMap.toLp 2 law ℂ g),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) law g,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) law (f*g)] with x h hg hh
  rw [h,hg,hh,ContinuousMap.mul_apply]

lemma shift (j : ℤ) : multiplier (fourier 1) (basis j) = basis (j+1) := by
  rw [mode_basis,apply_toLp,mode_basis]
  congr 1
  ext x
  rw [ContinuousMap.mul_apply,fourier_add,mul_comm]

end Symbol

end Kpz.Profile.UniformColour.Certificate.Square.Circle
