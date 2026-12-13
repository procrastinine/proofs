module

public import Kpz.Profile.WaveSquareLocal
public import Kpz.Profile.WaveSquareExpectation

/-!
# The Schur equation on an affine Hilbert--Schmidt space

When the initial commutator with the shift is Hilbert--Schmidt,
the vector field restricts to a smooth map on the translate of that
ideal. Local uniqueness on vectors then gives differentiability in the
ideal norm for a path known only through its operator equation.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.HilbertIdeal

open Schur

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] (I : HilbertIdeal E A)

def pulse (K Z : A) (D : E) := I.left (K*Z) D + I.right (Z*K) D

lemma pulse_op (K Z : A) (D : E) (hd : I.op D = bracket K Z) :
    I.op (I.pulse K Z D) = bracket (K*Z*K) Z := by
  rw [pulse,map_add,I.op_left,I.op_right,hd]
  unfold bracket
  noncomm_ring

def speed (B Z : A) (J X : E) :=
  let K := B + I.op X
  let D := J - I.ad Z X
  (1/2:ℝ) • (I.pulse K Z D - I.pulse K (star Z) (-(I.sandwich (star Z) (star Z) D)))

theorem speed_op (B Z : A) (J X : E) (hz : Z ∈ unitary A)
    (hj : I.op J = bracket B Z) :
    I.op (I.speed B Z J X) = flow Z (B + I.op X) := by
  let K := B + I.op X
  let D := J - I.ad Z X
  have hd : I.op D = bracket K Z := by
    rw [show D = J - I.ad Z X from rfl,map_sub,hj,I.op_ad]
    simp only [K,bracket,add_mul,mul_add]
    abel
  have hd' : I.op (-(I.sandwich (star Z) (star Z) D)) = bracket K (star Z) := by
    rw [map_neg,I.op_sandwich,hd,bracket,bracket,mul_sub,sub_mul,
      mul_assoc (star Z) (K*Z),mul_assoc K Z,Unitary.mul_star_self_of_mem hz,mul_one,
      ← mul_assoc (star Z) Z,Unitary.star_mul_self_of_mem hz,one_mul,neg_sub]
  unfold speed
  rw [map_smul,map_sub,I.pulse_op _ _ D hd,I.pulse_op _ _ _ hd']
  rfl

theorem smooth_speed (B Z : A) (J : E) :
    ContDiff ℝ 1 (I.speed B Z J) := by
  let K := fun X => B + I.op X
  let D := fun X => J - I.ad Z X
  have hk : ContDiff ℝ 1 K := contDiff_const.add I.inclusion.contDiff
  have hd : ContDiff ℝ 1 D := contDiff_const.sub
    ((I.left_bilin.contDiff.comp (contDiff_const.prodMk contDiff_id)).sub
      (I.right_bilin.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  have hd' : ContDiff ℝ 1 (fun X => -(I.sandwich (star Z) (star Z) (D X))) :=
    (I.right_bilin.contDiff.comp (contDiff_const.prodMk
      (I.left_bilin.contDiff.comp (contDiff_const.prodMk hd)))).neg
  have hp (U : A) (f : E → E) (h : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun X => I.pulse (K X) U (f X)) :=
    (I.left_bilin.contDiff.comp ((hk.mul contDiff_const).prodMk h)).add
      (I.right_bilin.contDiff.comp ((contDiff_const.mul hk).prodMk h))
  exact contDiff_const.smul ((hp Z _ hd).sub (hp (star Z) _ hd'))

variable [CompleteSpace E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] (P : HilbertIdeal E (Op H))
  {Z B : Op H} {K : ℝ → Op H} {X : ℝ → E} {J : E}

theorem differentiable_of_strong (hz : Z ∈ unitary (Op H))
    (hj : P.op J = bracket B Z)
    (hq : ∀ t, 0 ≤ t → P.op (X t) = K t - B)
    (hk : ∀ x, 0 ≤ x → ‖K x‖ ≤ 1)
    (h : ∀ x, 0 ≤ x → StrongDeriv K (flow Z (K x)) x) :
    DifferentiableOn ℝ X (Ici 0) := by
  intro t ht
  obtain ⟨Y,hy,ε,hε,hg⟩ :=
    ((P.smooth_speed B Z J).contDiffAt (x:=X t)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have hm : Ioo (t-ε) (t+ε) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  let R := fun x => B + P.op (Y x)
  have he : R t = K t := by
    rw [show R t = B + P.op (Y t) from rfl,hy,hq t ht]
    abel
  have hd : ∀ᶠ x in 𝓝 t, HasDerivAt R (flow Z (R x)) x := by
    filter_upwards [hm] with x hx
    have hu := P.inclusion.hasFDerivAt.comp_hasDerivAt x (hg x hx)
    simp only [inclusion_apply,P.speed_op B Z J _ hz hj] at hu
    exact hu.const_add B
  have eq : X =ᶠ[𝓝[Ici 0] t] Y := by
    filter_upwards [local_flow_unique hz hk h ht he hd,eventually_mem_nhdsWithin] with x hx h₀
    apply P.faithful
    rw [hq x h₀,← hx]
    unfold R
    abel
  exact ((hg t (mem_of_mem_nhds hm)).differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
    eq hy.symm

end Kpz.Profile.UniformColour.Certificate.Square.HilbertIdeal
