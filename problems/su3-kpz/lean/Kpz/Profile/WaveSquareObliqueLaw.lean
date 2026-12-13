module

public import Kpz.Profile.WaveSquareNormal
public import Mathlib.Probability.Independence.Basic

/-!
# Endpoint estimates from two independent Haar flags

For each block we evaluate its inverse Gram matrix in the first
coordinates. The law depends only on the relative rotation of the two
flags. The same argument with the reverse order treats the inverse
adjoint, giving both estimates for an arbitrary measurable split basis.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

open Square.Rotation

variable {n t : ℕ} {P : Groups n t} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {U V : Ω → Square.Rotation.Group n} {X : Ω → SquareMatrix n}

theorem relative_haar [IsProbabilityMeasure μ] (hu : Measurable U) (hv : Measurable V)
    (hi : IndepFun U V μ) (hU : μ.map U = haar n) (hV : μ.map V = haar n) :
    μ.map (fun ω => (U ω)⁻¹ * V ω) = haar n := by
  let φ := fun p : Square.Rotation.Group n × Square.Rotation.Group n => p.1⁻¹ * p.2
  have hm : Measurable φ := (continuous_fst.inv.mul continuous_snd).measurable
  change μ.map (φ ∘ fun ω => (U ω,V ω)) = _
  rw [← Measure.map_map hm (hu.prodMk hv),hi.map_prod_eq_prod_map_map hu.aemeasurable
    hv.aemeasurable,hU,hV]
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  have he (u : Square.Rotation.Group n) :
      haar n ((fun v => (u,v)) ⁻¹' (φ ⁻¹' s)) = haar n s := by
    change haar n ((u⁻¹ * ·) ⁻¹' s) = _
    rw [← Measure.map_apply (by fun_prop) hs,map_mul_left_eq_self]
  simp only [he,lintegral_const,measure_univ,mul_one]

lemma normal_future {u v : Square.Rotation.Group n} {A : SquareMatrix n}
    (h : P.Normal u.val v.val A) (b : Fin t) :
    ((u⁻¹ * v).val * Section.select (P.prior b))ᴴ *
      (u.valᴴ * (A * P.embed b)) = 0 := by
  have hu : u.val * u.valᴴ = 1 := u.property.2
  rw [show (u⁻¹ * v).val = u.valᴴ * v.val from rfl,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc u.val u.valᴴ,hu,Matrix.one_mul]
  exact h.future b

theorem restricted_of_normal [IsProbabilityMeasure μ] (hu : Measurable U) (hv : Measurable V)
    (hr : μ.map (fun ω => (U ω)⁻¹ * V ω) = haar n)
    (hx : Coefficients X) (hn : ∀ᵐ ω ∂μ, P.Normal (U ω).val (V ω).val (X ω)) :
    Restricted μ X t := by
  let B := fun b ω => polarBlock (X ω * P.embed b)
  suffices h : ProjectionLaw P μ X B from h.restricted le_rfl hx.entry
  refine ⟨?_,?_⟩
  · filter_upwards [hn] with ω hω
    intro b
    apply polar_projection (E := (U ω).val * P.embed b)
    rw [conjTranspose_mul,Matrix.mul_assoc]
    exact hω.block b
  intro b j hj i
  have hs := P.step_card b
  have hl : (P.upto b).card ≤ n := by simpa using Finset.card_le_univ (P.upto b)
  have hh : (P.prior b).card ≤ (P.upto b).card := by omega
  refine ⟨(P.upto b).card - (P.width b-j) + 1,by omega,?_⟩
  apply lifted_beta (U:=U) (hu.inv.mul hv) hr (hx.mul (Coefficients.const (P.embed b)))
    (Section.isometry _) (Section.isometry _) hh (P.embed_self b) (P.embed_fixed b)
    (by omega) _ j hj i
  exact hn.mono fun _ h => ⟨h.past b,normal_future h b,h.block b⟩

theorem frame_of_normal [IsProbabilityMeasure μ] (hu : Measurable U) (hv : Measurable V)
    (hr : μ.map (fun ω => (U ω)⁻¹ * V ω) = haar n) {F : Factor μ n}
    (hn : ∀ᵐ ω ∂μ, P.Normal (U ω).val (V ω).val (F.value ω)) : Frame F t := by
  have hx : Coefficients F.value :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => F.measurable i j
  refine ⟨Or.inl (restricted_of_normal hu hv hr hx hn),
    Or.inl (restricted_of_normal (P:=P.reverseBlocks) hu hv hr hx.inv.adjoint ?_)⟩
  exact hn.mono fun ω h => h.reverse (unit _) (unit _)

end Kpz.Profile.UniformColour.Certificate.Angular.Groups

