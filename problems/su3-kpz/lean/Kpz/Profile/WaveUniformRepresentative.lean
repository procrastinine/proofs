import Kpz.Profile.WaveUniformHaarLines
import Kpz.Profile.WaveSquareMarginal

/-!
# A measurable unit vector on a random line

The first column of a Haar line projection is nonzero almost
surely. Normalizing it chooses a phase without changing any of
the projected masses used to estimate a quotient.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n]

def representative (P : Plane (Fin n)) : Fin n → ℂ :=
  fun i => (Real.sqrt (P.val 0 0).re : ℂ)⁻¹ * P.val i 0

lemma representative_measurable : Measurable (representative (n := n)) := by
  have h (i j : Fin n) : Measurable (fun P : Plane (Fin n) => P.val i j) :=
    (continuous_subtype_val.matrix_elem i j).measurable
  exact Measurable.of_eval fun i => (Complex.measurable_ofReal.comp
    (Complex.continuous_re.measurable.comp (h 0 0)).sqrt).inv.mul (h i 0)

lemma nonzero_first :
    ∀ᵐ U ∂normalizedRotations (Fin n), (U.val.col 0) 0 ≠ 0 := by
  have h := (Square.BetaLaw.of_unitary (first_column (n := n)) {0} (by simp)).positive_ae
  filter_upwards [h] with U hu
  intro h₀
  change U.val 0 0 = 0 at h₀
  simp [h₀] at hu

lemma representative_orbit (U : unitaryGroup (Fin n) ℂ) (h : (U.val.col 0) 0 ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ representative (orbitMap (basePlane n) U) = c • U.val.col 0 := by
  let x := U.val.col 0
  have hx : x 0 ≠ 0 := h
  refine ⟨(‖x 0‖ : ℂ)⁻¹ * star (x 0),?_,?_⟩
  · simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_star]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  funext i
  simp only [representative,rotation_line,Matrix.mul_apply,Fin.sum_univ_one,conjTranspose_apply,
    rayOf,replicateCol_apply,Pi.smul_apply,smul_eq_mul]
  change (Real.sqrt (x 0 * star (x 0)).re : ℂ)⁻¹ * (x i * star (x 0)) =
    (‖x 0‖:ℂ)⁻¹ * star (x 0) * x i
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _),mul_comm (x i),mul_assoc]

lemma representative_projection :
    ∀ᵐ P ∂lineLaw n, (∑ i, ‖representative P i‖^2) = 1 ∧
      P.val = rayOf (representative P) * (rayOf (representative P))ᴴ := by
  let f := representative (n := n)
  have hs : MeasurableSet {P : Plane (Fin n) | (∑ i, ‖f P i‖^2) = 1 ∧
      P.val = rayOf (f P) * (rayOf (f P))ᴴ} := by
    have hm : Measurable f := representative_measurable
    rw [Set.ofPred_and]
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun i _ =>
        (hm.eval (a := i)).norm.pow_const 2) measurable_const
    let T := fun P : Plane (Fin n) => fun i j => f P i * star (f P j)
    let S := fun P : Plane (Fin n) => fun i j => P.val i j
    have hm₁ : Measurable T := Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (hm.eval (a := i)).mul (continuous_star.measurable.comp (hm.eval (a := j)))
    have hm₂ : Measurable S := Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (continuous_subtype_val.matrix_elem i j).measurable
    have he : (fun P => rayOf (f P) * (rayOf (f P))ᴴ) = fun P => Matrix.of (T P) := by
      funext P
      ext i j : 1
      simp only [Matrix.mul_apply,Fin.sum_univ_one,conjTranspose_apply,rayOf,
        replicateCol_apply,T,Matrix.of_apply]
    change MeasurableSet {P | P.val = (fun R => rayOf (f R) * (rayOf (f R))ᴴ) P}
    rw [he]
    have ht : MeasurableSet {x | S x = T x} := measurableSet_eq_fun hm₂ hm₁
    exact ht
  apply (ae_map_iff (orbitMap_continuous (basePlane n)).aemeasurable hs).mpr
  filter_upwards [nonzero_first (n := n), (first_column (n := n)).unit] with U hu he
  obtain ⟨c,hc,hp⟩ := representative_orbit U hu
  unfold f
  rw [hp,rotation_line]
  constructor
  · simp only [Pi.smul_apply,smul_eq_mul,norm_mul,hc,one_mul]
    exact he
  ext i j : 1
  have hh : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  simp only [Matrix.mul_apply,Fin.sum_univ_one,conjTranspose_apply,rayOf,
    replicateCol_apply,Pi.smul_apply,smul_eq_mul,star_mul]
  rw [show c * ((U.val.col 0) i) * (star ((U.val.col 0) j) * star c) = c * star c * ((U.val.col 0) i * star ((U.val.col 0) j))
    by ring,hh,one_mul]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {p : Ξ → Plane (Fin n)}

lemma representative_law (hp : MeasurePreserving p ν (lineLaw n)) :
    FrameLaw ν (representative ∘ p) := by
  intro a ha W hw
  let massW (P : Plane (Fin n)) := ∑ i, ‖(Wᴴ *ᵥ representative P) i‖^2
  have hm : Measurable massW := by
    have hf : Continuous (fun x : Fin n → ℂ => ∑ i, ‖(Wᴴ *ᵥ x) i‖^2) := by fun_prop
    exact hf.measurable.comp representative_measurable
  change Square.BetaLaw ν (massW ∘ p) a n
  apply (Square.BetaLaw.of_isometry first_column W hw ha).of_map (hm.comp hp.measurable)
  rw [← Measure.map_map hm hp.measurable,hp.map_eq,lineLaw,orbitLaw,
    Measure.map_map hm (orbitMap_continuous _).measurable]
  apply Measure.map_congr
  filter_upwards [nonzero_first (n := n)] with U hU
  obtain ⟨c,hc,h⟩ := representative_orbit U hU
  simp only [Function.comp_apply,massW,h,Matrix.mulVec_smul,Pi.smul_apply,norm_smul,hc,one_mul]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
