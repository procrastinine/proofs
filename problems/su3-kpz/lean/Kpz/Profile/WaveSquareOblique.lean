module

public import Kpz.Profile.WaveSquarePolar

/-!
# Column-distance law in the intersection of two flags

Rotate the excluded flag inside the fixed past plane. At a generic
configuration the resulting intersection is an ordinary Haar plane in
that smaller ambient dimension. We rotate by the inverse matrix to read
the Gram matrix in the coordinates of the fixed block.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular

variable {d n k p : ℕ}
  {P : Matrix (Fin d) (Fin n) ℂ} {V : Matrix (Fin d) (Fin k) ℂ}
  {E : Matrix (Fin d) (Fin p) ℂ}

lemma rotateIn_star (hp : Pᴴ*P = 1) (L : Group n) :
    (rotateIn hp (L⁻¹)).val = (rotateIn hp L).valᴴ := by
  rw [rotateIn_eq,rotateIn_eq,conjTranspose_add,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    ← Matrix.mul_assoc]
  rfl

theorem interval_beta (hp : Pᴴ*P = 1) (hv : Vᴴ*V = 1) (hk : k ≤ n)
    (he : Eᴴ*E = 1) (hs : plane P * E = E) (hsize : n-k = p)
    (j : ℕ) (hj : j < p) (i : Fin (p-j)) :
    BetaLaw (haar d) (fun G => distanceScore j i (Eᴴ * interval P V G * E))
      (j+1) (n-(p-j)+1) := by
  subst p
  let hw := Nat.sub_le n k
  let f := fun A : SquareMatrix (n-k) => distanceScore j i (Aᴴ * A)
  have hm : Measurable (fun G => distanceScore j i (Eᴴ * interval P V G * E)) :=
    (((Coefficients.const Eᴴ).mul (interval_measurable P V)).mul
      (Coefficients.const E)).distanceScore j i
  have hf : Measurable (fun t : Fin (n-k) → Fin (n-k) → ℂ => f (Matrix.of t)) := by
    have hc : Coefficients (fun t : Fin (n-k) → Fin (n-k) → ℂ => Matrix.of t) := measurable_id
    exact (hc.adjoint.mul hc).distanceScore j i
  have hi : IdentDistrib (fun G => distanceScore j i (Eᴴ * interval P V G * E))
      (angle hw hw f) (haar d) (haar n) := by
    apply random_on hw hw hf hm (fun L => rotateIn hp L⁻¹)
      ((rotateIn_continuous hp).comp continuous_inv)
    filter_upwards [interval_inside hp hv hk] with G hG
    obtain ⟨Y,hY⟩ := hG
    refine ⟨Pᴴ*Y,Pᴴ*E,subframe hY.unit hY.past,subframe he hs,fun L => ?_⟩
    have ht := interval_turn (rotateIn_preserves (plane_self hp) hp L⁻¹) V G
    change interval P V (rotateIn hp L⁻¹ * G) =
      (rotateIn hp L⁻¹).val * window P (G.val * V) * (rotateIn hp L⁻¹).valᴴ at ht
    dsimp only [f]
    rw [ht,hY.image,rotateIn_star,conjTranspose_conjTranspose,← coordinates hp hs,plane,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hb := retained (frame hw) (frame hw) (frame_iso hw) (frame_iso hw) hw j hj i
  apply hb.of_map hm
  simp only [f,distanceScore_gram] at hi
  exact hi.map_eq

lemma lift_gram {X M : Matrix (Fin d) (Fin p) ℂ} (hm : Mᴴ*M = 1)
    (hx : plane M * X = X) (he : Eᴴ * X = 1) :
    (Xᴴ * X)⁻¹ = Eᴴ * plane M * E := by
  let H := Mᴴ * X
  let D := Eᴴ * M
  have hf : M * H = X := (Matrix.mul_assoc M Mᴴ X).symm.trans hx
  have hd : D * H = 1 := by rw [show D = Eᴴ * M from rfl,Matrix.mul_assoc,hf,he]
  have hd' := mul_eq_one_comm.mp hd
  have hb : Eᴴ * plane M * E = D * Dᴴ := by
    rw [plane,show D = Eᴴ * M from rfl,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hb,← hf,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᴴ M,hm,Matrix.one_mul]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc,← Matrix.mul_assoc H D,hd',Matrix.one_mul,← conjTranspose_mul,hd,
    conjTranspose_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lifted_beta {A : Ω → Matrix (Fin d) (Fin p) ℂ}
    {U G : Ω → Group d} (hg : Measurable G) (hd : μ.map G = haar d) (ha : Coefficients A)
    (hp : Pᴴ*P = 1) (hv : Vᴴ*V = 1) (hk : k ≤ n)
    (he : Eᴴ*E = 1) (hs : plane P * E = E) (hsize : n-k = p)
    (hx : ∀ᵐ ω ∂μ, let X := (U ω).valᴴ * A ω
      plane P * X = X ∧ ((G ω).val * V)ᴴ * X = 0 ∧ Eᴴ * X = 1)
    (j : ℕ) (hj : j < p) (i : Fin (p-j)) :
    BetaLaw μ (fun ω => (Angular.inverseEntry (polarBlock (A ω)) j i)⁻¹)
      (j+1) (n-(p-j)+1) := by
  have hm := (((Coefficients.const Eᴴ).mul (interval_measurable P V)).mul
    (Coefficients.const E)).distanceScore j i
  simp only [← distanceScore_polar]
  apply (interval_beta hp hv hk he hs hsize j hj i).of_map ((ha.adjoint.mul ha).inv.distanceScore j i)
  rw [← hd,Measure.map_map hm hg]
  apply Measure.map_congr
  have hi := interval_inside hp hv hk
  rw [← hd] at hi
  filter_upwards [hx,ae_of_ae_map hg.aemeasurable hi] with ω hω hiω
  obtain ⟨hx₁,hx₂,hx₃⟩ := hω
  obtain ⟨Y,hY⟩ := hiω
  subst p
  have hf := window_fixed hx₁ hx₂
  rw [hY.image] at hf
  have hu : (U ω).val * (U ω).valᴴ = 1 := (U ω).property.2
  have hb := lift_gram hY.unit hf hx₃
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (U ω).val (U ω).valᴴ,hu,Matrix.one_mul,← hY.image] at hb
  simp only [Function.comp_apply,hb,interval]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation


