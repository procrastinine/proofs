module

public import Kpz.Profile.WaveSquareWindow

/-!
# Measurability of the angular tests

An intersection is described by a Gram inverse. The adjugate formula
makes its matrix entries measurable on the entire sample space, including
the exceptional singular configurations.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {d n p : ℕ}

def Coefficients (A : Ω → Matrix (Fin d) (Fin n) ℂ) : Prop := Measurable (entries A)

namespace Coefficients

variable {A : Ω → Matrix (Fin d) (Fin n) ℂ}
  {P Q : Ω → Angular.SquareMatrix d}

lemma entry (h : Coefficients A) (i : Fin d) (j : Fin n) :
    Measurable (fun x => A x i j) := by
  unfold Coefficients at h
  exact (h.eval (a:=i)).eval (a:=j)

lemma const (X : Matrix (Fin d) (Fin n) ℂ) : Coefficients (fun _ : Ω => X) :=
  measurable_const

lemma continuous [TopologicalSpace Ω] [OpensMeasurableSpace Ω] (h : Continuous A) :
    Coefficients A := Measurable.of_eval fun i =>
      Measurable.of_eval fun j => (h.matrix_elem i j).measurable

lemma adjoint (h : Coefficients A) : Coefficients (fun x => (A x)ᴴ) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    continuous_star.measurable.comp (h.entry j i)

lemma norm (h : Coefficients A) : Measurable (fun x => ‖A x‖) :=
  measurable_norm_entry.comp h

lemma inv (h : Coefficients P) : Coefficients (fun x => (P x)⁻¹) := by
  have hf : Continuous (fun t : Fin d → Fin d → ℂ => Matrix.of t) :=
    continuous_matrixOf.mpr continuous_id
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun x => (P x)⁻¹ i j)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (hf.matrix_det.measurable.inv.mul
    (hf.matrix_adjugate.matrix_elem i j).measurable).comp h

lemma mul {B : Ω → Matrix (Fin n) (Fin p) ℂ} (ha : Coefficients A)
    (hb : Coefficients B) : Coefficients (fun x => A x * B x) := by
  have h := entries_prod ha.adjoint hb
  simp only [conjTranspose_conjTranspose] at h
  exact h

lemma sub {B : Ω → Matrix (Fin d) (Fin n) ℂ} (ha : Coefficients A)
    (hb : Coefficients B) : Coefficients (fun x => A x - B x) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (ha.entry i j).sub (hb.entry i j)

lemma add {B : Ω → Matrix (Fin d) (Fin n) ℂ} (ha : Coefficients A)
    (hb : Coefficients B) : Coefficients (fun x => A x + B x) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (ha.entry i j).add (hb.entry i j)

lemma plane (h : Coefficients A) : Coefficients (fun x => Rotation.plane (A x)) :=
  h.mul h.adjoint

lemma window {Y : Ω → Matrix (Fin d) (Fin p) ℂ}
    (ha : Coefficients A) (hy : Coefficients Y) :
    Coefficients (fun x => Rotation.window (A x) (Y x)) := by
  have h := ha.adjoint.mul hy
  exact (ha.mul ((const 1).sub ((h.mul (h.adjoint.mul h).inv).mul h.adjoint))).mul ha.adjoint

lemma inverseOn (hp : Coefficients P) (hq : Coefficients Q) :
    Coefficients (fun x => Rotation.inverseOn (P x) (Q x)) :=
  (hp.mul hq).mul ((const 1).add ((hq.mul (hp.sub (const 1))).mul hq)).inv

end Coefficients

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
