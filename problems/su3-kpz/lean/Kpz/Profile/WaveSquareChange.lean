module

public import Kpz.Profile.WaveSquareObliqueLaw

/-!
# Constructing the split basis

The correction to each column has support in the earlier blocks.
It is the oblique projection onto those blocks along the orthogonal
complement of the corresponding part of the other flag. Every column
is a measurable function of the relative rotation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix OrderDual
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

open Square.Rotation

variable {n t : ℕ}
abbrev RotationGroup (n : ℕ) := Square.Rotation.Group n

namespace Section

def remove (s : Finset (Fin n)) (g : RotationGroup n) : SquareMatrix n :=
  1 - inverseOn (plane (select s)) (plane (g.val * select s))

lemma remove_entries (s : Finset (Fin n)) : Coefficients (remove s) :=
  (Coefficients.const 1).sub ((Coefficients.const (plane (select s))).inverseOn
    (((Coefficients.continuous continuous_subtype_val).mul (Coefficients.const (select s))).plane))

lemma remove_out {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (g : RotationGroup n) (j : Fin n) : remove s g i j = if i = j then 1 else 0 := by
  let A := inverseOn (plane (select s)) (plane (g.val * select s))
  have he : plane (select s) * A = A :=
    inverse_image (isometry _) (product (unit g) (isometry _))
  have hz : A i j = 0 := by
    rw [← he,plane,Matrix.mul_assoc,out hi]
  change (1 - A) i j = _
  rw [Matrix.sub_apply,hz,sub_zero,Matrix.one_apply]

lemma remove_in (s : Finset (Fin n)) :
    ∀ᵐ g ∂haar n, ∀ i ∈ s, ∀ j : Fin n, (g.valᴴ * remove s g) i j = 0 := by
  let E := select s
  have hs := isometry s
  filter_upwards [positive_overlap E E hs hs le_rfl (Square.Rotation.width hs)] with g hg
  let M := g.val * E
  have hm : Mᴴ * M = 1 := product (unit _) hs
  have hz : plane M * remove s g = 0 := by
    rw [remove,Matrix.mul_sub,Matrix.mul_one,inverse_recovers hm hg,sub_self]
  have h₀ : Eᴴ * (g.valᴴ * remove s g) = 0 := by
    have hx := congrArg (fun B => Mᴴ * B) hz
    rw [← Matrix.mul_assoc,plane,← Matrix.mul_assoc,hm,Matrix.one_mul,Matrix.mul_zero] at hx
    rw [← Matrix.mul_assoc,← conjTranspose_mul]
    exact hx
  intro i hi j
  obtain ⟨k,rfl⟩ := exists_slot hi
  rw [← read s (g.valᴴ * remove s g) k j,h₀,Matrix.zero_apply]

end Section

variable (P : Groups n t)

def relativeBasis (g : RotationGroup n) : SquareMatrix n :=
  Matrix.of fun i j => Section.remove (P.prior (P.label j)) g i j

lemma relativeBasis_entries : Coefficients P.relativeBasis := by
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (Section.remove_entries (P.prior (P.label j))).entry i j

lemma relativeBasis_mul (g : RotationGroup n) (A : SquareMatrix n) (i j : Fin n) :
    (A * P.relativeBasis g) i j = (A * Section.remove (P.prior (P.label j)) g) i j := by
  simp only [Matrix.mul_apply,relativeBasis,of_apply]

lemma lower_relative :
    ∀ᵐ g ∂haar n, (g.valᴴ * P.relativeBasis g).BlockTriangular (toDual ∘ P.label) := by
  have hi := ae_all_iff.mpr fun b => Section.remove_in (P.prior b)
  filter_upwards [hi] with g hg
  intro i j hij
  rw [relativeBasis_mul]
  exact hg _ i (P.prior_mem.mpr hij) j

lemma normal_relative (u v : RotationGroup n)
    (h : ((u⁻¹ * v).valᴴ * P.relativeBasis (u⁻¹ * v)).BlockTriangular (toDual ∘ P.label)) :
    P.Normal u.val v.val (u.val * P.relativeBasis (u⁻¹ * v)) := by
  rw [Normal,← Matrix.mul_assoc,unit,Matrix.one_mul,← Matrix.mul_assoc v.valᴴ u.val]
  have he : (u⁻¹ * v).valᴴ = v.valᴴ * u.val := by
    rw [show (u⁻¹ * v).val = u.valᴴ * v.val from rfl,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [he] at h
  refine ⟨?_,h,?_⟩
  · intro i j hij
    have hn : i ∉ P.prior (P.label j) := fun hh => hij.not_ge (P.prior_mem.mp hh).le
    rw [relativeBasis,of_apply,Section.remove_out hn,ite_eq_right]
    exact fun hc => hij.ne (congrArg P.label hc.symm)
  · intro i j hij
    have hn : i ∉ P.prior (P.label j) := fun hh => (P.prior_mem.mp hh).ne hij
    exact Section.remove_out hn _ _

end Kpz.Profile.UniformColour.Certificate.Angular.Groups

