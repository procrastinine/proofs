import Kpz.ThermalCurrent.VertexQuadraticSlices
import Kpz.ThermalCurrent.VertexGenerator

/-!
# Lie action on the direct sum and the off-diagonal vector

The commutator of two off-diagonal generators preserves each
summand. Indeed the two raising terms cancel and so do the two
lowering terms, leaving only products which return to the same
summand.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

namespace Slices

variable (Q : Slices α ι s) (A : ∀ j, Rep G (ι j))
    (D : ∀ j, Fin N → Matrix (ι (j+1)) (ι j) ℂ)

def total (a : Fin N) := Q.diag (fun j => (A j).T a)

def raiseOp (a : Fin N) := Q.up (fun j => D j a)
def link (a : Fin N) := Q.raiseOp D a + (Q.raiseOp D a)ᴴ

lemma total_herm (a : Fin N) : (Q.total A a)ᴴ = Q.total A a :=
  Q.diag_herm _ (fun j => (A j).herm a)

lemma link_herm (a : Fin N) : (Q.link D a)ᴴ = Q.link D a := by
  rw [link,conjTranspose_add,conjTranspose_conjTranspose,add_comm]

lemma total_put (a : Fin N) (j : ℕ) :
    Q.total A a * Q.put j = Q.put j * (A j).T a :=
  Q.diag_put _ j

lemma raise_put (a : Fin N) (j : ℕ) :
    Q.raiseOp D a * Q.put j = Q.put (j+1) * D j a :=
  Q.up_put _ j

lemma bracket (a b : Fin N) :
    adM (Q.total A a) (Q.total A b) = Complex.I • ∑ e, (G.f a b e : ℂ) • Q.total A e := by
  apply Q.ext_right
  intro j _
  rw [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc (Q.total A b),
    Q.total_put,Q.total_put,← Matrix.mul_assoc,← Matrix.mul_assoc (Q.total A b),
    Q.total_put,Q.total_put,Matrix.mul_assoc,Matrix.mul_assoc _ ((A j).T b),
    ← Matrix.mul_sub,(A j).comm]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Q.total_put]

def Vector : Prop :=
  ∀ j a b, (A (j+1)).T a * D j b - D j b * (A j).T a =
    Complex.I • ∑ c, (G.f a b c:ℂ) • D j c

lemma raise_vector (hv : Vector A D) (a b : Fin N) :
    adM (Q.total A a) (Q.raiseOp D b) =
      Complex.I • ∑ e, (G.f a b e : ℂ) • Q.raiseOp D e := by
  apply Q.ext_right
  intro j _
  rw [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc (Q.raiseOp D b),
    Q.raise_put,Q.total_put,← Matrix.mul_assoc,← Matrix.mul_assoc (Q.raiseOp D b),
    Q.total_put,Q.raise_put,Matrix.mul_assoc,Matrix.mul_assoc _ (D j b),
    ← Matrix.mul_sub,hv j a b]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Q.raise_put]

lemma vector (hv : Vector A D) (a b : Fin N) :
    adM (Q.total A a) (Q.link D b) =
      Complex.I • ∑ e, (G.f a b e : ℂ) • Q.link D e := by
  have he := congrArg Matrix.conjTranspose (Q.raise_vector A D hv a b)
  simp only [ad_apply,conjTranspose_sub,conjTranspose_mul,Q.total_herm,conjTranspose_sum,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,neg_smul] at he
  simp only [link,map_add,Q.raise_vector A D hv a b,smul_add,sum_add_distrib]
  rw [ad_apply,← neg_sub,he,neg_neg]

variable [∀ j, Nonempty (ι j)]

lemma casimir : cas (Q.total A) = Q.diag (fun j => (((N:ℝ)*(A j).cT:ℝ):ℂ) • 1) := by
  apply Q.ext_right
  intro j _
  rw [cas,Matrix.sum_mul,Q.diag_put,← generator_casimir (A j),Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc,Q.total_put,← Matrix.mul_assoc,Q.total_put,Matrix.mul_assoc]

lemma preserve (a : Fin N) : Commute (cas (Q.total A)) (Q.total A a) := by
  rw [Q.casimir]
  apply Q.ext_right
  intro j _
  simp only [Matrix.mul_assoc,Q.diag_put,Q.total_put,Matrix.mul_smul,Matrix.mul_one]
  rw [← Matrix.mul_assoc,Q.diag_put,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul]

lemma diagonal (hc : ∀ j a b, D (j+1) a * D j b = D (j+1) b * D j a)
    (a b : Fin N) : Commute (cas (Q.total A)) (adM (Q.link D a) (Q.link D b)) := by
  have hh : Commute (Q.raiseOp D a) (Q.raiseOp D b) :=
    Q.up_commute _ _ (fun j => hc j a b)
  have hs : (Q.raiseOp D a)ᴴ * (Q.raiseOp D b)ᴴ = (Q.raiseOp D b)ᴴ * (Q.raiseOp D a)ᴴ := by
    rw [← conjTranspose_mul,← conjTranspose_mul,hh.eq]
  have he : adM (Q.link D a) (Q.link D b) =
      (Q.raiseOp D a * (Q.raiseOp D b)ᴴ + (Q.raiseOp D a)ᴴ * Q.raiseOp D b) -
      (Q.raiseOp D b * (Q.raiseOp D a)ᴴ + (Q.raiseOp D b)ᴴ * Q.raiseOp D a) := by
    simp only [link,ad_apply,add_mul,mul_add,hh.eq,hs]
    abel
  rw [Q.casimir,he]
  refine Commute.sub_right (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
  · exact Q.diag_up_down _ _ _ (fun _ _ => (Commute.one_left _).smul_left _)
  · exact Q.diag_down_up _ _ _ (fun _ => (Commute.one_left _).smul_left _)
  · exact Q.diag_up_down _ _ _ (fun _ _ => (Commute.one_left _).smul_left _)
  exact Q.diag_down_up _ _ _ (fun _ => (Commute.one_left _).smul_left _)

end Slices
end Quadratic
end Kpz.ThermalCurrent
