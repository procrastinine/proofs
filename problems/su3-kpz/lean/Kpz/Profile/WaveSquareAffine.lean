module

public import Kpz.Profile.WaveSquareEdge

/-!
# Rescaling the two local spectral coordinates

When the reference point moves from zero, each incoming product has
a unitary value at the new origin. Normalize the first on the left
and the second on the right. Their two transformations are then
separate, which preserves independence.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Metric
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {q : ℝ} {A : Table n}

def dilation (q : ℝ) (e : Bool) := if e then q else q⁻¹

def base (q : ℝ) (e : Bool) := if e then 1-q else q⁻¹-1

def affine (q : ℝ) (e : Bool) (z : ℂ) :=
  (base q e:ℂ) + (dilation q e:ℂ) * z

lemma dilation_pos (hq : 0 < q) (e : Bool) : 0 < dilation q e := by
  cases e <;> simp [dilation,hq]

lemma affine_zero (q : ℝ) (e : Bool) : affine q e 0 = base q e := by simp [affine]

lemma affine_conj (q : ℝ) (e : Bool) (z : ℂ) :
    affine q e (conj z) = conj (affine q e z) := by simp [affine]

lemma affine_diff (q : ℝ) (e : Bool) : Differentiable ℂ (affine q e) :=
  (differentiable_id.const_mul _).const_add _

lemma affine_near (q : ℝ) (a : ℂ) :
    affine q false (near 1 a) = near q a := by
  simp [affine,near,base,dilation,div_eq_mul_inv]
  ring

lemma affine_far (q : ℝ) (a : ℂ) :
    affine q true (far 1 a) = far q a := by
  simp [affine,far,base,dilation,div_eq_mul_inv]
  ring

lemma affine_cross (hq : 0 < q) {z : ℂ} (hz : z ≠ -1) :
    affine q false z ≠ -1 ∧
      localize 1 (affine q false z) = affine q true (localize 1 z) := by
  let a := -1-z
  have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have he : z = near 1 a := by simp [near,a]
  rw [he,affine_near,(relation one_pos ha).2,affine_far]
  exact relation hq ha

def adjust (e : Bool) (X U : MatrixAt n) := if e then X * Uᴴ else Uᴴ * X

namespace Table

def shifted (q : ℝ) (e : Bool) (B : Edge n) (z : ℂ) :=
  adjust e (value B (affine q e z)) (value B (base q e))

lemma continuous_shifted (q : ℝ) (e : Bool) :
    Continuous (Function.uncurry (shifted (n := n) q e)) := by
  have ha := (value_continuous (n := n)).comp
    ((continuous_fst (Y := ℂ)).prodMk ((affine_diff q e).continuous.comp continuous_snd))
  have hb := (value_continuous (n := n)).comp
    ((continuous_fst (Y := ℂ)).prodMk (continuous_const (y := (base q e:ℂ))))
  cases e
  · exact hb.matrix_conjTranspose.matrix_mul ha
  exact ha.matrix_mul hb.matrix_conjTranspose

def rebased (q : ℝ) (e o : Bool) (A : Table n) (z : ℂ) :=
  if o then
    if e then
      (A.P (base q false))ᴴ * A.R (affine q true z) *
        (A.R (base q true))ᴴ * A.P (base q false)
    else
      A.Q (base q true) * (A.S (base q false))ᴴ *
        A.S (affine q false z) * (A.Q (base q true))ᴴ
  else shifted q e (edge e false A) z

lemma continuous_rebased (q : ℝ) (e o : Bool) :
    Continuous (Function.uncurry (rebased (n := n) q e o)) := by
  have hc (e o : Bool) (z : ℂ) :
      Continuous (fun p : Table n × ℂ => p.1.read e o z) :=
    (continuous_at (n := n) e o z).comp (continuous_fst (Y := ℂ))
  have hd (e o : Bool) :
      Continuous (fun p : Table n × ℂ => p.1.read e o (affine q e p.2)) :=
    (continuous_read (n := n) e o).comp
      ((continuous_fst (Y := ℂ)).prodMk ((affine_diff q e).continuous.comp continuous_snd))
  cases o
  · have he : Continuous (fun p : Table n × ℂ => (edge e false p.1, p.2)) :=
      ((edge_continuous e false).comp continuous_fst).prodMk continuous_snd
    have hc' := (continuous_shifted (n := n) q e).comp he
    exact hc'
  cases e
  · exact (((hc true false (base q true)).matrix_mul
      (hc false true (base q false)).matrix_conjTranspose).matrix_mul
      (hd false true)).matrix_mul (hc true false (base q true)).matrix_conjTranspose
  exact (((hc false false (base q false)).matrix_conjTranspose.matrix_mul (hd true true)).matrix_mul
    (hc true true (base q true)).matrix_conjTranspose).matrix_mul (hc false false (base q false))

def rebase (q : ℝ) := pack (n := n) (rebased q) (continuous_rebased q)

lemma continuous_rebase (q : ℝ) : Continuous (rebase (n := n) q) :=
  continuous_pack _ _

lemma rebase_read (q : ℝ) (A : Table n) (e o) (z : ℂ) :
    (rebase q A).read e o z = rebased q e o A z := rfl

lemma rebase_edge (q : ℝ) (e : Bool) :
    edge (n := n) e false ∘ rebase q =
      bundle (shifted q e) (continuous_shifted q e) ∘ edge e false := rfl

end Table

end Kpz.Profile.UniformColour.Certificate.Square.Disk
