module

public import Kpz.Profile.WaveSquareIncoming
public import Kpz.Profile.WaveSquareObservables

/-!
# Analytic matrices along a single edge

All products used to change the reference point or interchange the
two edges preserve the determinant and the reflection identity. These
are pointwise statements about continuous matrix curves.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Metric
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  {f g : ℂ → MatrixAt n} {A : Table n}

namespace Table

def value (B : Edge n) (z : ℂ) : MatrixAt n := Matrix.of fun i j => B (i,j) z

lemma edge_value (A : Table n) (e o) (z) : value (edge e o A) z = A.read e o z := rfl

lemma value_continuous : Continuous (fun p : Edge n × ℂ => value p.1 p.2) := by
  apply continuous_matrix
  intro a c
  exact ((continuous_apply (a,c)).comp continuous_fst).eval continuous_snd

variable (F : X → ℂ → MatrixAt n) (hF : Continuous (Function.uncurry F))

def bundle (x : X) : Edge n := fun i =>
  ⟨fun z => F x z i.1 i.2,
    (hF.comp (continuous_const.prodMk continuous_id)).matrix_elem i.1 i.2⟩

lemma continuous_bundle : Continuous (bundle F hF) :=
  continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _
    (hF.matrix_elem i.1 i.2)

lemma bundle_value (x : X) (z : ℂ) : value (bundle F hF x) z = F x z := rfl

variable (E : Bool → Bool → X → ℂ → MatrixAt n)
  (hE : ∀ e o, Continuous (Function.uncurry (E e o)))

def pack (x : X) : Table n := fun i => bundle (E i.1 i.2.1) (hE _ _) x i.2.2

lemma continuous_pack : Continuous (pack E hE) :=
  continuous_pi fun i => (continuous_apply i.2.2).comp (continuous_bundle _ _)

lemma pack_read (x : X) (e o : Bool) (z : ℂ) :
    (pack E hE x).read e o z = E e o x z := rfl

lemma edge_ext {B C : Edge n} (h : ∀ z, value B z = value C z) : B = C := by
  funext i
  apply ContinuousMap.ext
  intro z
  exact congrArg (fun M => M i.1 i.2) (h z)

structure Special (f : ℂ → MatrixAt n) : Prop where
  analytic : ∀ z, Hol f z
  reflect : ∀ z, (f (conj z))ᴴ * f z = 1
  det : ∀ z, (f z).det = 1

lemma Factorization.special (h : A.Factorization) (e o : Bool) :
    Special (A.read e o) :=
  ⟨fun z i j => h.entire.entry e o i j z,h.reflect e o,h.det e o⟩

lemma Special.mul (h : Special f) (k : Special g) : Special (fun z => f z * g z) := by
  refine ⟨fun z => (h.analytic z).mul (k.analytic z),fun z => ?_,fun z => ?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (f _ )ᴴ,h.reflect,
      Matrix.one_mul,k.reflect]
  rw [det_mul,h.det,k.det,one_mul]

lemma Special.unit (h : Special f) (r : ℝ) : (f r)ᴴ * f r = 1 := by
  simpa using h.reflect (r:ℂ)

lemma Special.const (h : Special f) (r : ℝ) :
    Special (fun _ => f r) :=
  ⟨fun _ _ _ => differentiableAt_const _,fun _ => h.unit r,fun _ => h.det r⟩

lemma Special.star (h : Special f) (r : ℝ) :
    Special (fun _ => (f r)ᴴ) := by
  refine ⟨fun _ _ _ => differentiableAt_const _,fun _ => ?_,fun _ => ?_⟩
  · rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp (h.unit _)]
  rw [det_conjTranspose,h.det,star_one]

lemma Special.compose (h : Special f) {a : ℂ → ℂ} (ha : Differentiable ℂ a)
    (hc : ∀ z, a (conj z) = conj (a z)) : Special (fun z => f (a z)) := by
  refine ⟨fun z i j => (h.analytic _ i j).comp z (ha z),fun z => ?_,fun z => h.det _⟩
  rw [hc,h.reflect]

lemma assemble (h : ∀ e o, Special (A.read e o)) (h₀ : ∀ e o, A.read e o 0 = 1)
    (hb : ∀ w, w ≠ -1 → A.Balanced w) : A.Factorization := by
  refine ⟨?_,h₀,fun e o => (h e o).reflect,fun e o => (h e o).det,hb⟩
  rintro ⟨e,o,a,c⟩ z
  exact (h e o).analytic z a c

end Table

end Kpz.Profile.UniformColour.Certificate.Square.Disk

