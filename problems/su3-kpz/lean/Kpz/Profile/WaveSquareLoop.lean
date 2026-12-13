module

public import Kpz.Profile.WaveSquareUniqueness
public import Kpz.Profile.WaveSquareMoment
public import Kpz.Profile.WaveSquarePowers

/-!
# Relative loop in the balanced coordinate

The incoming and outgoing edge variables are entire in different
coordinates. The relative loop is computed from their values and the
adjoint reflection. Its inverse uses the same two edges in reverse order.
-/

@[expose] public section

noncomputable section

open Matrix Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {q : ℝ} {a : ℂ} {A : Table n}

def near (q : ℝ) (a : ℂ) := -1 - a / q

def far (q : ℝ) (a : ℂ) := 1 + (q:ℂ) / a

lemma relation (hq : 0 < q) (ha : a ≠ 0) :
    near q a ≠ -1 ∧ localize 1 (near q a) = far q a := by
  have h : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  constructor
  · intro he
    apply div_ne_zero ha h
    unfold near at he
    linear_combination -he
  rw [near,localize,far,Complex.ofReal_one,one_mul,show (1:ℂ) + (-1-a/q) = -(a/q) by ring]
  field_simp
  ring

namespace Table

def ratio (w y : ℂ) (A : Table n) := (A.R (conj y))ᴴ * A.P w

def reverse (w y : ℂ) (A : Table n) := (A.P (conj w))ᴴ * A.R y

def loop (q : ℝ) (a : ℂ) (A : Table n) := ratio (near q a) (far q a) A

def back (q : ℝ) (a : ℂ) (A : Table n) := reverse (near q a) (far q a) A

lemma ratio_continuous : Continuous (fun p : Table n × (ℂ × ℂ) =>
    ratio p.2.1 p.2.2 p.1) :=
  ((continuous_read true true).comp
    (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd.snd))).matrix_conjTranspose.matrix_mul
    ((continuous_read false false).comp (continuous_fst.prodMk continuous_snd.fst))

lemma reverse_continuous : Continuous (fun p : Table n × (ℂ × ℂ) =>
    reverse p.2.1 p.2.2 p.1) :=
  ((continuous_read false false).comp
    (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd.fst))).matrix_conjTranspose.matrix_mul
    ((continuous_read true true).comp (continuous_fst.prodMk continuous_snd.snd))

lemma Factorization.inverse (h : A.Factorization) (w y : ℂ) :
    reverse w y A * Table.ratio w y A = 1 := by
  unfold reverse Table.ratio P R
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (A.read true true y),
    mul_eq_one_comm.mp (h.reflect true true y),Matrix.one_mul,h.reflect]

lemma Factorization.back (h : A.Factorization) (q : ℝ) (a : ℂ) :
    (loop q a A)⁻¹ = Table.back q a A :=
  Matrix.inv_eq_left_inv (h.inverse _ _)

lemma Factorization.unit (h : A.Factorization) (q : ℝ) (a : ℂ) :
    (loop q a A)⁻¹ * loop q a A = 1 := by
  rw [h.back]
  exact h.inverse _ _

lemma Factorization.start (h : A.Factorization) (hq : 0 < q) : loop q (-q) A = 1 := by
  have hn : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  simp [loop,near,far,neg_div,div_neg,div_self hn,Table.ratio,R,P,h.origin]

lemma Factorization.other (h : A.Factorization) (hq : 0 < q) (ha : a ≠ 0) :
    loop q a A = A.S (near q a) * (A.Q (conj (far q a)))ᴴ := by
  obtain ⟨hn,he⟩ := relation hq ha
  have hb := h.balance _ hn
  unfold Balanced at hb
  rw [he] at hb
  have hs := congrArg (fun M => (A.R (conj (far q a)))ᴴ * M *
    (A.Q (conj (far q a)))ᴴ) hb
  simp only [P,Q,R,S,← Matrix.mul_assoc,h.reflect,Matrix.one_mul] at hs
  rw [Matrix.mul_assoc _ (A.read true false _),
    mul_eq_one_comm.mp (h.reflect true false _),Matrix.mul_one] at hs
  exact hs

end Table

variable {μ : ℕ → ProbabilityMeasure (Table n)}
  {F G : ℕ → Table n → MatrixAt n}

def MatrixPowers (μ : ℕ → ProbabilityMeasure (Table n)) (F : ℕ → Table n → MatrixAt n) :=
  ∀ a c, Powers μ (fun j A => F j A a c)

lemma MatrixPowers.adjoint (h : MatrixPowers μ F) :
    MatrixPowers μ (fun j A => (F j A)ᴴ) :=
  fun a c => (h c a).conjugate

lemma MatrixPowers.mul (hF : MatrixPowers μ F) (hG : MatrixPowers μ G) :
    MatrixPowers μ (fun j A => F j A * G j A) := by
  intro a c
  simp only [Matrix.mul_apply]
  exact Powers.sum _ (fun i => (hF a i).mul (hG i c))

lemma MatrixPowers.normalized (h : MatrixPowers μ F) :
    Powers μ (fun j A => Square.normalized (F j A)) := by
  simp only [Square.normalized,Matrix.trace,Matrix.diag_apply]
  exact (Powers.constant μ _).mul (Powers.sum _ (fun i => h i i))

end Kpz.Profile.UniformColour.Certificate.Square.Disk
