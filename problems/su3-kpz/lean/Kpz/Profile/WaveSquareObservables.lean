module

public import Kpz.Profile.WaveSquareTwoComplex
public import Kpz.Profile.WaveSquareDisks

/-!
# Holomorphic two-point observables of the square

The inverse loop can be written without division by using the reflected
matrix entries. On the full-measure set of factorizations those entries
are the adjugates and hence are entire in the local parameter.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {μ : Measure (Table n)} {A : Table n} {q : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {z : X}
  {F G : X → MatrixAt n} {f : X → ℂ}

def Hol (F : X → MatrixAt n) (z : X) :=
  ∀ a b, DifferentiableAt ℂ (fun p => F p a b) z

lemma Hol.mul (h : Hol F z) (k : Hol G z) : Hol (fun p => F p * G p) z := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun i _ => (h a i).mul (k i b)

lemma Hol.normalized (h : Hol F z) :
    DifferentiableAt ℂ (fun p => Square.normalized (F p)) z :=
  (DifferentiableAt.fun_sum fun a _ => h a a).const_mul _

lemma Table.Factorization.direct (h : A.Factorization)
    (e o : Bool) (hf : DifferentiableAt ℂ f z) :
    Hol (fun p => A.read e o (f p)) z :=
  fun a b => (h.entire.entry e o a b (f z)).comp z hf

lemma Table.Factorization.dual (h : A.Factorization)
    (e o : Bool) (hf : DifferentiableAt ℂ f z) :
    Hol (fun p => (A.read e o (conj (f p)))ᴴ) z := by
  simp_rw [← h.adjoint]
  exact fun a b => (h.entire.adj e o a b (f z)).comp z hf

lemma near_diff (q : ℝ) (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun p => near q (f p)) z :=
  by simpa only [near,div_eq_mul_inv] using
    ((hf.mul_const (q:ℂ)⁻¹).const_sub (-1))

lemma far_diff (q : ℝ) (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    DifferentiableAt ℂ (fun p => far q (f p)) z :=
  by simpa only [far,div_eq_mul_inv,Pi.inv_apply] using (((hf.inv hz).const_mul (q:ℂ)).const_add 1)

namespace Table

lemma Factorization.forward (h : A.Factorization) (q : ℝ)
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    Hol (fun p => loop q (f p) A) z :=
  (h.dual true true (far_diff q hf hz)).mul (h.direct false false (near_diff q hf))

lemma Factorization.backward (h : A.Factorization) (q : ℝ)
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    Hol (fun p => Table.back q (f p) A) z :=
  (h.dual false false (near_diff q hf)).mul (h.direct true true (far_diff q hf hz))

def observation (q : ℝ) (p : ℂ × ℂ) (A : Table n) :=
  normalized (back q p.1 A * loop q p.2 A)

lemma Factorization.holomorphic (h : A.Factorization) (q : ℝ) :
    DifferentiableOn ℂ (fun p => observation q p A) nonzero := by
  intro p hp
  exact ((h.backward q differentiableAt_fst hp.1).mul
    (h.forward q differentiableAt_snd hp.2)).normalized.differentiableWithinAt

lemma loop_continuous (q : ℝ) (a : ℂ) : Continuous (loop (n := n) q a) :=
  (continuous_at true true _).matrix_conjTranspose.matrix_mul (continuous_at false false _)

lemma back_continuous (q : ℝ) (a : ℂ) : Continuous (back (n := n) q a) :=
  (continuous_at false false _).matrix_conjTranspose.matrix_mul (continuous_at true true _)

lemma observation_continuous (q : ℝ) (p : ℂ × ℂ) :
    Continuous (observation (n := n) q p) :=
  continuous_const.mul ((back_continuous _ _).matrix_mul (loop_continuous _ _)).matrix_trace

end Table

omit [NormedAddCommGroup X] [NormedSpace ℂ X]

variable {s : Set X}

lemma Local.matrix (h : Local μ) (e o : Bool) (R : ℝ)
    (hf : ∀ p ∈ s, ‖f p‖ ≤ R) :
    MatrixBound μ s (fun p A => A.read e o (f p)) :=
  fun a b => (h e o R a b).comp fun _ hp => mem_closedBall_zero_iff.mpr (hf _ hp)

lemma Local.both [IsFiniteMeasure μ] (h : Local μ) (q : ℝ) (R : ℝ)
    (hf : ∀ p ∈ s, ‖near q (f p)‖ ≤ R ∧ ‖far q (f p)‖ ≤ R) :
    MatrixBound μ s (fun p => Table.loop q (f p)) ∧
      MatrixBound μ s (fun p => Table.back q (f p)) := by
  have hn := h.matrix false false R (f := fun p => near q (f p)) (s := s)
    (fun p hp => (hf p hp).1)
  have hy := h.matrix true true R (f := fun p => far q (f p)) (s := s)
    (fun p hp => (hf p hp).2)
  have hn' := h.matrix false false R (f := fun p => conj (near q (f p))) (s := s)
    (fun p hp => by rw [Complex.norm_conj]; exact (hf p hp).1)
  have hy' := h.matrix true true R (f := fun p => conj (far q (f p))) (s := s)
    (fun p hp => by rw [Complex.norm_conj]; exact (hf p hp).2)
  exact ⟨hy'.adjoint.mul hn,hn'.adjoint.mul hy⟩

end Kpz.Profile.UniformColour.Certificate.Square.Disk
