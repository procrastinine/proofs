import Kpz.Yangian.Scattering

/-!
# Clearing the denominators of matrix-valued rational gates

An equality between polynomial matrices on the real axis extends
to every complex argument, entry by entry. Each rational spectral
gate has a common denominator without real zeros.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

/-- A complex function represented by a polynomial on the whole plane. -/
def PolyScalar (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z

namespace PolyScalar

variable {f g : ℂ → ℂ}

lemma const (c : ℂ) : PolyScalar (fun _ => c) := ⟨Polynomial.C c, by simp⟩

lemma id : PolyScalar (fun z => z) := ⟨Polynomial.X, by simp⟩

lemma add (hf : PolyScalar f) (hg : PolyScalar g) : PolyScalar (fun z => f z + g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, by simp [hp,hq]⟩

lemma sub (hf : PolyScalar f) (hg : PolyScalar g) : PolyScalar (fun z => f z - g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by simp [hp,hq]⟩

lemma mul (hf : PolyScalar f) (hg : PolyScalar g) : PolyScalar (fun z => f z * g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp,hq]⟩

lemma comp (hf : PolyScalar f) (hg : PolyScalar g) : PolyScalar (fun z => f (g z)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.comp q, by simp [hp,hq,Polynomial.eval_comp]⟩

lemma sum {α : Type*} (s : Finset α) (F : α → ℂ → ℂ) (hf : ∀ i, PolyScalar (F i)) :
    PolyScalar (fun z => ∑ i ∈ s, F i z) := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun z => by simp [hp,Polynomial.eval_finsetSum]⟩

theorem axis (hf : PolyScalar f) (hg : PolyScalar g) (he : ∀ x : ℝ, f x = g x) :
    ∀ z : ℂ, f z = g z := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have h : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨x,rfl⟩
    exact (hp _).symm.trans ((he x).trans (hq _))
  intro z
  rw [hp,hq,h]

end PolyScalar

variable {ι κ : Type*}

/-- Polynomial dependence of each matrix entry on a complex parameter. -/
def PolyMatrix (F : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ i j, PolyScalar (fun z => F z i j)

namespace PolyMatrix

variable {F H : ℂ → Matrix ι ι ℂ}

lemma const (M : Matrix ι ι ℂ) : PolyMatrix (fun _ => M) := fun _ _ => PolyScalar.const _

lemma add (hf : PolyMatrix F) (hh : PolyMatrix H) : PolyMatrix (fun z => F z + H z) :=
  fun i j => (hf i j).add (hh i j)

lemma sub (hf : PolyMatrix F) (hh : PolyMatrix H) : PolyMatrix (fun z => F z - H z) :=
  fun i j => (hf i j).sub (hh i j)

lemma smul {a : ℂ → ℂ} (hf : PolyMatrix F) (ha : PolyScalar a) :
    PolyMatrix (fun z => a z • F z) := fun i j => ha.mul (hf i j)

lemma comp {g : ℂ → ℂ} (hf : PolyMatrix F) (hg : PolyScalar g) :
    PolyMatrix (fun z => F (g z)) := fun i j => (hf i j).comp hg

lemma mul [Fintype ι] (hf : PolyMatrix F) (hh : PolyMatrix H) :
    PolyMatrix (fun z => F z * H z) :=
  fun i j => PolyScalar.sum univ (fun k z => F z i k * H z k j)
    (fun k => (hf i k).mul (hh k j))

lemma map [Fintype ι] [DecidableEq ι] (hf : PolyMatrix F)
    (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : PolyMatrix (fun z => L (F z)) := by
  intro i j
  have he (z : ℂ) : F z = ∑ a, ∑ b, F z a b • Matrix.single a b 1 := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  have h (z : ℂ) : L (F z) i j = ∑ a, ∑ b, F z a b * L (Matrix.single a b 1) i j := by
    conv_lhs => rw [he]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [h]
  exact PolyScalar.sum univ (fun a z => ∑ b, F z a b * L (Matrix.single a b 1) i j)
    (fun a => PolyScalar.sum univ (fun b z => F z a b * L (Matrix.single a b 1) i j)
      (fun b => (hf _ _).mul (PolyScalar.const _)))

theorem axis (hf : PolyMatrix F) (hh : PolyMatrix H) (he : ∀ x : ℝ, F x = H x) :
    ∀ z : ℂ, F z = H z := by
  intro z
  ext i j
  exact (hf i j).axis (hh i j) (fun x => congrFun (congrFun (he x) i) j) z

end PolyMatrix

/-- A common denominator and the polynomial matrix obtained by clearing it. -/
structure LiftGate (G : ℝ → Matrix ι ι ℂ) where
  denom : Polynomial ℂ
  num : ℂ → Matrix ι ι ℂ
  poly : PolyMatrix num
  safe : ∀ x : ℝ, denom.eval (x : ℂ) ≠ 0
  clears : ∀ x : ℝ, num x = denom.eval (x : ℂ) • G x

namespace LiftGate

variable {G H : ℝ → Matrix ι ι ℂ}

def value (L : LiftGate G) (z : ℂ) : Matrix ι ι ℂ := (L.denom.eval z)⁻¹ • L.num z

lemma restrict (L : LiftGate G) (x : ℝ) : L.value x = G x := by
  rw [value, L.clears, inv_smul_smul₀ (L.safe x)]

def zero : LiftGate (fun _ => (0 : Matrix ι ι ℂ)) where
  denom := 1
  num := fun _ => 0
  poly := PolyMatrix.const _
  safe := by simp
  clears := by simp

def add (L : LiftGate G) (R : LiftGate H) : LiftGate (fun x => G x + H x) where
  denom := L.denom * R.denom
  num := fun z => R.denom.eval z • L.num z + L.denom.eval z • R.num z
  poly := (L.poly.smul ⟨_, fun _ => rfl⟩).add (R.poly.smul ⟨_, fun _ => rfl⟩)
  safe := fun x => by rw [Polynomial.eval_mul]; exact mul_ne_zero (L.safe x) (R.safe x)
  clears := fun x => by rw [L.clears, R.clears, Polynomial.eval_mul, smul_add, smul_smul,
    smul_smul, mul_comm (R.denom.eval _)]

theorem scalar (M : Matrix ι ι ℂ) {f : ℝ → ℂ} (hf : RealAxisRational f) :
    Nonempty (LiftGate (fun x => f x • M)) := by
  obtain ⟨p,q,hq,hp⟩ := hf
  refine ⟨⟨q, fun z => p.eval z • M, (PolyMatrix.const M).smul ⟨p,fun _ => rfl⟩,
    hq,fun x => ?_⟩⟩
  rw [hp,smul_smul,mul_div_cancel₀ _ (hq x)]

theorem sum {α : Type*} (s : Finset α) (F : α → ℝ → Matrix ι ι ℂ)
    (hf : ∀ i, Nonempty (LiftGate (F i))) :
    Nonempty (LiftGate (fun x => ∑ i ∈ s, F i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Nonempty (LiftGate (fun _ => (0 : Matrix ι ι ℂ))) from ⟨zero⟩)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(hf a).some.add ih.some⟩

end LiftGate

theorem PairSpectrum.lift_exists {N : ℕ} {G : LieAlg N}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Rep G ι} {B : Rep G κ} {J : Type*} [Fintype J]
    (S : PairSpectrum A B J) {z : ℝ → J → ℂ}
    (hz : ∀ j, RealAxisRational (fun u => z u j)) :
    Nonempty (LiftGate (fun x => S.op (z x))) :=
  LiftGate.sum univ (fun i x => z x i • S.P i) (fun i => LiftGate.scalar _ (hz i))

end Kpz.Yangian
