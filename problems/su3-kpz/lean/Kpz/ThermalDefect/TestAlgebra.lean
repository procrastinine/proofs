import Kpz.ThermalDefect.TraceTest

/-!
# Simultaneous functional calculus for three registers

Although the tests are defined in all dimensions, their evaluations on
three fixed tuples form a finite-dimensional algebra. This observation
permits inversion and differentiation without a uniform inverse bound
on a degenerating family of similarities.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}


variable {E B : Type} [Fintype E] [DecidableEq E] {p : ℝ}

variable {A : B → Term ι d} {D : B → Term κ d} {H : B → Term μ d}


namespace TraceTest

variable {L : Type}

def scalar (B : Type) (d : ℕ) (z : ℂ) : TraceTest B d (Fin d) where
  eval _ := z • 1
  continuous _ := continuous_const
  natural _ := by simp only [Wire, Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

def product (f g : TraceTest B d E) : TraceTest B d E where
  eval X := f.eval X * g.eval X
  continuous α := by intro _ _; exact (f.continuous α).mul (g.continuous α)
  natural h := (f.natural h).mul (g.natural h)

def plus (f g : TraceTest B d E) : TraceTest B d E where
  eval X := f.eval X + g.eval X
  continuous α := by intro _ _; exact (f.continuous α).add (g.continuous α)
  natural h := (f.natural h).add (g.natural h)

def substitute (f : TraceTest L n E) (g : L → TraceTest B d (Fin n)) : TraceTest B d E where
  eval X := f.eval (fun j => (g j).eval X)
  continuous α := by
    intro _ _
    exact (f.continuous α).comp (continuous_pi fun j => (g j).continuous α)
  natural h := f.natural fun j => (g j).natural h

end TraceTest

omit [NeZero d] in
theorem TraceSplit.substitute {L : Type} (h : TraceSplit A D H p)
    (g : L → TraceTest B d (Fin n)) :
    TraceSplit (fun k => (g k).eval A) (fun k => (g k).eval D)
      (fun k => (g k).eval H) p :=
  fun T => h (T.substitute g)

abbrev Triple (ι κ μ : Type) (d : ℕ) := Term ι d × Term κ d × Term μ d

def testAlgebra (A : B → Term ι d) (D : B → Term κ d) (H : B → Term μ d) :
    Subalgebra ℂ (Triple ι κ μ d) where
  carrier := {x | ∃ f : TraceTest B d (Fin d), (f.eval A,f.eval D,f.eval H) = x}
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f.plus g,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f.product g,rfl⟩
  algebraMap_mem' z := ⟨TraceTest.scalar B d z, by
    simp only [TraceTest.scalar, Algebra.algebraMap_eq_smul_one]
    rfl⟩

omit [NeZero d] in
theorem test_sample (A : B → Term ι d) (D : B → Term κ d) (H : B → Term μ d) (b : B) :
    (A b,D b,H b) ∈ testAlgebra A D H :=
  ⟨TraceTest.atIndex b,rfl⟩

omit [NeZero d] in
theorem TraceSplit.apply {L : Type} {f : L → Term ι d} {g : L → Term κ d}
    {h : L → Term μ d} (he : TraceSplit A D H p)
    (hm : ∀ j, (f j,g j,h j) ∈ testAlgebra A D H) : TraceSplit f g h p := by
  choose G hG using (show ∀ j, ∃ F : TraceTest B d (Fin d),
    (F.eval A,F.eval D,F.eval H) = (f j,g j,h j) from hm)
  simp only [Prod.mk.injEq] at hG
  intro E _ _ T
  have ha : (fun j => (G j).eval A) = f := funext fun j => (hG j).1
  have hd : (fun j => (G j).eval D) = g := funext fun j => (hG j).2.1
  have hh : (fun j => (G j).eval H) = h := funext fun j => (hG j).2.2
  simpa only [TraceTest.substitute,ha,hd,hh] using he (T.substitute G)


section

variable {R : Type} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    {S : Subalgebra ℂ R} {x y : R}

/-- In a finite-dimensional algebra the restriction of multiplication by
a unit to a finite subalgebra containing it is still onto. -/
lemma solve_left (hx : x ∈ S) (hu : IsUnit x) (h : x * y ∈ S) : y ∈ S := by
  let L : S →ₗ[ℂ] S := LinearMap.mulLeft ℂ (⟨x,hx⟩ : S)
  have hi : Function.Injective L := by
    intro a b hab
    exact Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val hab))
  obtain ⟨u,he⟩ := LinearMap.surjective_of_injective hi ⟨_,h⟩
  have h₁ : u.val = y := hu.mul_left_cancel (congrArg Subtype.val he)
  exact h₁ ▸ u.property

end

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  {S : Subalgebra ℂ R} {f : ℝ → R} {x : ℝ} {z : R}

lemma closed_tests (S : Subalgebra ℂ R) : IsClosed (S : Set R) :=
  S.toSubmodule.isClosed_of_finiteDimensional

lemma derivative_mem (hf : ∀ᶠ t in 𝓝 x, f t ∈ S) (hd : HasDerivAt f z x) : z ∈ S := by
  have h0 := hf.self_of_nhds
  apply (closed_tests S).mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd)
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with y hy
  rw [slope_def_module,← Complex.coe_smul]
  exact S.smul_mem (S.sub_mem hy h0) _

end

end Kpz.ThermalDefect
