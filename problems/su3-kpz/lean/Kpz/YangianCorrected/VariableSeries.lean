import Kpz.YangianCorrected.CartesianSeries
import Kpz.YangianCorrected.HolomorphicSeries
import Kpz.ThermalDefect.Continuation

/-!
# Independent complex coefficients on a fixed interval

The finite test only involves real perturbations. To bound coefficients
on complex discs, extend the algebraic identities along the affine
line from the real part in the direction of the imaginary part.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Axis Matrix Finset
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Fundamental
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem Holomorphic.ext_real {X Y : ℂ → Block A} (hx : Holomorphic X) (hy : Holomorphic Y)
    (h : ∀ u : ℝ, X u = Y u) (z : ℂ) : X z = Y z := by
  ext i k
  exact Kpz.ThermalDefect.along_connected isPreconnected_univ (Set.mem_univ _)
    ((hx i k).differentiableOn.analyticOnNhd isOpen_univ)
    ((hy i k).differentiableOn.analyticOnNhd isOpen_univ)
    (fun u => congrArg (fun E : Block A => E i k) (h u)) (Set.mem_univ z)

theorem solution_along {q : Triple A} {j : ℂ → Triple A}
    (hj : ∀ a, Differentiable ℂ (fun z => j z a))
    (hs : ∀ u : ℝ, Solution q (j u) (series q (j u))) (z : ℂ) :
    Solution q (j z) (series q (j z)) := by
  have hu := Holomorphic.coefficients q hj
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · intro n i
    exact (((Holomorphic.const _).mul (hu n)).sub ((hu n).mul (Holomorphic.const _))).ext_real
      (Holomorphic.const _) (fun u => (hs u).invariant n i) z
  · intro n
    funext i
    have hl : Holomorphic (fun z => lag (series q (j z)) n) := by
      cases n with
      | zero => exact .const _
      | succ n => exact hu n
    exact (Holomorphic.residual_block hj (hu n) hl i).ext_real (.const _)
      (fun u => congrFun ((hs u).intertwines n) i) z
  · intro n
    exact (Holomorphic.det hu n).ext_real (.const _) (fun u => (hs u).normalized n) z

end Fundamental

namespace Chain
variable {ι A : Type} [Ring A] [Algebra ℂ A] (C : Chain ι A)

def parameter (m n : ℕ) (s : Finset ι) (c : ι → ℂ) : Triple A :=
  -(ordered C.site m n + ∑ i ∈ s, c i • C.term i)

def passage (m n : ℕ) (s : Finset ι) (c : ι → ℂ) :=
  Fundamental.series (total C.site m n) (C.parameter m n s c)

end Chain

namespace Chain
variable {ι A : Type} [NormedRing A] [NormedAlgebra ℂ A] (C : Chain ι A)

theorem parameter_diff (m n : ℕ) (s : Finset ι) {c : ℂ → ι → ℂ}
    (hc : ∀ i, Differentiable ℂ (fun z => c z i)) (a : Axis) :
    Differentiable ℂ (fun z => C.parameter m n s (c z) a) := by
  simp only [parameter,Pi.neg_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  exact ((differentiable_const _).add
    (Differentiable.fun_sum fun i _ => (hc i).smul (differentiable_const _))).neg

theorem passage_diff (m n : ℕ) (s : Finset ι) {c : ℂ → ι → ℂ}
    (hc : ∀ i, Differentiable ℂ (fun z => c z i)) (k : ℕ) :
    Fundamental.Holomorphic (fun z => C.passage m n s (c z) k) :=
  Fundamental.Holomorphic.coefficients _ (C.parameter_diff m n s hc) _

variable [CompleteSpace A]

theorem passage_continuation {m n : ℕ} {s : Finset ι}
    (hs : ∀ b : ι → ℝ, Fundamental.Solution (total C.site m n)
      (C.parameter m n s fun i => b i) (C.passage m n s fun i => b i))
    (c : ι → ℂ) :
    Fundamental.Solution (total C.site m n) (C.parameter m n s c) (C.passage m n s c) := by
  let L : ℂ → ι → ℂ := fun z i => ((c i).re:ℂ) + z * (c i).im
  have hl (i) : Differentiable ℂ (fun z => L z i) := by unfold L; fun_prop
  have ho : L Complex.I = c := by
    funext i
    unfold L
    rw [mul_comm Complex.I,Complex.re_add_im]
  have hr (u : ℝ) : L u = fun i => (((c i).re + u * (c i).im:ℝ):ℂ) := by
    funext i
    simp [L]
  rw [← ho]
  exact Fundamental.solution_along (C.parameter_diff m n s hl)
    (fun u => by rw [hr u]; exact hs _) _

end Chain

namespace Cartesian.Family
variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {C : Family ι (Matrix α α ℂ)} {m n : ℕ} {s : Finset ι}
open scoped Matrix.Norms.L2Operator

theorem passage_solution (hc : C.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ s, m ≤ C.lo i ∧ C.hi i ≤ n) (ht : ∀ c, C.test m n s c) (c : ι → ℂ) :
    Fundamental.Solution (total C.encoded.site m n)
      (C.encoded.parameter m n s c) (C.encoded.passage m n s c) := by
  apply C.encoded.passage_continuation _ c
  intro b
  have hh := ((C.test_iff m n s b).mp (ht b)).solution (hc.compact b) hmn hs
  have hp : C.encoded.parameter m n s (fun i => b i) = -(C.encoded.vary b).charge m n s := by
    simp only [Chain.parameter,Complex.coe_smul]
    rfl
  rw [Chain.passage,hp]
  exact hh

end Cartesian.Family
end Kpz.Yangian.Corrected
