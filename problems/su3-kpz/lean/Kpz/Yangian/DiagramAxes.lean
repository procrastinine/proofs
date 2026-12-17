import Kpz.Yangian.SupportedHeight
import Kpz.ThermalRegister.RootMetric

/-!
# Orthogonal changes of Cartan coordinates

Use an orthonormal spanning family of axes to rewrite a root
frame. Only the Cartan coordinates change. The raising matrices,
their brackets and the highest column itself are unchanged.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

open Kpz.ThermalRegister.Casimir

variable {L : Type} [Fintype L] [DecidableEq L]

structure Axes (X : L → I → ℝ) : Prop where
  full : FullRank X
  gram : ∀ a b, X a ⬝ᵥ X b = if a = b then 1 else 0

namespace Axes

variable {X : L → I → ℝ} (A : Axes X)

def chart (X : L → I → ℝ) : (I → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun z a := X a ⬝ᵥ z
  map_add' u v := by funext a; exact dotProduct_add _ _ _
  map_smul' t u := by funext a; exact dotProduct_smul _ _ _

lemma chart_apply (X : L → I → ℝ) (v : I → ℝ) (i : L) : chart X v i = X i ⬝ᵥ v := rfl

include A

lemma reconstruction (u : I → ℝ) : ∑ a, (u ⬝ᵥ X a) • X a = u := by
  apply sub_eq_zero.mp
  refine A.full _ fun j => ?_
  rw [sub_dotProduct,sum_dotProduct]
  simp [smul_dotProduct,A.gram,mul_ite]

lemma injective : Function.Injective (chart X) := by
  intro u v h
  apply sub_eq_zero.mp
  refine A.full _ fun a => ?_
  rw [sub_dotProduct,dotProduct_comm u,dotProduct_comm v]
  exact sub_eq_zero.mpr (congrFun h a)

lemma pairing (u v : I → ℝ) : chart X u ⬝ᵥ chart X v = u ⬝ᵥ v := by
  have he := congrArg (fun z => z ⬝ᵥ v) (A.reconstruction u)
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm u] at he
  exact he.trans (dotProduct_comm _ _)

lemma unit (i : L) : chart X (X i) = Pi.single i 1 := by
  funext j
  simp [chart_apply,A.gram,Pi.single_apply]

lemma coordinate (R : RootBasis V I J) (b : I) :
    ∑ a, (X a b:ℂ) • R.linearH (X a) = R.H b := by
  classical
  have he := A.reconstruction (Pi.single b 1)
  simp only [single_dotProduct,one_mul] at he
  have hh := congrArg R.linearH he
  rw [R.linearH_single] at hh
  rw [← hh]
  simp only [RootBasis.linearH,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

lemma tensor (R : RootBasis V I J) :
    ∑ a, R.linearH (X a) ⊗ₖ R.linearH (X a) = ∑ b, R.H b ⊗ₖ R.H b := by
  have hh (a : L) : R.linearH (X a) ⊗ₖ R.linearH (X a) =
      ∑ b, R.H b ⊗ₖ ((X a b:ℂ) • R.linearH (X a)) := by
    rw [show R.linearH (X a) = ∑ b, (X a b:ℂ) • R.H b from rfl]
    simp only [sum_kron,smul_kronecker,kronecker_smul]
  simp_rw [hh]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [← kron_sum,A.coordinate]

def basis (R : RootBasis V I J) : RootBasis V L J where
  toRootBrackets := R.toRootBrackets
  H a := R.linearH (X a)
  w a j := R.values (X a) j
  cartan a := (lieImage V).sum_mem fun i _ => (lieImage V).smul_mem _ (R.cartan i)
  root := R.root
  herm a := by
    simp only [RootBasis.linearH,conjTranspose_sum,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,R.herm]
  abelian a b := by
    simp only [RootBasis.linearH,ad_sum_left,ad_smul_left,map_sum,map_smul,R.abelian,
      smul_zero,Finset.sum_const_zero]
  eig a j := R.linearH_eig _ _
  nonzero j := by
    by_contra! h
    obtain ⟨b,hb⟩ := R.nonzero j
    exact hb (congrFun (A.full (R.rootWeight j) (fun a => by rw [dotProduct_comm]; exact h a)) b)
  additive a := R.values_add _
  dual_basis := by rw [A.tensor,R.dual_basis]

lemma root (R : RootBasis V I J) (j : J) : (A.basis R).rootWeight j = chart X (R.rootWeight j) :=
  rfl

lemma frame (fr : RootFrame R ρ) : RootFrame (A.basis R) (chart X ρ) := by
  obtain ⟨u,hu⟩ := fr.chamber
  refine ⟨fr.faithful,A.injective.comp fr.distinct,⟨chart X u,fun j => ?_⟩,fun j => ?_,?_⟩
  · change 0 < chart X u ⬝ᵥ chart X (R.rootWeight j)
    rw [A.pairing]
    exact hu j
  · rw [A.root,A.pairing]
    exact fr.short j
  simp only [A.root,← map_sum,fr.half,map_smul]

lemma highest (hx : R.HighestColumn ν x) : (A.basis R).HighestColumn (chart X ν) x := by
  refine ⟨hx.nonzero,hx.raised,fun a => ?_⟩
  change R.linearH (X a) * x = ((X a ⬝ᵥ ν:ℝ):ℂ) • x
  simp only [RootBasis.linearH,Matrix.sum_mul,Matrix.smul_mul,hx.cartan,smul_smul,
    dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]

end Axes

end Kpz.Yangian.SimpleRoots

