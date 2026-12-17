import Kpz.YangianCorrected.JointSolution

/-!
# Changing the physical observable algebra

The three coefficient equations survive any unital complex algebra map.
This includes tensoring with additional degrees of freedom and adjoining
a formal spectral parameter.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable {B : Type*} [Ring B] [Algebra ℂ A] [Algebra ℂ B]
variable (φ : A →ₐ[ℂ] B) {q j : Triple A} {M : ℕ → Block A}

def embed : A →ₐ[ℂ] Block A := Matrix.scalarAlgHom (Fin 2) ℂ

theorem embed_def (x : A) : embed x = scalar x := (diag_scalar x).symm

theorem map_scalar (x : A) : φ.mapMatrix (scalar x) = scalar (φ x) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [scalar]

theorem map_T (i : Axis) : φ.mapMatrix (T i) = T i := by
  ext a b
  cases i <;> fin_cases a <;> fin_cases b <;> simp [T]

theorem map_lift (q : Triple A) (i : Axis) :
    φ.mapMatrix (lift q i) = lift (φ ∘ q) i := map_scalar φ _

theorem map_twist (q : Triple A) (i : Axis) :
    φ.mapMatrix (twist T (lift q) i) = twist T (lift (φ ∘ q)) i := by
  cases i <;> simp only [twist,map_mul,map_sub,map_T,map_lift,map_ofNat]

theorem map_trace (X : Block A) : φ (tr X) = tr (φ.mapMatrix X) := by
  simp [tr]

theorem map_sharp (X : Block A) : φ.mapMatrix (sharp X) = sharp (φ.mapMatrix X) := by
  rw [sharp,map_sub,map_scalar,map_trace,sharp]

theorem map_det (M : ℕ → Block A) (n : ℕ) :
    φ.mapMatrix (determinant M n) = determinant (φ.mapMatrix ∘ M) n := by
  have he (k : ℕ) : φ.mapMatrix (shift (-2) M k) = shift (-2) (φ.mapMatrix ∘ M) k :=
    (shift_map (-2) M (φ.mapMatrix (m:=Fin 2)).toLinearMap k).symm
  simp only [determinant,convolution,map_sum,map_mul,dual,map_sharp,he,Function.comp_apply]

theorem Solution.map (hm : Solution q j M) (φ : A →ₐ[ℂ] B) :
    Solution (φ ∘ q) (φ ∘ j) (φ.mapMatrix ∘ M) := by
  refine ⟨⟨by simp [hm.base],?_,?_⟩,?_⟩
  · intro k i
    have he := congrArg φ.mapMatrix (hm.invariant k i)
    simpa only [Ring.lie_def,map_sub,map_mul,total,Pi.add_apply,map_add,map_T,map_lift,
      map_zero,Function.comp_apply] using he
  · intro k
    funext i
    have he := congrArg φ.mapMatrix (congrFun (hm.intertwines k) i)
    have hl : φ.mapMatrix (lag M k) = lag (φ.mapMatrix ∘ M) k := by
      cases k <;> simp [lag]
    simpa only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,plus,minus,Pi.sub_apply,
      map_sub,map_add,map_mul,map_T,map_lift,map_twist,hl,map_zero,Function.comp_apply] using he
  · intro k
    rw [← map_det,hm.normalized]
    cases k <;> simp [delta]

theorem Solution.tensor (hm : Solution q j M) :
    Solution (lift q) (lift j) ((embed (A:=A)).mapMatrix ∘ M) := by
  have he (S : Triple A) : embed ∘ S = lift S := funext fun _ => embed_def _
  simpa only [he] using hm.map (embed (A:=A))

end Fundamental
end Kpz.Yangian.Corrected
