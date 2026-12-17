import Kpz.ThermalCurrent.VertexRayTypeB

/-!
# The signed weights of the odd orthogonal spinor

Weyl reflections transport the bound at the grading root to every
coordinate. Lowering from the highest weight preserves the half-integer
coset in each coordinate, so the bound restricts every coordinate to
one of two values.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace OddFrame

variable [NeZero n] (D : OddFrame U) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fun _ => 1/2) x)

include D

omit [NeZero n] in
lemma integral (i : Fin n) (j : J) : ∃ k : ℤ, U.rootWeight j i = k := by
  have h (a : Fin n) : ∃ k : ℤ, (Pi.single a (1:ℝ) : Fin n → ℝ) i = (k:ℝ) := by
    rw [Pi.single_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  rcases D.roots j with ⟨a,ha⟩ | ⟨a,b,_,hab⟩
  · rw [ha]
    exact h a
  obtain ⟨k,hk⟩ := h a
  obtain ⟨l,hl⟩ := h b
  rcases hab with h|h
  · exact ⟨k+l,by rw [h,Pi.add_apply,hk,hl,Int.cast_add]⟩
  exact ⟨k-l,by rw [h,Pi.sub_apply,hk,hl,Int.cast_sub]⟩

include H hx

lemma bound (hw : U.HasWeight X η) (hn : X ≠ 0) (i : Fin n) : |η i| ≤ 1/2 := by
  obtain ⟨q,hq⟩ := D.short 0
  have : Nonempty J := ⟨q⟩
  have top {Y : One d} {ξ : Fin n → ℝ} (hy : U.HasWeight Y ξ) (hn' : Y ≠ 0) :
      |ξ 0| ≤ 1/2 := by
    have ht := SiteRay.root_range H hx (q:=q) (by rw [hq]; exact D.grading) hy hn'
    rwa [hq,single_dotProduct,single_dotProduct,one_mul,one_mul] at ht
  by_cases h : 0 = i
  · rw [← h]
    exact top hw hn
  obtain ⟨j,hj⟩ := D.differences 0 i ((Fin.zero_le _).lt_of_ne h)
  obtain ⟨k,hk,Y,hY,hY'⟩ := StringWeight.reflect H j hw hn
  have h₂ : U.rootWeight j ⬝ᵥ U.rootWeight j = 2 := by
    rw [hj,sub_dotProduct,single_dotProduct,single_dotProduct,Pi.sub_apply,Pi.sub_apply,
      Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Ne.symm h)]
    norm_num
  rw [h₂,hj,sub_dotProduct,single_dotProduct,single_dotProduct] at hk
  have hz := top hY' hY
  rw [hj,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne h,smul_eq_mul,sub_zero,mul_one,show η 0 - k = η i by linarith] at hz
  exact hz

lemma entries (hw : U.HasWeight X η) (hn : X ≠ 0) (i : Fin n) : η i = 1/2 ∨ η i = -1/2 := by
  have : Nonempty J := ⟨(D.short i).choose⟩
  have h := D.bound H hx hw hn i
  obtain ⟨k,hk⟩ := StringWeight.stable H.positive.ne' hx
    (fun ξ => ∃ k : ℤ, ξ i = 1/2 - k) ⟨0,by simp⟩ (by
      rintro ξ j ⟨k,hk⟩
      obtain ⟨l,hl⟩ := D.integral i j
      exact ⟨k+l,by rw [Pi.sub_apply,hk,hl,Int.cast_add,sub_add_eq_sub_sub]⟩) hw hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h₃ : (0:ℤ) ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
  have h₄ : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith)
  rw [hk]
  interval_cases k <;> norm_num

end OddFrame
end Kpz.ThermalCurrent
