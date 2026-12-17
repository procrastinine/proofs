import Kpz.ThermalCurrent.VertexRayTypeC

/-!
# Coordinates of every weight of a symplectic fundamental

The Weyl reflections in differences exchange coordinates and those in
long roots reverse a single sign. Thus the highest first coordinate
bounds all weights in absolute value. Integrality on each long root
then leaves only the three scaled entries.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable [NeZero n] (D : SymplecticFrame U δ) (H : RootFrame U ρ)

include D H

lemma bound (hx : U.HighestColumn μ x) (hm : μ 0 ≤ δ)
    (hw : U.HasWeight X η) (hn : X ≠ 0) (i : Fin n) : η i ≤ δ := by
  have : Nonempty J := ⟨D.normal.choose⟩
  have top {Y : One d} {ξ : Fin n → ℝ} (hy : U.HasWeight Y ξ) (hn' : Y ≠ 0) : ξ 0 ≤ δ := by
    have ht := StringWeight.below (u:=Pi.single 0 1) H.positive.ne' hx
      (fun j => by rw [single_dotProduct,one_mul]; exact D.first H j) hy hn'
    rw [single_dotProduct,single_dotProduct,one_mul,one_mul] at ht
    exact ht.trans hm
  by_cases h : 0 = i
  · rw [← h]
    exact top hw hn
  obtain ⟨j,hj⟩ := D.differences 0 i ((Fin.zero_le _).lt_of_ne h)
  obtain ⟨k,hk,Y,hY,hY'⟩ := StringWeight.reflect H j hw hn
  rw [hj,diff_sq δ D.norm h,sub_dotProduct,single_dotProduct,single_dotProduct] at hk
  have hz := top hY' hY
  rw [hj,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne h,smul_eq_mul,sub_zero] at hz
  have he : (k:ℝ) * δ = η 0 - η i := by
    rw [mul_one] at hk
    rw [← hk]
    linear_combination (2 * η 0 - 2 * η i) * D.norm
  linarith

lemma entries (hx : U.HighestColumn μ x) (hm : μ 0 ≤ δ)
    (hw : U.HasWeight X η) (hn : X ≠ 0) (i : Fin n) :
    η i = -δ ∨ η i = 0 ∨ η i = δ := by
  have : Nonempty J := ⟨D.normal.choose⟩
  obtain ⟨j,hj⟩ := D.long i
  obtain ⟨k,hk,Y,hY,hY'⟩ := StringWeight.reflect H j hw hn
  rw [hj,long_sq δ i D.norm,add_dotProduct,single_dotProduct] at hk
  have hb : (k:ℝ)*δ = η i := by
    rw [show (k:ℝ) = 2*δ*η i by linarith]
    linear_combination 2 * η i * D.norm
  have hh := D.bound H hx hm hY' hY i
  rw [hj,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.single_eq_same,
    smul_eq_mul,mul_add,hb] at hh
  have hu := D.bound H hx hm hw hn i
  have h₁ : (-1:ℤ) ≤ k := by
    have : (-1:ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) D.pos
    exact_mod_cast this
  have h₂ : k ≤ (1:ℤ) := by
    have : (k:ℝ) ≤ 1 := le_of_mul_le_mul_right (by linarith) D.pos
    exact_mod_cast this
  rw [← hb]
  interval_cases k <;> simp

lemma ternary {r : ℕ} (hx : U.HighestColumn (fundamental n δ r) x)
    (hw : U.HasWeight X η) (hn : X ≠ 0) (i : Fin n) :
    η i = -δ ∨ η i = 0 ∨ η i = δ := by
  refine D.entries H hx ?_ hw hn i
  unfold fundamental Columns.box
  split <;> simp [D.pos.le]

end SymplecticFrame
end Kpz.ThermalCurrent
