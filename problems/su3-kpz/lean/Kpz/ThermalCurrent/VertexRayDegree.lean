import Kpz.ThermalCurrent.VertexRayAxisB
import Kpz.ThermalCurrent.VertexRaySigned
import Kpz.Yangian.SymplecticCasimir

/-!
# The exterior degree on a spinor square

A highest weight on the tensor square is the spinor highest weight
plus one of the signed columns. Its coordinates are ones followed by
zeros. Consequently the sum of its coordinates is a degree in the
interval from zero to the rank, with the usual exterior Casimir.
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

variable (D : OddFrame U) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fun _ => 1/2) x)


def column (k : Fin (n+1)) (a : Fin n) : ℝ := if a.val < k.val then 1 else 0

lemma column_add (k : Fin (n+1)) :
    (fun _ => 1/2) + signed k = column k := by
  funext i
  simp only [signed,column,Pi.add_apply]
  split <;> norm_num

lemma column_sum (k : Fin (n+1)) : (fun _ => 1) ⬝ᵥ column k = k.val := by
  have h := Columns.count (show k.val ≤ n by omega)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [dotProduct,column,Columns.box] using congrArg (fun m : ℕ => (m:ℝ)) h

include D H in
lemma casimir (k : Fin (n+1)) :
    rootCasimir ρ (column k) = k.val * (2*(n:ℝ)+1-k.val) := by
  have he (a : Fin n) :
      column k a * column k a + 2 * (ρ a * column k a) =
        (Columns.box k.val a.val : ℝ) * (0 + 2*((n:ℝ)-a.val)) := by
    rw [D.half H]
    unfold column Columns.box
    split <;> norm_num; ring
  rw [rootCasimir,dotProduct,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [he]
  simpa only [← Fin.sum_univ_eq_sum_range,zero_add,add_comm (1:ℝ),add_sub_right_comm]
    using Columns.box_weight 0 (show k.val ≤ n by omega)

end OddFrame
end Kpz.ThermalCurrent
