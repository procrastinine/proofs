import Kpz.ThermalCells.Balance
import Kpz.ThermalTransport.LocalSpectra

/-!
# Changing a cut by a bounded number of sites

A cell charge is the sum of its spins. The continuity equations
and spatial clustering determine its current uniquely. Moving
the cut inside the cell changes this current by the derivative
of the spin between the two cuts.
-/

noncomputable section

open Finset Filter Kpz.Setting
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} {m : ℕ} [NeZero m]

theorem fixed_zero {a : H} (h : E.T (-1) a = a) : a = 0 := by
  have h₁ : E.T 1 a = a := by
    simpa only [E.add,add_neg_cancel,E.zero] using (congrArg (E.T 1) h).symm
  have he (n : ℕ) : E.T n a = a := by
    induction n with
    | zero => rw [Nat.cast_zero,E.zero]
    | succ n ih => rw [Nat.cast_succ,← E.add,h₁,ih]
  have hz := E.cluster a a
  simp_rw [he] at hz
  exact inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)

namespace Balance

variable (B : E.Balance m) (A : Charge E) (ha : A.q = ∑ i, B.q i)

omit [NeZero m] in
lemma partial_derivative (s : Finset (Fin m)) (t : ℝ) :
    HasDerivAt (fun u => E.U u (∑ i ∈ s, B.q i))
      (E.U t (E.T (-1) (∑ i ∈ s, B.a i) - ∑ i ∈ s, B.b i)) t := by
  simp only [map_sum,map_sub,← sum_sub_distrib]
  have h := HasDerivAt.fun_sum (u := s) (fun i _ => B.equation i t)
  simpa only [map_sub] using h

include ha in
omit [NeZero m] in
theorem cell_current : A.j = ∑ i, B.b i := by
  have h := A.equation 0
  rw [ha,E.time_zero] at h
  have he := h.unique (B.partial_derivative univ 0)
  rw [E.time_zero,B.equal] at he
  apply sub_eq_zero.mp
  refine fixed_zero (E:=E) ?_
  rw [map_sub,← sub_eq_zero,sub_sub_sub_comm,he,sub_self]

def tailSpin (i : Fin m) := ∑ j ∈ Ioi i, B.q j

include ha in
omit [NeZero m] in
theorem cut_derivative (i : Fin m) (t : ℝ) :
    HasDerivAt (fun u => E.U u (B.tailSpin i)) (E.U t (B.cut i - A.j)) t := by
  have he : ∑ j, B.b j = (∑ j ∈ Iic i, B.b j) + ∑ j ∈ Ioi i, B.b j := by
    have hc : (Iic i)ᶜ = Ioi i := by ext j; simp
    rw [← hc,sum_add_sum_compl]
  rw [B.cell_current A ha, he, cut,add_comm _ (∑ j ∈ Iic i, B.b j),add_sub_add_left_eq_sub]
  exact B.partial_derivative _ _

include ha in
omit [NeZero m] in
theorem cut_band (i : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k r : ℝ, E.band (B.cut i - A.j) k r ≤ C*r^2 := by
  have ht : B.tailSpin i ∈ E.core := E.core.sum_mem fun j _ => B.spin j
  obtain ⟨C,hC⟩ := E.mass_bound ht
  refine ⟨C,le_trans MeasureTheory.measureReal_nonneg (hC 0),fun k r => ?_⟩
  refine (E.band_derivative ht (E.core.sub_mem (B.cut_mem i) A.current)
    (B.cut_derivative A ha i) k r).trans ?_
  rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC k) (sq_nonneg _)

end Balance
end Kpz.ThermalTransport.Equilibrium
