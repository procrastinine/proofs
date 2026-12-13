module

public import Mbl.Counting.QuasimodeChargeOffset
public import Mbl.Counting.QuasimodeEnergyOffset

/-!
# Transfer bounds produce charge-concentrated quasimodes

Choose the two grids in succession, first in measured charge and
then in energy. Both estimates hold for a single finite Hamiltonian
and a common basis of energy and total charge. Only matrix elements
between equal total charges contribute.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H Q U : Matrix K K ℂ} {E c : K → ℝ}
    {T η r R : ℝ}

omit [DecidableEq K] in
private lemma commute_grouped [DecidableEq J] (hQ : ∀ i, Commute Q (P i))
    (q : I → J) (j : J) : Commute Q (grouped P q j) := by
  rw [Commute, SemiconjBy, grouped, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (hQ i).eq

variable [Nonempty K]

/-- A pair of offsets for which the return experiment certifies the
weight of the compressed charge projections. -/
theorem quasimode_offsets (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (hc : coords U Q = realDiag c) (hQ : ∀ i, Commute Q (P i))
    (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ u v : ℝ, triangular (fun t => inRange P m H t R) T - R/r - 1/(T*η) ≤
      keptMass (fun b => coords U (grouped P (binLabel m r u) b)) (energyBin E c η v) := by
  obtain ⟨u,hu⟩ := charge_offset hH hp m hr hR hT
  let q := binLabel m r u
  obtain ⟨v,hv⟩ := energy_offset hH (grouped_projective hp q) hU he hc
    (commute_grouped hQ q) hT hη
  exact ⟨u,v,(sub_le_sub hu le_rfl).trans hv⟩

private lemma reverse_kept [DecidableEq J] [Fintype J] (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (hc : coords U Q = realDiag c) (hη : 0 < η) (q : I → J) {v b : ℝ}
    (hd : ∀ i j, q i = q j → |m i - m j| ≤ r)
    (h : b ≤ keptMass (fun a => coords U (grouped P q a)) (energyBin E c η v)) :
    max b 0 ^ 2 ≤ bestInterval P m H Q η r := by
  let k := energyBin E c η v
  have hn : 0 ≤ keptMass (fun a => coords U (grouped P q a)) k := by
    unfold keptMass kept
    refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => ?_) (by positivity)
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hy (i j : K) (hij : k i = k j) : c i = c j :=
    ((energyBin_eq E c η v i j).mp hij).2
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le h hn) 2).trans
    (quasimode_selection_sq hp m hU he hc hη.le q k hd
      (fun _ _ hij => binCenter_distance hη hij) hy)

/-- Reverse bound, useful even if only a small positive fraction of the
transfer probability falls in a fixed interval. -/
theorem quasimode_reverse (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (hc : coords U Q = realDiag c) (hQ : ∀ i, Commute Q (P i))
    (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) (hR : 0 ≤ R) :
    max (triangular (fun t => inRange P m H t R) T - R/r - 1/(T*η)) 0 ^ 2 ≤
      bestInterval P m H Q η r := by
  obtain ⟨u,v,h⟩ := quasimode_offsets hH hp m hU he hc hQ hT hη hr hR
  exact reverse_kept hp m hU he hc hη (binLabel m r u)
    (fun i j hij => bin_width hr ((binLabel_eq m r u i j).mp hij)) h

/-- At zero width, group identical readings exactly, even for a
measurement with many outcomes of the same charge. -/
theorem quasimode_reverse_zero (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (hc : coords U Q = realDiag c) (hQ : ∀ i, Commute Q (P i))
    (hT : 0 < T) (hη : 0 < η) :
    max (triangular (fun t => inRange P m H t 0) T - 1/(T*η)) 0 ^ 2 ≤
      bestInterval P m H Q η 0 := by
  let q := Set.rangeFactorization m
  have hr : (fun t => inRange P m H t 0) = returnProb (grouped P q) H := by
    funext t
    rw [grouped_return hp, inRange]
    simp only [q, Subtype.ext_iff, Set.rangeFactorization_coe, abs_nonpos_iff, sub_eq_zero]
  obtain ⟨v,hv⟩ := energy_offset hH (grouped_projective hp q) hU he hc
    (commute_grouped hQ q) hT hη
  rw [hr]
  refine reverse_kept hp m hU he hc hη q (fun i j hij => ?_) hv
  rw [show m i = m j from congrArg Subtype.val hij, sub_self, abs_zero]

/-- Near full retention the same statement gives a linear bound on
the missing weight. -/
theorem quasimode_deficit (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (hc : coords U Q = realDiag c) (hQ : ∀ i, Commute Q (P i))
    (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) (hR : 0 ≤ R) :
    1 - bestInterval P m H Q η r ≤
      2 * (1 - triangular (fun t => inRange P m H t R) T + R/r + 1/(T*η)) := by
  let x := triangular (fun t => inRange P m H t R) T - R/r - 1/(T*η)
  have h : max x 0 ^ 2 ≤ bestInterval P m H Q η r :=
    quasimode_reverse hH hp m hU he hc hQ hT hη hr hR
  have hl : 1 - bestInterval P m H Q η r ≤ 2*(1-x) := by
    linarith [sq_nonneg (1 - max x 0), le_max_left x 0]
  exact hl.trans_eq (by unfold x; ring)

end Mbl.Counting
