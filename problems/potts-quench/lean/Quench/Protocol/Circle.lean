module

public import Quench.Protocol.Chronology

/-!
# Ordered words around the thermal circle

Closing the last gap across zero makes the gap sum exactly one.
The earliest angle acts first, with its preceding gap immediately
to its right. Under the trace this agrees with giving each mark
half of the preceding and half of the following gap.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {n : ℕ} {x : Angles n}

def circularGap (x : Angles n) (j : Fin n) :=
  gaps n x j + if j.val = 0 then 1 - ∑ i, gaps n x i else 0

theorem continuous_circularGap (n : ℕ) : Continuous (circularGap (n := n)) := by
  have hg : Continuous (gaps n) := (gaps n).continuous_of_finiteDimensional
  refine continuous_pi fun i => ?_
  unfold circularGap
  split_ifs <;> fun_prop

theorem circularGap_sum (x : Angles n) (hn : n ≠ 0) : ∑ j, circularGap x j = 1 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    simp only [circularGap,Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (fun j : Fin (n+1) =>
      if j.val = 0 then 1 - ∑ i, gaps (n+1) x i else 0)]
    simp

theorem Ordered.circularGap_ge (ho : Ordered x) (j : Fin n) :
    gaps n x j ≤ circularGap x j := by
  unfold circularGap
  apply le_add_of_nonneg_right
  split
  · exact (sub_pos.mpr ho.sum_gaps_lt).le
  exact le_rfl

theorem Ordered.circularGap_pos (ho : Ordered x) (j : Fin n) : 0 < circularGap x j :=
  (ho.gaps_pos j).trans_le (ho.circularGap_ge j)

theorem Ordered.circularGap_le (ho : Ordered x) (j : Fin n) : circularGap x j ≤ 1 := by
  have hn : n ≠ 0 := j.neZero.ne
  exact (Finset.single_le_sum (f := circularGap x) (fun i _ => (ho.circularGap_pos i).le)
    (Finset.mem_univ j)).trans_eq (circularGap_sum x hn)

theorem isOpen_ordered (n : ℕ) : IsOpen {x : Angles n | Ordered x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ho : Ordered x := hx
  have hu : ∀ᶠ y in 𝓝 x, ∀ j, y j ∈ Ioo (0:ℝ) 1 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (ho.2 j))
  have hv : ∀ᶠ y in 𝓝 x, ∀ i j, i < j → y i < y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt (ho.1 hij)).mono fun _ h _ => h
    exact .of_forall fun _ hh => (hij hh).elim
  exact (hu.and hv).mono fun _ h => ⟨fun i j => h.2 i j,h.1⟩

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Density H) (X : κ → H →ₗ[ℂ] H) (l : Fin n → κ)

def wordTrace (z : Fin n → ℂ) :=
  if n = 0 then (1:ℂ) else LinearMap.trace ℂ H
    (chronology (fun j => X (l j) * ρ.heat (z j)))

theorem wordTrace_split (hn : n ≠ 0) (z : Fin n → ℂ) :
    wordTrace ρ X l z = LinearMap.trace ℂ H (chronology (fun j =>
      heatBlock ρ (X (l j)) (z (finRotate n j)/2) (z j/2))) := by
  let P := fun j => ρ.heat (z j/2)
  let Q := fun j => X (l j) * ρ.heat (z j/2)
  have he (j) : Q j * P j = X (l j) * ρ.heat (z j) := by
    unfold Q P
    rw [mul_assoc,← ρ.heat_add,add_halves]
  rw [wordTrace,ite_eq_right hn]
  have hh := chronology_cycle P Q
  simp only [he] at hh
  simp only [heatBlock,mul_assoc]
  exact hh.symm

theorem wordTrace_entire [FiniteDimensional ℂ H] : EntireLines (wordTrace ρ X l) := by
  intro g hg
  by_cases hn : n = 0
  · simp only [wordTrace,ite_eq_left hn]
    exact differentiable_const _
  let e := stdOrthonormalBasis ℂ H
  simp only [wordTrace,ite_eq_right hn,LinearMap.trace_eq_sum_inner _ e]
  refine Differentiable.fun_sum fun j _ => (innerSL ℂ (e j)).differentiable.comp ?_
  apply chronology_differentiable _ _ (differentiable_const _)
  intro i v hv
  exact (LinearMap.toContinuousLinearMap (X (l i))).differentiable.comp
    (ρ.heat_differentiable (hg i) hv)

end Quench.Protocol
end
