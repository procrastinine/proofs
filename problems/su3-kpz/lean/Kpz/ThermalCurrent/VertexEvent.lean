import Kpz.ThermalCurrent.VertexRules

/-!
# One step of a projected mixed difference

At a site marked for a difference, the gate is replaced by
conjugation minus identity. At sites marked for a trace, the
projection is applied immediately after this replacement.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {D M : ℝ}


variable {g r μ : ℝ} {F B : Finset (Fin n)}

def event (R : Gate α d) (S U : Finset (Fin n)) (i : Fin n) (Y : Joint α d n) :=
  if i ∈ S then
    if i ∈ U then (SU α i).ptr (vertexDelta R i Y) else vertexDelta R i Y
  else localPass R i Y

def weight (F U : Finset (Fin n)) (i : Fin n) : ℕ :=
  (if i ∈ F then 1 else 0) + (if i ∈ U then 1 else 0)

theorem weight_card (F U : Finset (Fin n)) (i : Fin n) :
    (F.erase i).card + (U.erase i).card + weight F U i = F.card + U.card := by
  have hh (T : Finset (Fin n)) : (T.erase i).card + (if i ∈ T then 1 else 0) = T.card := by
    by_cases h : i ∈ T
    · rw [ite_eq_left h,card_erase_add_one h]
    · rw [ite_eq_right h,erase_eq_of_notMem h,add_zero]
  unfold weight
  have := hh F
  have := hh U
  omega

theorem regular_event (hr : Rules R A g r) (hy : Regular (gen A d n) D M Y)
    (hf : F ⊆ S) (hu : U ⊆ S) (hc : S ⊆ F ∪ U)
    (hY : ∀ j ∈ F, (SU α j).Comm Y) (i : Fin n)
    (hμ : r*(D+g) ≤ μ) :
    Regular (gen A d n) (D+g) (μ^weight F U i * M) (event R S U i Y) := by
  have hm := hy.nonneg
  have h₀ := mul_nonneg hr.rate (add_nonneg hy.radius hr.radius)
  by_cases hs : i ∈ S
  · by_cases ht : i ∈ U
    · by_cases ha : i ∈ F
      · simp only [event,weight,ite_eq_left hs,ite_eq_left ht,ite_eq_left ha]
        exact (hr.both i hy (hY i ha)).mono le_rfl
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hμ 2) hm)
      · simp only [event,weight,ite_eq_left hs,ite_eq_left ht,ite_eq_right ha, zero_add,pow_one]
        exact (hr.erase i hy).mono le_rfl (mul_le_mul_of_nonneg_right hμ hm)
    · have ha := (mem_union.mp (hc hs)).resolve_right ht
      simp only [event,weight,ite_eq_left hs,ite_eq_right ht,ite_eq_left ha,add_zero,pow_one]
      exact (hr.create i hy (hY i ha)).mono le_rfl (mul_le_mul_of_nonneg_right hμ hm)
  · simp only [event,weight, ite_eq_right hs,ite_eq_right (notMem_mono hf hs),ite_eq_right (notMem_mono hu hs),
      add_zero,pow_zero,one_mul]
    exact hr.stay i hy


variable [NeZero d]

theorem event_comm (R : Gate α d) (S U : Finset (Fin n))
    {j : Fin n} (hij : j ≠ i) (hj : (SU α j).Comm Y) :
    (SU α j).Comm (event R S U i Y) := by
  obtain ⟨h₁,h₂⟩ := R.SU_comm_Rg hij
  have hs : (SU α j).Comm (localPass R i Y) :=
    MU.comm_mul _ (MU.comm_mul _ h₂ hj) h₁
  have he : (SU α j).Comm (vertexDelta R i Y) := MU.comm_sub _ hs hj
  unfold event
  split_ifs
  · exact MU.comm_ptr_of_comm _ _ (SU_commutes hij) he
  · exact he
  · exact hs

theorem step_event (R : Gate α d) (he : Disjoint E S) (hu : U ⊆ S)
    (hi : i ∈ E ∪ S) (hb : ∀ j ∈ B, j < i) (hm : ∀ j ∈ E ∪ S, j ≤ i) (Y : Joint α d n) :
    traceJoint U (mixed (B ∪ E) S (pass R) Y) =
      traceJoint (U.erase i) (mixed (B ∪ E.erase i) (S.erase i) (pass R)
        (event R S U i Y)) := by
  rcases mem_union.mp hi with hi | hi
  · have hs := disjoint_left.mp he hi
    have hh : ∀ j ∈ B ∪ E.erase i ∪ S, j < i := by
      intro j hj
      simp only [mem_union,mem_erase] at hj
      rcases hj with (hj|⟨hn,hj⟩)|hj
      · exact hb _ hj
      · exact lt_of_le_of_ne (hm _ (mem_union_left _ hj)) hn
      · exact lt_of_le_of_ne (hm _ (mem_union_right _ hj)) (by rintro rfl; exact hs hj)
    rw [event,ite_eq_right hs,erase_eq_of_notMem hs,erase_eq_of_notMem (notMem_mono hu hs)]
    have hh' := constant_last R hh Y
    rw [← union_insert,insert_erase hi] at hh'
    rw [hh']
  · have hn := disjoint_right.mp he hi
    have hh : ∀ j ∈ B ∪ E ∪ S.erase i, j < i := by
      intro j hj
      simp only [mem_union,mem_erase] at hj
      rcases hj with (hj|hj)|⟨hne,hj⟩
      · exact hb _ hj
      · exact lt_of_le_of_ne (hm _ (mem_union_left _ hj)) (by rintro rfl; exact hn hj)
      · exact lt_of_le_of_ne (hm _ (mem_union_right _ hj)) hne
    rw [event,ite_eq_left hi,erase_eq_of_notMem hn]
    by_cases ht : i ∈ U
    · have hh' := traced_last R hh (notMem_erase i U) Y
      rw [insert_erase hi,insert_erase ht] at hh'
      rw [ite_eq_left ht,hh']
    · have hh' := marked_last R hh Y
      rw [insert_erase hi] at hh'
      rw [ite_eq_right ht,erase_eq_of_notMem ht,hh']

end Sparse
end Kpz.ThermalCurrent
