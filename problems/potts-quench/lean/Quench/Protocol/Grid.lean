module

public import Quench.Protocol.Pulses

/-!
# Inclusion and exclusion on the chosen cells

The signed sum over silent pulses removes any configuration missing
an arc. Among the surviving configurations, all marks in each arc
must share a cell. Their positions therefore determine the choices
uniquely. This gives a bound of one regardless of the number of
experiments being combined.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped Classical

variable {α : Type*} {m n : ℕ} {d : Finset ℚ}

def missing (A : Arcs m) (x : Angles n) : Finset (Fin m) :=
  Finset.univ.filter fun j => ¬ ∃ k, x k ∈ A.band j

def Fits (A : Arcs m) (a : Fin m → α) (r : Fin m → Finset d)
    (b : Fin n → α) (x : Angles n) :=
  ∀ k, ∃ j, x k ∈ A.band j ∧ cell d (x k) = r j ∧ a j = b k

variable {A : Arcs m} {a : Fin m → α} {b : Fin n → α} {x : Angles n}
    {r s : Fin m → Finset d}

theorem mem_missing {j : Fin m} : j ∈ missing A x ↔ ¬ ∃ k, x k ∈ A.band j := by
  simp [missing]

theorem missing_empty : missing A x = ∅ ↔ ∀ j, ∃ k, x k ∈ A.band j := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_missing,not_not]

theorem Fits.only (hr : Fits A a r b x) {k j} (hx : x k ∈ A.band j) :
    cell d (x k) = r j ∧ a j = b k := by
  obtain ⟨l,hl,hh⟩ := hr k
  rwa [← A.unique hl hx]

theorem Fits.unique (hr : Fits A a r b x) (hs : Fits A a s b x)
    (hm : missing A x = ∅) : r = s := by
  funext j
  obtain ⟨k,hk⟩ := missing_empty.mp hm j
  exact (hr.only hk).1.symm.trans (hs.only hk).1

theorem sample_eq (T : Finset (Fin m)) :
    sample A a d (r,T) n b x =
      if Fits A a r b x ∧ T ⊆ missing A x then 1 else 0 := by
  unfold sample insertions pulses
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ,forall_const,Arcs.cut,mem_ofPred_eq]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    refine ⟨fun k => ?_,fun j hj => mem_missing.mpr ?_⟩
    · obtain ⟨l,⟨h1,h2,_⟩,h3⟩ := h k
      exact ⟨l,h1,h2,h3⟩
    rintro ⟨k,hk⟩
    obtain ⟨l,⟨h1,_,h2⟩,_⟩ := h k
    exact h2 (A.unique hk h1 ▸ hj)
  rintro ⟨hf,ht⟩ k
  obtain ⟨j,hj,hc,ha⟩ := hf k
  exact ⟨j,⟨hj,hc,fun h => mem_missing.mp (ht h) ⟨k,hj⟩⟩,ha⟩

theorem mask_sum (T : Finset (Fin m)) :
    (∑ S : Finset (Fin m), if S ⊆ T then (-1 : ℂ)^S.card else 0) =
      if T = ∅ then 1 else 0 := by
  rw [← Finset.sum_filter,show Finset.univ.filter (fun S => S ⊆ T) = T.powerset by
    ext S; simp]
  have he := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := T))
  simpa [apply_ite] using he

theorem sample_cancel :
    (∑ T : Finset (Fin m), (-1 : ℂ)^T.card * sample A a d (r,T) n b x) =
      if Fits A a r b x ∧ missing A x = ∅ then 1 else 0 := by
  by_cases hf : Fits A a r b x
  · simp only [sample_eq,hf,true_and,mul_ite,mul_one,mul_zero]
    exact mask_sum _
  simp [sample_eq,hf]

theorem grid_eq :
    grid A a d n b x =
      if (∃ r : Fin m → Finset d, Fits A a r b x) ∧ missing A x = ∅ then 1 else 0 := by
  simp only [grid,combine,Fintype.sum_prod_type,sample_cancel]
  split
  · rename_i h
    obtain ⟨⟨r,hr⟩,hm⟩ := h
    rw [Fintype.sum_eq_single r]
    · simp [hr,hm]
    intro s hs
    exact ite_eq_right fun h => hs (h.1.unique hr hm)
  · rename_i h
    apply Finset.sum_eq_zero
    exact fun r _ => ite_eq_right fun hh => h ⟨⟨r,hh.1⟩,hh.2⟩

theorem grid_controlled (A : Arcs m) (a : Fin m → α) (d : Finset ℚ) :
    Controlled (grid A a d) 1 where
  nonneg := zero_le_one
  meas := combine_meas (sample_controlled A a d) _
  bound _ _ _ := by rw [grid_eq,one_pow]; split <;> simp

end Quench.Protocol
end
