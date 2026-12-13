module

public import Squeezing.GraphSpinExchange

@[expose] public section

/-!
# Disjoint singlets

For a matching of sites, unit edge weights give weighted degree
at most one. The total singlet probability is therefore bounded
by the spin deficit, on a fixed sector or on an arbitrary state.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators HybridCasimir GuardHilbert

variable {N : ℕ} {Edge : Type*} [Fintype Edge]
    {l r : Edge → Fin N} {J : Edge → ℝ} {A B : ℝ}

structure Matching (l r : Edge → Fin N) : Prop where
  left : Function.Injective l
  right : Function.Injective r
  disjoint : ∀ i j, l i ≠ r j

namespace Matching

theorem degree_le (h : Matching l r) (hB : 0 ≤ B) (hj : ∀ e, J e ≤ B) (i : Fin N) :
    degree l r J i ≤ B := by
  rw [degree,Finset.sum_add_distrib]
  by_cases hl : ∃ e, l e = i
  · obtain ⟨e,rfl⟩ := hl
    rw [Finset.sum_eq_single e,ite_eq_left rfl]
    · simp only [ite_eq_right (Ne.symm (h.disjoint e _)),Finset.sum_const_zero,add_zero]
      exact hj _
    · intro e' _ he
      exact ite_eq_right (h.left.ne he)
    simp
  push Not at hl
  simp only [ite_eq_right (hl _),Finset.sum_const_zero,zero_add]
  by_cases hr : ∃ e, r e = i
  · obtain ⟨e,rfl⟩ := hr
    rw [Finset.sum_eq_single e,ite_eq_left rfl]
    · exact hj _
    · intro e' _ he
      exact ite_eq_right (h.right.ne he)
    simp
  push Not at hr
  simpa only [ite_eq_right (hr _),Finset.sum_const_zero] using hB

theorem bounds (h : Matching l r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ e, -A ≤ J e ∧ J e ≤ B) (v : Space N) :
    -A*(∑ k ∈ Finset.range (N+1), (k:ℝ)*‖P N k v‖^2) ≤ expval (network l r J) v ∧
      expval (network l r J) v ≤ B*(∑ k ∈ Finset.range (N+1), (k:ℝ)*‖P N k v‖^2) :=
  network_bounds (h.degree_le hA (fun e => max_le (neg_le.mp (hj e).1) hA))
    (h.degree_le hB (fun e => max_le (hj e).2 hB)) v

theorem projected (h : Matching l r) (k : ℕ) (v : Space N) :
    expval (∑ e, singlet (l e) (r e)) (P N k v) ≤ k*‖P N k v‖^2 := by
  have hb := network_sector_upper (l:=l) (r:=r) (J:=fun _ => 1) (B:=1)
    (h.degree_le zero_le_one (fun _ => by simp)) k v
  simpa only [network,Complex.ofReal_one,one_smul,one_mul] using! hb

theorem sector (h : Matching l r) {j : ℝ} (hj : 0 ≤ j) {v : Space N}
    (hv : casimir N v = ((j*(j+1):ℝ):ℂ) • v) :
    expval (∑ e, singlet (l e) (r e)) v ≤ ((N:ℝ)/2-j)*‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz,expval]
  obtain ⟨k,_,hk,hp⟩ := spin_label hj hz hv
  have ht := h.projected k v
  rw [hp] at ht
  rwa [←hk,spin,sub_sub_cancel]

theorem total (h : Matching l r) (v : Space N) :
    expval (∑ e, singlet (l e) (r e)) v ≤
      ∑ k ∈ Finset.range (N+1), (k:ℝ)*‖P N k v‖^2 := by
  have hb := (h.bounds (J:=fun _ => 1) (A:=0) (B:=1)
    le_rfl zero_le_one (fun _ => by norm_num) v).2
  simpa only [network,Complex.ofReal_one,one_smul,one_mul] using! hb

end Matching

end Squeezing.GraphSpin
