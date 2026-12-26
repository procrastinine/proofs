import Kpz.ThermalCorrected.WindowResponse
import Kpz.YangianCorrected.MarkedSymmetry

/-!
# Physical intervals in a finite chain

An interval is represented on the entire chain. The algebraic
locality assumptions are stated directly in terms of site matrices,
so a correction can act on arbitrarily many sites inside its support.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {ω : Type} {l j m w s p L e : ℕ} {K D x b : ℝ} {S : Cartesian (One d)}
  {F : Family ω (Obs d (n+1))} {A : Finset ω}


def windowH (η : Bond d) (n l j : ℕ) :=
  ∑ a ∈ Ico l j, if l < a ∧ a ≤ n then η.bondF 0 (n+1) ((a:ℤ)-1) else 0

omit [Nonempty α] in
lemma window_energy (η : Bond d) (l j : ℕ) :
    energy (incrementAt η α n) l j = siteHom α _ (windowH η n l j) := by
  simp only [energy,windowH,incrementAt,map_sum,apply_ite (siteHom α _),map_zero]

lemma window_star (η : Bond d) (n l j : ℕ) : (windowH η n l j)ᴴ = windowH η n l j := by
  rw [windowH,conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact η.bondF_conjTranspose ..
  · exact conjTranspose_zero

lemma window_cost (η : Bond d) (n l j : ℕ) :
    ‖windowH η n l j‖ ≤ ((j-l:ℕ):ℝ)*‖η.h‖ := by
  unfold windowH
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖η.h‖) ?_).trans_eq (by simp)
  intro k _
  split
  · exact norm_bond _ _ _ _
  · rw [norm_zero];exact norm_nonneg _

omit [NeZero d] in
structure RealSpins (S : Cartesian (One d)) (F : Family ω (Obs d (n+1))) (A : Finset ω) :
    Prop where
  site : ∀ x a, F.S x a = if hx : x < n+1 then loc ⟨x,hx⟩ (S a) else 0
  local_term : ∀ i ∈ A, ∀ x : Fin (n+1), x.val < F.lo i ∨ F.hi i ≤ x.val →
    ∀ a, (siteMU x).Comm (F.z i a)

omit [NeZero d] in
lemma RealSpins.away (h : RealSpins S F A) (x : Fin (n+1)) (ho : x.val < l ∨ j ≤ x.val)
    (a b : Fin d) : F.Away A l j ((siteMU x).E a b) where
  site i hi hj k := by
    rw [h.site]
    split
    · rw [siteMU_E]
      apply loc_comm
      intro he
      have hi' : x.val = i := congrArg Fin.val he
      omega
    · exact Commute.zero_right _
  term i hi k := by
    have hp := mem_filter.mp hi
    exact (h.local_term i hp.1 x (by omega) k a b).symm

omit [NeZero d] in
lemma RealSpins.sum (h : RealSpins S F A) (a : Fin 3) :
    Q F.S 0 (n+1) a = ∑ i : Fin (n+1), loc i (S a) := by
  rw [Q,Finset.sum_apply,Nat.Ico_zero_eq_range,Finset.sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [h.site,dite_eq_left i.isLt]

omit [NeZero d] in
lemma spin_away {n : ℕ} {F : Family ω (Obs d n)} {i : ℕ} (ho : i < l ∨ j ≤ i) (a : Fin 3) :
    F.Away A l j (F.S i a) where
  site y hy hy' k := by
    rcases ho with he|he
    · exact sub_eq_zero.mp (F.separate i y (by omega) a k)
    · exact (sub_eq_zero.mp (F.separate y i (by omega) k a)).symm
  term z hz k := by
    have hp := mem_filter.mp hz
    exact (sub_eq_zero.mp (F.local_site z i (by omega) k a)).symm

lemma RealSpins.window_spin (h : RealSpins S F A) (l j : ℕ)
    (a : Fin 3) (hc : η.Conserves (S a)) (hl : l ≤ j) (hj : j ≤ n+1) :
    Commute (windowH η n l j) (Q F.S l j a) := by
  have he : Q F.S l j a = Q F.S 0 (n+1) a - Q F.S 0 l a - Q F.S j (n+1) a := by
    simp only [Q,Finset.sum_apply]
    rw [← sum_Ico_consecutive _ (by omega : 0 ≤ j) hj,← sum_Ico_consecutive _ (Nat.zero_le l) hl]
    abel
  rw [he,h.sum]
  refine Commute.sum_left _ _ _ fun y hy => ?_
  have hh := mem_Ico.mp hy
  split
  · rename_i he'
    have ht (i : ℕ) (hi : i < l ∨ j ≤ i) :
        Commute (η.bondF 0 (n+1) ((y:ℤ)-1)) (F.S i a) := by
      rw [h.site]
      split
      · exact comm_loc_iff _ (η.comm_bondF _ _ _ (by simp;omega) (by simp;omega)) _
      · exact Commute.zero_right _
    rw [Q,Q,Finset.sum_apply,Finset.sum_apply]
    exact ((η.bondF_comm_total hc ..).sub_right
      (Commute.sum_right _ _ _ fun _ hi => ht _ (.inl (mem_Ico.mp hi).2))).sub_right
      (Commute.sum_right _ _ _ fun _ hi => ht _ (.inr (mem_Ico.mp hi).1))
  · exact Commute.zero_left _

end Kpz.ThermalTransport.FiniteRow

