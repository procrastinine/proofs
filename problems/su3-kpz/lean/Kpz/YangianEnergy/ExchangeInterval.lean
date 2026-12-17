import Kpz.YangianEnergy.CellInterval
import Kpz.ThermalState.CutFunctional

/-!
# Exchange on a finite interval inside a ring

Only the two spins at its endpoints occur in the commutator of a
partial exchange with the ordered spin. Subtracting its thermal mean
preserves both this identity and the support.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Fin.NatCast

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable {a b e f u w r s : ℕ}

namespace Periodic

variable (hL : 4 ≤ L) (h : Two d) (H : ChainOp d L)

def segmentExchange (a b : ℕ) := ∑ j ∈ Ico a b, link hL h (j : Fin L)

def centeredExchange (a b : ℕ) := ThermalState.centered H 1 (segmentExchange hL h a b)

omit [NeZero d] in
lemma segmentExchange_full : segmentExchange hL h 0 L = hamiltonian hL h := by
  rw [segmentExchange, Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self,hamiltonian]

omit [NeZero d] in
lemma centeredExchange_full :
    centeredExchange hL h H 0 L = ThermalState.centered H 1 (hamiltonian hL h) := by
  rw [centeredExchange,segmentExchange_full]

omit [NeZero d] in
lemma centeredExchange_split (ha : a ≤ b) (hb : b ≤ e) :
    centeredExchange hL h H a e = centeredExchange hL h H a b + centeredExchange hL h H b e := by
  simp only [centeredExchange,ThermalState.centered,segmentExchange,
    ← sum_Ico_consecutive (fun j => link hL h (j : Fin L)) ha hb,
    gibbs_add,add_smul]
  abel

omit [NeZero d] in
lemma centeredExchange_spin {q : One d} (hc : Commute h (total q)) (a b : ℕ) :
    Commute (centeredExchange hL h H a b) (charge q) := by
  rw [centeredExchange,ThermalState.centered]
  apply Commute.sub_left
  · unfold segmentExchange
    exact Commute.sum_left _ _ _ (fun i _ => link_charge hL hc (↑(i:ℕ) : Fin L))
  exact (Commute.one_left _).smul_left _

lemma centeredExchange_zero (hh : Hᴴ = H) (a b : ℕ) :
    gibbs H 1 (centeredExchange hL h H a b) = 0 := by
  rw [centeredExchange,ThermalState.centered,gibbs_sub,gibbs_smul,gibbs_one _ _ hh,
    mul_one,sub_self]

lemma centeredExchange_norm (hh : Hᴴ = H) (hb : b ≤ L) :
    ‖centeredExchange hL h H a b‖ ≤ 2*‖h‖ * L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [centeredExchange]
  refine (norm_centered_le H 1 hh (segmentExchange hL h a b)).trans ?_
  unfold segmentExchange
  rw [mul_assoc, mul_comm ‖h‖]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sum_le_of_le (Ico a b) fun i _ => link_norm hL h (i:Fin (n+1))).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-a ≤ n+1 by omega)) (norm_nonneg _)

omit [NeZero d] in
lemma centeredExchange_interval [NeZero m] (a b : ℕ) :
    OnInterval m a (b+1) (centeredExchange hL h H (m*a) (m*b)) := by
  apply OnInterval.center
  refine OnInterval.iff.mpr fun X hx => Commute.sum_right _ _ _ ?_
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  apply local_link hL h
  intro i hi Z
  obtain ⟨k,rfl⟩ := mem_segment.mp hi
  have ht := NeZero.pos m
  simpa only [Nat.cast_add] using hx (j+k.val) (by omega) (by rw [Nat.mul_succ]; omega) Z

theorem centeredExchange_deriv (hh : hᴴ = h) (hi : Invariant V h) (ht : Test V h σ (V.act v))
    (ha : a ≤ b) (hb : b < L) :
    spinDeriv (centeredExchange hL h H a b) (ordered V (V.act v) L) =
      (σ:ℂ) • (loc (a:Fin L) (V.act v) - loc (b:Fin L) (V.act v)) := by
  let Y := ordered V (V.act v) L
  have hy : adM Y 1 = 0 := by rw [ad_apply,mul_one,one_mul,sub_self]
  have he (j : ℕ) (hj : j ∈ Ico a b) :
      adM Y (link hL h (j:Fin L)) =
        (Complex.I*σ) • (loc (j : Fin L) (V.act v) - loc ((↑(j+1)):Fin L) (V.act v)) := by
    have ht' : (j : Fin L) ≠ -1 := by
      have hj' := (mem_Ico.mp hj).2
      intro h
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
      have h' := congrArg Fin.val h
      rw [Fin.coe_neg_one,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h'
      omega
    rw [Nat.cast_add,Nat.cast_one]
    exact ht.link_away hh hi hL ht'
  change Complex.I • adM _ Y = _
  rw [ad_skew,centeredExchange,ThermalState.centered,map_sub,map_smul,hy,smul_zero,sub_zero,
    segmentExchange,map_sum,sum_congr rfl he,← Finset.smul_sum]
  have hs := Finset.sum_Ico_sub (fun j : ℕ => loc (j : Fin L) (V.act v)) ha
  simp only [sum_sub_distrib] at hs
  rw [sum_sub_distrib,← neg_sub,hs,neg_sub,smul_neg,smul_smul,← mul_assoc,
    Complex.I_mul_I,neg_one_mul,neg_smul,neg_neg]

end Periodic
end Kpz.Yangian
