import Kpz.Profile.ScatterSiteExtension

/-!
# A finite buffer to the left of a local observable

The gates in the original interval are exactly the padded row.
Those in the earlier buffer commute with every observable padded
from that interval.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d b r : ℕ} [NeZero d]
  (G : Gate α d)

lemma padded_segment (p : ℤ) (b r : ℕ) :
    extendSite α (padHom d p b r) G.Ug = G.Pk b r := by
  have he (j : ℕ) (hj : j ≤ r) :
      extendSite α (padHom d p b r) (G.Uk j) = G.Pk b j := by
    induction j with
    | zero => rw [Gate.Uk, Gate.Pk, map_one]
    | succ j ih =>
      rw [G.Uk_succ (by omega), map_mul, ih (by omega), Gate.Rg, padHom_gate, Gate.Pk,
        dite_eq_left (by omega)]
      rfl
  rw [← G.Uk_eq_Ug, he r le_rfl]

lemma buffered_row (p : ℤ) (b r : ℕ) :
    G.Ug (r := b+r) = extendSite α (padHom d p b r) G.Ug * G.Uk b := by
  rw [padded_segment, ← G.Uk_eq_Ug, G.Uk_add]

lemma padded_commute_loc (p : ℤ) (B : Matrix (Cfg d r) (Cfg d r) ℂ)
    {j : Fin (b+r)} (hj : j.val < b) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (padHom d p b r B) (loc j A) := by
  apply Commute.symm
  rw [← Kpz.Setting.complete B, map_sum]
  refine Commute.sum_right _ _ _ fun v _ => ?_
  rw [map_smul, Fv, padHom_tensor]
  apply Commute.smul_right
  refine comm_tpv (Finset.univ.erase j) (fun k hk =>
    comm_loc_of_ne (Ne.symm (Finset.ne_of_mem_erase hk)) _) _ ?_
  intro i hi
  have he : i = j := by simpa using hi
  subst i
  rw [padF, dite_eq_right (fun h => hj.not_ge h.1)]

lemma padded_commute_buffer (p : ℤ) (b : ℕ) (B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Commute (G.Uk b) (siteHom α (Cfg d (b+r)) (padHom d p b r B)) := by
  apply Commute.symm
  exact (G.commute_Uk b fun _ hj => G.commute_siteHom_Rg
    (fun _ _ => (padded_commute_loc p B hj _).eq)).1

def localConjugate (G : Gate α d) (B : Matrix (Cfg d r) (Cfg d r) ℂ) :=
  G.Ugᴴ * siteHom α (Cfg d r) B * G.Ug

lemma padded_conjugate (p : ℤ) (b : ℕ) (B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    localConjugate G (padHom d p b r B) =
      (G.Uk b)ᴴ * (extendSite α (padHom d p b r) (localConjugate G B)) * G.Uk b := by
  rw [localConjugate, localConjugate, buffered_row G p b r, conjTranspose_mul,
    map_mul, map_mul, extendSite_phys, ← extendSite_adj _ (padHom_adj _ _)]
  simp only [Matrix.mul_assoc]

lemma segment_commute (H : Gate α d) (b r : ℕ)
    (h : ∀ i j : Fin (b+r), i ≠ j → Commute (G.Rg i) (H.Rg j)) :
    Commute (G.Uk b (r := b+r)) (H.Pk b r) := by
  have he (j : Fin (b+r)) (hj : b ≤ j.val) : Commute (G.Uk b) (H.Rg j) := by
    rw [G.Uk_eq_Ul, Gate.Ul]
    apply Commute.symm
    refine commute_word fun i hi => (h i j ?_).symm
    intro e
    subst i
    exact (lk_lt b j hi).not_ge hj
  suffices ∀ k, k ≤ r → Commute (G.Uk b (r := b+r)) (H.Pk b k) from this _ le_rfl
  intro k hk
  induction k with
  | zero => rw [Gate.Pk]; exact Commute.one_right _
  | succ k ih =>
    rw [Gate.Pk, dite_eq_left (by omega)]
    exact (he _ (by simp)).mul_right (ih (by omega))

lemma unitary_commute_adjoint {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : Commute A B) (hb : Bᴴ * B = 1) : Commute A Bᴴ := by
  apply IsUnit.mul_right_cancel (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp hb))
  rw [Matrix.mul_assoc, hb, Matrix.mul_one, Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc,
    hb, Matrix.one_mul]

lemma conjugate_commute (H : Gate α d) (p : ℤ) (b : ℕ) (B : Matrix (Cfg d r) (Cfg d r) ℂ)
    (h : ∀ i j : Fin (b+r), i ≠ j → Commute (G.Rg i) (H.Rg j)) :
    Commute (G.Uk b) (extendSite α (padHom d p b r) (localConjugate H B)) := by
  have hc : Commute (G.Uk b) (extendSite α (padHom d p b r) H.Ug) := by
    rw [padded_segment]
    exact segment_commute G H _ _ h
  have hu : (extendSite α (padHom d p b r) H.Ug)ᴴ * extendSite α (padHom d p b r) H.Ug = 1 := by
    rw [extendSite_adj _ (padHom_adj _ _), ← map_mul, (H.Ug_unitary (r := r)).1, map_one]
  rw [localConjugate, map_mul, map_mul, extendSite_phys, ← extendSite_adj _ (padHom_adj _ _)]
  exact ((unitary_commute_adjoint hc hu).mul_right
    (padded_commute_buffer G p b B)).mul_right hc

end Kpz.Profile.Scatter
