import Kpz.YangianEnergy.Fourth
import Kpz.ThermalState.Invariance

/-!
# The physical spin current on a ring

The outgoing current across each bond is minus the derivative of
the spin at its left endpoint due to that bond. Both the spin and
the current are equivariant in the spin direction. At zero field,
the adjoint Casimir forces each of their Gibbs means to vanish.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Periodic

variable {d N L : ℕ} [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} (hL : 4 ≤ L)

def charge (q : One d) : ChainOp d L := ∑ i, loc i q

def outgoing (h : Two d) (q : One d) (i : Fin L) :=
  -Complex.I • adM (link hL h i) (loc i q)

def spinCurrent (h : Two d) (q : One d) := ∑ i : Fin L, outgoing hL h q i

omit [NeZero L] in
lemma charge_star (hq : qᴴ = q) : (charge (L := L) q)ᴴ = charge q := by
  simp only [charge, conjTranspose_sum, conjTranspose_loc, hq]

lemma link_charge (hq : Commute h (total q)) (i : Fin L) :
    Commute (link hL h i) (charge q) := pair_charge _ hq

lemma hamiltonian_charge (hq : Commute h (total q)) :
    Commute (hamiltonian hL h) (charge q) :=
  Commute.sum_left _ _ _ fun i _ => link_charge hL hq i

lemma hamiltonian_star (hh : hᴴ = h) : (hamiltonian hL h)ᴴ = hamiltonian hL h := by
  rw [hamiltonian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => link_star hL hh i

lemma outgoing_star (hh : hᴴ = h) (hq : qᴴ = q) (i : Fin L) :
    (outgoing hL h q i)ᴴ = outgoing hL h q i := by
  rw [outgoing, conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, link_star hL hh,
    conjTranspose_loc, hq, ← neg_sub, smul_neg, neg_smul]

lemma spinCurrent_star (hh : hᴴ = h) (hq : qᴴ = q) :
    (spinCurrent hL h q)ᴴ = spinCurrent hL h q := by
  rw [spinCurrent, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => outgoing_star hL hh hq i

lemma outgoing_right (hq : Commute h (total q)) (i : Fin L) :
    outgoing hL h q i = Complex.I • adM (link hL h i) (loc (i+1) q) := by
  have he := ad_eq_zero (hq.map (pair (next_ne hL i).symm)).eq
  rw [total_apply, map_add, pair_kron, pair_kron, loc_one, loc_one, mul_one, one_mul,
    map_add] at he
  rw [outgoing, neg_smul, ← smul_neg, link, neg_eq_of_add_eq_zero_right he]

theorem spin_continuity (hq : Commute h (total q)) (i : Fin L) :
    Complex.I • adM (hamiltonian hL h) (loc i q) =
      outgoing hL h q (i-1) - outgoing hL h q i := by
  have he (j : Fin L) : Complex.I • adM (loc i q) (link hL h j) =
      (if j = i then outgoing hL h q i else 0) -
      (if j = i-1 then outgoing hL h q (i-1) else 0) := by
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_right (prev_ne hL i).symm, sub_zero, ad_skew, smul_neg,
        outgoing, neg_smul]
    rw [ite_eq_right hji]
    by_cases hm : j = i-1
    · subst j
      rw [ite_eq_left rfl, zero_sub, ad_skew, smul_neg, outgoing_right hL hq, sub_add_cancel]
    rw [ite_eq_right hm, sub_zero, link,
      ad_eq_zero (loc_pair (next_ne hL j).symm (Ne.symm hji)
        (fun hz => hm (eq_sub_of_add_eq hz.symm)) q h).eq, smul_zero]
  rw [hamiltonian, ad_skew, map_sum, smul_neg, Finset.smul_sum,
    Finset.sum_congr rfl (fun j _ => he j)]
  simp only [Finset.sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, neg_sub]

omit [NeZero L] in
/-- Lie-equivariant local observables have zero mean in any invariant Gibbs state. -/
theorem gibbs_equivariant {H : ChainOp d L}
    (hi : ∀ a, Commute H (charge (V.T a))) (F : One d →ₗ[ℂ] ChainOp d L)
    (hf : ∀ a Z, adM (charge (V.T a)) (F Z) = F (adM (V.T a) Z))
    (v : Fin N → ℝ) (β : ℝ) : gibbs H β (F (V.act v)) = 0 := by
  have hz : gibbs H β (F (V.cas (V.act v))) = 0 := by
    rw [Rep.cas, map_sum, gibbs_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    change gibbs H β (F (adM (V.T a) (adM (V.T a) (V.act v)))) = 0
    rw [← hf, ad_apply, gibbs_sub, gibbs_cycle H _ _ β (hi a), sub_self]
  rw [V.cas_act, map_smul, gibbs_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

omit [NeZero L] in
theorem gibbs_charge {H : ChainOp d L}
    (hi : ∀ a, Commute H (charge (V.T a))) (v : Fin N → ℝ) (β : ℝ) :
    gibbs H β (charge (V.act v)) = 0 := by
  rw [charge, gibbs_sum]
  exact Finset.sum_eq_zero fun i _ =>
    gibbs_equivariant hi (locL i) (fun _ _ => total_ad _ _ _) v β

theorem gibbs_spinCurrent {H : ChainOp d L}
    (hh : ∀ a, Commute H (charge (V.T a))) (hi : Invariant V h) (v : Fin N → ℝ) (β : ℝ) :
    gibbs H β (spinCurrent hL h (V.act v)) = 0 := by
  rw [spinCurrent, gibbs_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [outgoing, gibbs_smul]
  suffices gibbs H β (adM (link hL h i) (loc i (V.act v))) = 0 by rw [this, mul_zero]
  refine gibbs_equivariant hh ((adM (link hL h i)).comp (locL i)) ?_ v β
  intro a Z
  change adM (charge (V.T a)) (adM (link hL h i) (loc i Z)) = adM _ (loc i _)
  rw [ad_comm (link_charge hL (show Commute h (total (V.T a)) from hi a) i).symm.eq,
    charge, total_ad]

end Kpz.Yangian.Periodic
