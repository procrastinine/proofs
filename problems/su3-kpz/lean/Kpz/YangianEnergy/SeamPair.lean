import Kpz.YangianEnergy.OpenMotion

/-!
# The difference between an ordered charge on a ring and on an interval

A term supported at the two ends need not commute locally with the
ordered spin. Its commutator is a sum of end terms and products of one
total spin with an end term. The latter factors are commutators with
partial spins and have zero mean in any invariant state.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

namespace Periodic
open Kpz.ThermalState Kpz.ThermalState.Block Fin.NatCast

variable {r : ℕ} {R H : ChainOp d L}

omit [NeZero d] in
lemma Apart.origin {k : Fin L} (hk : Apart r k 0) : r < k.val ∧ k.val + r < L := by
  constructor
  · by_contra! h
    apply hk (Nat.zero_le _) h
    simp
  · by_contra! h
    apply hk (show L-k.val ≤ r by omega) (Nat.zero_le _)
    have he := congrArg (fun n : ℕ => (n : Fin L)) (Nat.add_sub_of_le k.isLt.le)
    simpa only [Nat.cast_add,Fin.cast_val_eq_self,Fin.natCast_self,Nat.cast_zero,add_zero] using he

omit [NeZero d] in
lemma Around.ad_subset (hR : Around 0 r R) (s : Finset (Fin L)) (q : One d) :
    Around 0 r (adM R (∑ j ∈ s, loc j q)) := by
  rw [map_sum]
  apply Around.sum
  intro j _
  by_cases hj : Apart r j 0
  · rw [ad_eq_zero (hR j hj q).symm.eq]
    exact fun _ _ _ => Commute.zero_right _
  exact hR.bracket fun k hk Z => loc_comm (show k ≠ j from fun h => hj (h ▸ hk)) Z q

omit [NeZero d] in
lemma Around.ad_agree (hR : Around 0 r R) (s t : Finset (Fin L)) (q : One d)
    (hs : ∀ j, ¬ Apart r j 0 → (j ∈ s ↔ j ∈ t)) :
    adM R (∑ j ∈ s, loc j q) = adM R (∑ j ∈ t, loc j q) := by
  rw [map_sum, map_sum]
  have h (u : Finset (Fin L)) :
      (∑ j ∈ u, adM R (loc j q)) = ∑ j : Fin L, if j ∈ u then adM R (loc j q) else 0 := by
    rw [← sum_filter]
    simp
  rw [h,h]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Apart r j 0
  · simp [ad_eq_zero (hR j hj q).symm.eq]
  simp only [hs j hj]

/-- Spins in the first and last sites touched by an end operator. -/
def headSites (L r : ℕ) := univ.filter (fun j : Fin L => j.val ≤ r)
def tailSites (L r : ℕ) := univ.filter (fun j : Fin L => L ≤ j.val + r)

omit [NeZero d] [NeZero L] in
lemma pair_derivation (R : ChainOp d L) (p q : One d) :
    adM R (pairSum p q L) =
      (∑ j, adM R (left j p) * loc j q) +
      ∑ i, loc i p * adM R (∑ j ∈ Ioi i, loc j q) := by
  rw [pairSum,map_sum]
  simp only [ad_mul,sum_add_distrib,left,sum_mul,map_sum,Finset.mul_sum]
  apply congrArg (_ + ·)
  have h₁ (j : Fin L) : (Iio j) = univ.filter (fun i : Fin L => i < j) := by ext; simp
  have h₂ (i : Fin L) : (Ioi i) = univ.filter (fun j : Fin L => i < j) := by ext; simp
  simp only [h₁,h₂,sum_filter]
  rw [sum_comm]

omit [NeZero d] in
theorem Around.pair_residual (hR : Around 0 r R) (p q : One d) :
    Around 0 r (adM R (pairSum p q L) -
      (charge q * adM R (∑ i ∈ headSites L r, loc i p) +
       charge p * adM R (∑ j ∈ tailSites L r, loc j q))) := by
  rw [pair_derivation,charge,charge,sum_mul,sum_mul,add_sub_add_comm,
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply Around.add
  · apply Around.sum
    intro j _
    have hh := hR.ad_subset (headSites L r) p
    by_cases hj : Apart r j 0
    · have he := hR.ad_agree (Iio j) (headSites L r) p (fun i hi => by
        obtain ⟨hl,hr⟩ := hj.origin
        have hb : i.val ≤ r ∨ L ≤ i.val+r := by
          by_contra! h
          exact hi (Apart.of_interval h.1 h.2)
        simp only [mem_Iio,headSites,mem_filter,mem_univ,true_and,Fin.lt_def]
        omega)
      rw [left, he, (hh j hj q).eq,sub_self]
      exact fun _ _ _ => Commute.zero_right _
    have hz : Around 0 r (loc j q) := fun k hk Z =>
      loc_comm (show k ≠ j from fun h => hj (h ▸ hk)) Z q
    exact ((hR.ad_subset (Iio j) p).prod hz).sub (hz.prod hh)
  · apply Around.sum
    intro i _
    have hh := hR.ad_subset (tailSites L r) q
    by_cases hi : Apart r i 0
    · have he := hR.ad_agree (Ioi i) (tailSites L r) q (fun j hj => by
        obtain ⟨hl,hr⟩ := hi.origin
        have hb : j.val ≤ r ∨ L ≤ j.val+r := by
          by_contra! h
          exact hj (Apart.of_interval h.1 h.2)
        simp only [mem_Ioi,tailSites,mem_filter,mem_univ,true_and,Fin.lt_def]
        omega)
      rw [he,sub_self]
      exact fun _ _ _ => Commute.zero_right _
    have hz : Around 0 r (loc i p) := fun k hk Z =>
      loc_comm (show k ≠ i from fun h => hi (h ▸ hk)) Z p
    exact (hz.prod (hR.ad_subset (Ioi i) q)).sub (hz.prod hh)

omit [NeZero d] [NeZero L] in
theorem mean_subset_ad (hh : ∀ a, Commute H (charge (V.T a)))
    (hr : ∀ a, Commute R (charge (V.T a))) (s : Finset (Fin L)) (v : Fin N → ℝ) :
    gibbs H 1 (adM R (∑ i ∈ s, loc i (V.act v))) = 0 := by
  rw [map_sum,gibbs_sum]
  refine sum_eq_zero fun i _ => ?_
  refine gibbs_equivariant hh ((adM R).comp (locL i)) ?_ v 1
  intro a Z
  change adM (charge (V.T a)) (adM R (loc i Z)) = adM R (loc i _)
  rw [ad_comm (hr a).symm.eq,charge,total_ad]

omit [NeZero d] [NeZero L] in
theorem ordered_real (V : Rep G (Fin d)) (v : Fin N → ℝ) (L : ℕ) :
    ordered V (V.act v) L =
      ∑ a, pairSum (V.act (fun e => ∑ c, G.f a c e * v c)) (V.act (Pi.single a 1)) L := by
  rw [ordered,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [V.act_single, pairSum, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ad_apply, V.comm_act, left]
  simp only [loc_smul, ← Finset.smul_sum,smul_mul_assoc,smul_smul,neg_mul,Complex.I_mul_I,
    neg_neg,one_smul]

end Periodic
end Kpz.Yangian
