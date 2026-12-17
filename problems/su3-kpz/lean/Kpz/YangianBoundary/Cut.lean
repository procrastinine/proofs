import Kpz.YangianBoundary.Erasure

/-!
# Cutting an open row into cells

Once a middle word contains enough ordinary sites, its earlier
letters have no effect on the cost of appending another word.
In particular, grouping into such words gives an exact nearest
neighbor interaction, including when extra registers are present.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {p : Fin L} {i : Fin L} {l k r : Word p} {n : ℕ} {x : Flows}

lemma nodes_append (k l : Word p) : nodes (k++l) = nodes k ++ nodes l := List.map_append

lemma log_append (l r : Word p) (u : ℝ) :
    logarithm Q (l++r) u = logarithm Q l u + carry Q l (logarithm Q r) u := by
  have he := ((smooth_diff (smooth_row Q l) u).fun_mul (smooth_diff (smooth_row Q r) u)).deriv
  have hd : deriv (row Q (l++r)) u =
      deriv (row Q l) u * row Q r u + row Q l u * deriv (row Q r) u := by
    rw [funext (row_append Q l r)]
    exact he
  rw [logarithm,hd,row_append,conjTranspose_mul,add_mul]
  simp only [logarithm,carry,mul_assoc]
  rw [← mul_assoc (row Q r u), (row_unitary Q r u).2, one_mul]

lemma order_append (l r : Word p) (n : ℕ) :
    order Q (l++r) n = order Q l n + Complex.I •
      iteratedDeriv n (carry Q l (logarithm Q r)) 0 := by
  rw [order, funext (log_append Q l r), iteratedDeriv_fun_add
    (smooth_at (smooth_log Q l) n _) (smooth_at (smooth_carry Q l (smooth_log Q r)) n _),
    smul_add]
  rfl

lemma log_away (hi : i ≠ p) (hr : i ∉ nodes r) : avoids d i (logarithm Q r) := by
  intro t A
  have h := commute_iterated (smooth_row Q r) (away_site Q hi hr A) 1 t
  rw [iteratedDeriv_one] at h
  exact h.symm.mul_left (comm_conjTranspose_of_unitary (row_unitary Q r t).2
    (away_site Q hi hr A t).symm)

lemma no_probe (hd : (nodes (l++r)).Nodup) :
    ∀ i ∈ nodes l, avoids d i (logarithm Q r) := by
  rw [nodes_append] at hd
  intro i hi
  refine log_away Q ?_ (hd.disjoint hi)
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  exact a.fresh.symm

lemma order_local (hd : (nodes (k++l++r)).Nodup) (hn : n < ordinary l) :
    order Q (k++l++r) n - order Q (k++l) n = order Q (l++r) n - order Q l n := by
  have he := truncate Q ((List.nodup_append'.mp ((nodes_append _ _).symm ▸ hd)).1)
    (smooth_log Q r) (no_probe Q hd) hn
  rw [order_append Q (k++l),order_append Q l r,he n le_rfl,add_sub_cancel_left,
    add_sub_cancel_left]

theorem cut (hd : (nodes (k++l++r)).Nodup) (hx : width x ≤ ordinary l) :
    interaction Q (k++l++r) x - interaction Q (k++l) x =
      interaction Q (l++r) x - interaction Q l x := by
  simp only [interaction_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  exact Finset.sum_congr rfl fun n hn => congrArg ((x n) • ·)
    (order_local Q hd (by have := width_le.mp hx n hn; omega))

theorem outside (hi : i ≠ p) (hr : i ∉ nodes r) (x : Flows) (A : One d) :
    Commute (interaction Q r x) (loc i A) := by
  rw [interaction_sum]
  refine Commute.sum_left _ _ _ fun n _ => Commute.smul_left ?_ _
  exact ((commute_iterated (smooth_log Q r) (fun t => (log_away Q hi hr t A).symm)
    n 0).smul_right Complex.I).symm

theorem probe_free (hd : (nodes (l++r)).Nodup) (hx : width x ≤ ordinary l) (A : One d) :
    Commute (interaction Q (l++r) x - interaction Q l x) (loc p A) := by
  simp only [interaction_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Commute.sum_left _ _ _ fun n hn => Commute.smul_left ?_ _
  rw [order_append, add_sub_cancel_left]
  have hu := width_le.mp hx n hn
  obtain ⟨g,hg,he,hp,_⟩ := propagates Q
    (show (nodes l).Nodup from (List.nodup_append'.mp (by rwa [← nodes_append])).1)
    (smooth_log Q r) (no_probe Q hd) (n := n) (by omega)
  exact ((same_commute he hg (fun t => (hp t A).symm)).smul_right _).symm

end Kpz.Yangian.BoundaryRow
