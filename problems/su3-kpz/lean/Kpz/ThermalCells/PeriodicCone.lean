import Kpz.ThermalState.RealCone
import Kpz.YangianEnergy.OpenCut

/-!
# Real-time locality on a ring cut at one bond

The same open interval approximates both dynamics. In the Duhamel
formula for removing the seam, the evolved interior observable
commutes with the cut bond as long as the interval misses the ends.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Singlet Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n w r : ℕ} {h : Two d} {i : Fin (n+1)} {A : Obs d (n+1)}
    {K t : ℝ} (hL : 4 ≤ n+1)

theorem supported_link (W : Two d) (i : Fin n) :
    SupportedAt i.castSucc 1 (link hL W i.castSucc) := by
  intro j hj a b
  simp only [offset] at hj
  rw [siteMU_E,link]
  refine (loc_pair _ ?_ ?_ _ _).symm.eq
  · omega
  rw [show i.castSucc + 1 = i.succ by
    apply Fin.ext
    rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last i)]; rfl]
  intro he
  subst j
  simp only [Fin.val_succ,Fin.val_castSucc] at hj
  omega

theorem seam_commutes (hA : SupportedAt i w A) (hl : w < i.val)
    (hr : i.val + w < n) (h : Two d) : Commute (link hL h (Fin.last n)) A := by
  rw [link]
  refine (commute_pair _ (fun B => comm_loc_iff _ ?_ B) (fun B => comm_loc_iff _ ?_ B) _).symm
  · exact hA _ (by simp only [offset,Fin.val_last]; omega)
  have hz : Fin.last n + 1 = (0 : Fin (n+1)) := by
    apply Fin.ext
    rw [Fin.val_add_one,ite_eq_left rfl]; rfl
  exact hA _ (by rw [hz]; simp only [offset,Fin.val_zero]; omega)

variable [NeZero d]

lemma cut_difference (hh : hᴴ = h) :
    bondEnergy (openBond hh) (univ : Finset (Fin n)) - hamiltonian hL h =
      -link hL h (Fin.last n) := by
  rw [← open_sum hL hh, hamiltonian, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [unwrapped,ite_eq_left rfl,add_zero]
  simp only [unwrapped, ite_eq_right (Fin.castSucc_ne_last _),sub_add_eq_sub_sub,sub_self,zero_sub]

theorem compare_time (hh : hᴴ = h) (hA : SupportedAt i w A) (hk : 0 < K)
    (hK : 4 * ‖h‖ ≤ K) (hl : w+r < i.val) (hr : i.val + (w+r) < n) (ht : 0 ≤ t) :
    ‖evo (bondEnergy (openBond hh) (univ : Finset (Fin n))) t A -
      evo (hamiltonian hL h) t A‖ ≤
      (‖A‖ * (1/2:ℝ)^r)/2 * Real.exp (2*K*t) := by
  have hb : 4 * ‖(openBond hh).h‖ ≤ K :=
    (mul_le_mul_of_nonneg_left (toCfg_norm h) (by norm_num : (0:ℝ) ≤ 4)).trans hK
  refine evo_step (hamiltonian_star hL hh) ht hk ?_
    (B:=fun u => evo (nearH (openBond hh) i (w+r)) u A) ?_ (by positivity) ?_
  · rw [cut_difference hL hh,norm_neg]
    linarith [link_norm hL h (Fin.last n),norm_nonneg h]
  · intro u
    rw [cut_difference hL hh]
    exact (seam_commutes hL (hA.evolved _ (by omega : w ≤ w+r) u) hl hr h).neg_left
  intro u hu
  exact hA.truncate hk hb (by omega) hu

theorem truncate_time (hh : hᴴ = h) (hA : SupportedAt i w A) (hk : 0 < K)
    (hK : 4 * ‖h‖ ≤ K) (hl : w+r < i.val) (hr : i.val + (w+r) < n) (ht : 0 ≤ t) :
    ‖evo (hamiltonian hL h) t A - evo (nearH (openBond hh) i (w+r)) t A‖ ≤
      2 * (‖A‖ * (1/2:ℝ)^r * Real.exp (2*K*t)) := by
  rw [norm_sub_rev]
  have hb : 4 * ‖(openBond hh).h‖ ≤ K :=
    (mul_le_mul_of_nonneg_left (toCfg_norm h) (by norm_num : (0:ℝ) ≤ 4)).trans hK
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evo (bondEnergy (openBond hh)
    (univ : Finset (Fin n))) t A) _).trans ?_
  rw [norm_sub_rev _ (evo (bondEnergy (openBond hh) _) t A)]
  refine (add_le_add (hA.truncate hk hb (by omega : w+r ≤ n) ht)
    (compare_time hL hh hA hk hK hl hr ht)).trans ?_
  linarith [show 0 ≤ ‖A‖ * (1/2:ℝ)^r * Real.exp (2*K*t) by positivity]

end Kpz.Yangian.Periodic
