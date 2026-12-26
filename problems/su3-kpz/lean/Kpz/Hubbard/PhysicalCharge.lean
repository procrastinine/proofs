import Kpz.Hubbard.FreeInterval

/-!
# The spin Yangian charge in the normalization of the Hubbard Hamiltonian

In this normalization the coefficient of the ordered pairs is U.
The correction on each bond is exactly its spin current, and the
time derivative of the charge is independent of U.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

variable (U : ℝ)

set_option maxRecDepth 100000 in
lemma hop_right_table : (-kin)*right weight - right weight*(-kin) = cur hh := by decide +kernel

/-- The local flow of a site observable through a hopping bond. -/
def hoppingCurrent (q : One 4) : Obs 4 2 := spinDeriv kinetic (loc 1 q)

lemma hoppingCurrent_eq (q : One 4) : (hubbard U 0).jcur2 q = hoppingCurrent q := by
  change spinDeriv (kinetic + loc 0 (onsite U 0)) (loc 1 q) = _
  have hc := loc_comm (by decide : (0:Fin 2) ≠ 1) (onsite U 0) q
  rw [spinDeriv,Matrix.add_mul,Matrix.mul_add,hc,add_sub_add_right_eq_sub]
  rfl

theorem spin_bond_current (hU : U ≠ 0) :
    (U:ℂ) • bondTerm U 2 = hoppingCurrent (spin 2) := by
  have h : loc (1 : Fin 2) (spin 2) = (2:ℂ)⁻¹ • base (right weight) := by
    rw [← pairHom_two,pairHom_right]
    exact loc_smul _ _ _
  have h' : bondTerm U 2 = (2:ℂ)⁻¹ • (Complex.I/(U:ℂ)) • base (cur hh) := rfl
  rw [h',hoppingCurrent,h,spinDeriv,kinetic,← map_neg,mul_smul_comm,
    smul_mul_assoc,← smul_sub,← map_mul,← map_mul,← map_sub,hop_right_table]
  simp only [smul_smul]
  congr 1
  have hu := Complex.ofReal_ne_zero.mpr hU
  field_simp

/-- The sum of the currents on all bonds and the ordered spin pairs
on all sites of the interval. -/
def spinYangian (U : ℝ) (n : ℕ) : Obs 4 (n+1) :=
  (∑ i : Fin n, padL 4 0 (n+1) i.val 2 (hoppingCurrent (spin 2))) +
  (U:ℂ) • Cartesian.pairs (Pattern.spinAt spin (n+1)) 0 (n+1) 2

theorem spinYangian_eq (hU : U ≠ 0) (n : ℕ) :
    spinYangian U n = (U:ℂ) • (spinPattern U).charge (n+1) := by
  let P := spinPattern U
  let F := P.family (n+1)
  let t := F.active (P.inside (n+1)) 0 (n+1)
  have hs : ∑ i : Fin n, padL 4 0 (n+1) i.val 2 (hoppingCurrent (spin 2)) =
      (U:ℂ) • ∑ x ∈ t, F.z x 2 := by
    rw [smul_sum]
    refine sum_bij (fun i _ => ((),i.val)) (fun i _ => ?_)
      (fun _ _ _ _ h => Fin.ext (congrArg Prod.snd h)) (fun x hx => ?_) (fun i _ => ?_)
    · have hi : i.val+P.width () ≤ n+1 := by rw [show P.width () = 2 from rfl]; omega
      exact mem_filter.mpr ⟨(P.mem_inside).mpr hi,Nat.zero_le _,hi⟩
    · have hh : x.2+2 ≤ n+1 := (mem_filter.mp hx).2.2
      exact ⟨⟨x.2,by omega⟩,mem_univ _,rfl⟩
    · have hi : i.val+P.width () ≤ n+1 := by rw [show P.width () = 2 from rfl]; omega
      rw [← spin_bond_current U hU,map_smul]
      exact congrArg ((U:ℂ) • ·) (P.place_fits ((),i.val) hi 2).symm
  rw [spinYangian,hs,add_comm ((U:ℂ) • ∑ x ∈ t, F.z x 2),Pattern.charge,Cartesian.Family.corrected,Cartesian.Family.Z,
    Pi.add_apply,smul_add,Finset.sum_apply]
  simp only [one_smul]
  rfl

theorem spinYangian_derivative (hU : U ≠ 0) (n : ℕ) :
    spinDeriv (energy U 0 n) (spinYangian U n) =
      (2:ℂ) • (loc 0 (spin 2) - loc (Fin.last n) (spin 2)) := by
  have he : spinDeriv (energy U 0 n) ((spinPattern U).charge (n+1)) =
      ((2/U:ℝ):ℂ) • (loc 0 (spin 2) - loc (Fin.last n) (spin 2)) :=
    spin_boundary U 0 hU _ (Nat.zero_le _) 2
  rw [spinYangian_eq U hU,spinDeriv,mul_smul_comm,smul_mul_assoc,← smul_sub,
    smul_comm Complex.I,← spinDeriv,he,smul_smul,Complex.ofReal_div,Complex.ofReal_ofNat,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hU)]

theorem free_spin_current {n : ℕ} (i : Fin n) (q : One 4) (hq : (hubbard U 0).Conserves q) :
    ThermalState.current (energy U 0 n) (Yangian.left i.succ q) =
      padL 4 0 (n+1) i.val 2 (hoppingCurrent q) := by
  have hc : Commute (loc (Fin.last n) (onsite U 0)) (Yangian.left i.succ q) :=
    Commute.sum_right _ _ _ fun j hj =>
      loc_comm (by rw [mem_Iio] at hj; exact ne_of_gt (hj.trans_le (Fin.le_last _))) _ _
  rw [← hoppingCurrent_eq U,← SpinMoment.current_bond hq,energy_last,ThermalState.current,
    spinDeriv,Matrix.add_mul,Matrix.mul_add,hc.eq,add_sub_add_right_eq_sub]
  rfl


end Kpz.Hubbard
