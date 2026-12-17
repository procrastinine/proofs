import Kpz.ThermalCells.SiteLimit
import Kpz.YangianEnergy.UniformRing

/-!
# Exponential decay at physical separations

A static pair on a ring can be placed in the interior of two
separated cells. The separation in sites controls the separation
in cells up to one rounding error, uniformly in the size of the ring.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

open Kpz.Singlet Kpz.Experiment Kpz.ThermalTransport
open scoped Fin.CommRing


private lemma rate_sites {s : ℝ} (hs : 0 < s) (hs' : s < 1) (m : ℕ) [NeZero m] :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ r : ℕ, s ^ (r/m/4) ≤ s⁻¹ * ρ^r := by
  let k := m*4
  have hk : 0 < k := Nat.mul_pos (NeZero.pos _) (by decide)
  let ρ := s ^ (k:ℝ)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ < 1 := Real.rpow_lt_one hs.le hs' (by positivity)
  have hp : ρ^k = s := Real.rpow_inv_natCast_pow hs.le hk.ne'
  refine ⟨ρ,hρ,hρ',fun r => ?_⟩
  rw [← div_eq_inv_mul,le_div_iff₀ hs,← pow_succ,← hp,← pow_mul,Nat.div_div_eq_div_mul]
  apply pow_le_pow_of_le_one hρ.le hρ'.le
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    |>.trans_eq (Nat.mul_comm _ _))

omit [NeZero m] in
private lemma spin_slot_norm {L : ℕ} (i : Fin L) (j : Fin m) (q : One d) :
    ‖loc i (inside j q)‖ ≤ ‖q‖ :=
  (norm_loc_op_le _ _).trans ((reindex_norm_le _ _).trans (norm_loc_op_le _ _))

variable {x : Flows} (hx : width x ≤ m)
include hx

lemma pair_centered [NeZero n] {r : ℕ} (hr : r ≤ m*(n*8)) (q : One d) :
    Q.siteRing x q q 1 0 (r:ℤ) (m*(n*32)) =
      let i : Fin (n*32) := ⟨n*8,by have := NeZero.pos n; omega⟩
      let j : Fin (n*32) := ⟨n*8+r/m,by
        have := NeZero.pos n
        have := show r/m ≤ n*8 from Nat.div_le_of_le_mul hr
        omega⟩
      let a : Fin m := ⟨r%m, Nat.mod_lt _ (NeZero.pos m)⟩
      connected (hamiltonian (by have := NeZero.pos n; omega : 4 ≤ n*32)
        (Q.localTerm hx).bond) 1 (loc i (inside 0 q)) (loc j (inside a q)) := by
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  have hd := show r/m ≤ n*8 from Nat.div_le_of_le_mul hr
  let i : Fin (n*32) := ⟨n*8,by omega⟩
  let j : Fin (n*32) := ⟨n*8+r/m,by omega⟩
  let a : Fin m := ⟨r%m, Nat.mod_lt _ hm⟩
  have ha : ((r:ℤ):Fin (m*(n*32))) + index m (n*32) (i,0) = index m (n*32) (j,a) := by
    have hL : r + m*(n*8) < m*(n*32) := by
      rw [← Nat.mul_assoc] at hr
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      have := Nat.mul_pos hm hn
      omega
    rw [Int.cast_natCast]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast,index_val,index_val,Nat.mod_eq_of_lt (by omega : r < m*(n*32))]
    simp only [i,j,a,Fin.val_zero,zero_add,Nat.mod_eq_of_lt hL]
    rw [Nat.mul_add,← Nat.add_assoc,add_right_comm,Nat.mod_add_div]
  have ht := Q.translation_flow (hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos (n*32))))
  rw [siteRing,dite_eq_left (NeZero.ne _),sitePair_add ht q q 1 0 _ _ (index m (n*32) (i,0)),
    zero_add,ha,sitePair,connected_evo_change (pack d m (n*32)),Q.flow_grouped hx (by omega)]
  simp only [evo_zero_time]
  exact congrArg₂ (connected _ _) (cellMap_loc i 0 q) (cellMap_loc j a q)

theorem spin_ring_decay (q : One d) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ r : ℕ, r ≤ m*(n*8) →
        ‖Q.siteRing x q q 1 0 (r:ℤ) (m*(n*32))‖ ≤ C * ρ^r := by
  let h := (Q.localTerm hx).bond
  have hh : hᴴ = h := (Q.localTerm hx).bond_herm
  obtain ⟨U⟩ := UniformRing.exists_uniform (d^m) (norm_nonneg h)
  obtain ⟨ρ,hρ,hρ',hd⟩ := rate_sites U.rate U.decay m
  let K := max 2 (4*U.C)
  have hk : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hp := U.rate
  refine ⟨1+K*‖q‖^2*U.ρ⁻¹,ρ,by positivity,hρ,hρ',?_⟩
  intro n hn r hr
  let _ : NeZero n := ⟨by omega⟩
  have hu := show r/m ≤ n*8 from Nat.div_le_of_le_mul hr
  let i : Fin (n*32) := ⟨n*8,by omega⟩
  let j : Fin (n*32) := ⟨n*8+r/m,by omega⟩
  let a : Fin m := ⟨r%m, Nat.mod_lt _ (NeZero.pos _)⟩
  let g := r/m/4
  let X := loc i (inside (0:Fin m) q)
  let W := loc j (inside a q)
  have hx' : ‖X‖ ≤ ‖q‖ := spin_slot_norm ..
  have hw' : ‖W‖ ≤ ‖q‖ := spin_slot_norm ..
  have hL : 4 ≤ n*32 := by omega
  rw [Q.pair_centered (x:=x) hx hr q]
  change ‖connected (hamiltonian hL h) 1 X W‖ ≤ _
  refine le_trans (b:=K * U.ρ^g * ‖X‖ * ‖W‖) ?_ ?_
  · by_cases hg : g = 0
    · rw [hg,pow_zero,mul_one]
      refine (norm_connected _ _ (hamiltonian_star hL hh) _ _).trans ?_
      gcongr
      exact le_max_left ..
    have hg' : i.val+1+2*g+1 ≤ j.val := by
      change n*8+1+2*(r/m/4)+1 ≤ n*8+r/m
      change r/m/4 ≠ 0 at hg
      omega
    have h₁ : After g X :=
      (loc_after i _).weaken (by change r/m/4 ≤ n*8; omega)
    have h₂ : Before (n*32-g) W :=
      (loc_before j _).weaken (by change n*8+r/m+1 ≤ n*32-r/m/4; omega)
    refine (U.separated hh le_rfl hL h₁ (loc_before i _) (loc_after j _) h₂ hg'
      j.isLt.le).trans ?_
    gcongr
    exact le_max_right ..
  have he : K * U.ρ^g * ‖X‖ * ‖W‖ ≤ K * (U.ρ⁻¹*ρ^r) * ‖q‖ * ‖q‖ := by
    gcongr
    exact hd r
  refine he.trans ?_
  rw [add_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end Kpz.Yangian.RationalSquare
