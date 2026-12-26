import Kpz.ThermalCells.RingWave
import Kpz.ThermalCells.Dipole
import Kpz.YangianBoundary.UniformSpreading

/-!
# The overlap of the cell spin and the cell current with the next charge

The sum of the microscopic currents on a ring of cells is the cell size times
the sum of the currents through the cell boundaries, up to a time derivative of
the spin dipoles of the cells. A time derivative has no overlap with conserved
charges. The overlap of the total cell spin, the total cell current and the next
charge is therefore given by the curvature of the static moments, which is
positive for every nonzero flow.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Rows.Finite Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalTransport Fin.NatCast
open scoped Topology Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Periodic

variable {d n : ℕ}

/-- The commutator with a sum of one-site observables is a sum of local commutators. -/
lemma link_total [NeZero n] (hL : 4 ≤ n) (h : Two d) (D : One d) (i : Fin n) :
    adM (link hL h i) (charge D) = link hL (adM h (total D)) i := by
  have hs : (charge D : ChainOp d n) = link hL (total D) i +
      ∑ j ∈ ({i,i+1} : Finset (Fin n))ᶜ, loc j D := by
    rw [charge,← Finset.sum_add_sum_compl {i,i+1},link,total_apply,map_add,pair_kron,pair_kron,
      loc_one,loc_one,mul_one,one_mul,sum_insert (by simp [(next_ne hL i).symm]),sum_singleton]
  have hz : adM (link hL h i) (∑ j ∈ ({i,i+1} : Finset (Fin n))ᶜ, loc j D) = 0 := by
    refine ad_eq_zero (Commute.sum_right _ _ _ fun j hj => ?_).eq
    have hn : j ≠ i ∧ j ≠ i+1 := by simpa using hj
    exact (loc_pair _ hn.1 hn.2 D h).symm
  rw [hs,map_add,hz,add_zero,link,link,link,ad_apply,ad_apply,map_sub,map_mul,map_mul]

lemma hamiltonian_total [NeZero n] (hL : 4 ≤ n) (h : Two d) (D : One d) :
    hamiltonian hL (Complex.I • adM h (total D)) =
      Complex.I • adM (hamiltonian hL h) (charge D) := by
  have h₁ : adM (hamiltonian hL h) (charge D) = ∑ i, adM (link hL h i) (charge D) := by
    simp only [hamiltonian,ad_apply,Finset.sum_mul,Finset.mul_sum,sum_sub_distrib]
  rw [h₁,hamiltonian,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [link_total,link,link,map_smul]

lemma hamiltonian_left [NeZero n] (hL : 4 ≤ n) (q : One d) :
    hamiltonian hL (q ⊗ₖ (1 : One d)) = charge q := by
  rw [hamiltonian,charge]
  refine sum_congr rfl fun i _ => ?_
  rw [link,pair_kron,loc_one,mul_one]

/-- A time derivative has no overlap with conserved observables. -/
lemma derivative_overlap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H X S : Matrix ι ι ℂ} (hX : Commute H X) (hS : Commute H S) (β : ℝ) (D : Matrix ι ι ℂ) :
    connected H β X (S*(Complex.I • adM H D)) = 0 := by
  have h₁ (Z : Matrix ι ι ℂ) : gibbs H β (H*Z - Z*H) = 0 := by
    rw [gibbs_sub,gibbs_cycle H H Z β (Commute.refl H),sub_self]
  have h₂ : S*(Complex.I • adM H D) = Complex.I • (H*(S*D) - S*D*H) := by
    rw [ad_apply,mul_smul_comm,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,hS.eq]
  have h₃ : X*(S*(Complex.I • adM H D)) = Complex.I • (H*(X*S*D) - X*S*D*H) := by
    rw [h₂,mul_smul_comm,mul_sub,← mul_assoc,← hX.eq]
    simp only [mul_assoc]
  rw [connected,h₃,h₂,gibbs_smul,gibbs_smul,h₁,h₁]
  simp

lemma connected_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (H X A B : Matrix ι ι ℂ)
    (β : ℝ) (z : ℂ) : connected H β X (A + z • B) = connected H β X A + z*connected H β X B := by
  simp only [connected,mul_add,mul_smul_comm,gibbs_add,gibbs_smul]
  ring

lemma connected_change {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (H X Y : Matrix ι ι ℂ) (β : ℝ) :
    connected (reindex e e H) β (reindex e e X) (reindex e e Y) = connected H β X Y := by
  rw [connected,← product_change,gibbs_change,gibbs_change,gibbs_change,connected]

lemma hamiltonian_add_smul [NeZero n] (hL : 4 ≤ n) (A B : Two d) (z : ℂ) :
    hamiltonian hL (A + z • B) = hamiltonian hL A + z • hamiltonian hL B := by
  simp only [hamiltonian,link,map_add,map_smul,sum_add_distrib,smul_sum]

/-- The overlap with a current that is a multiple of `J` up to a time derivative. -/
lemma overlap_split {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (e : ι ≃ κ) {H X S W : Matrix ι ι ℂ} {H' X' S' D J : Matrix κ κ ℂ} {z : ℂ}
    (hH : reindex e e H = H') (hX : reindex e e X = X') (hS : reindex e e S = S')
    (hW : reindex e e W = Complex.I • adM H' D + z • J)
    (hc : Commute H' X') (hs : Commute H' S') (β : ℝ) :
    connected H β X (S*W) = z*connected H' β X' (S'*J) := by
  rw [← connected_change e,product_change,hH,hX,hS,hW,mul_add,mul_smul_comm z,
    connected_add_smul,derivative_overlap hc hs,zero_add]

end Kpz.Yangian.Periodic

namespace Kpz.Yangian

lemma observe_overlap {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H Q X J : Matrix ι ι ℂ}
    (β : ℝ) (hh : Hᴴ = H) (hq : Qᴴ = Q) (hx : Xᴴ = X) (hj : Jᴴ = J)
    (hs : Commute H Q) (hc : Commute H X) (hp : Commute Q X) :
    let P := ThermalHierarchy.Ring.observe β hh hq hx hj hs hc hp
    gibbs P.H β (P.Q*P.X*P.J) = connected H β X (Q*J) := by
  intro P
  have h₁ : P.Q*P.X*P.J = P.X*(P.Q*P.J) := by rw [P.compat.eq,mul_assoc]
  rw [h₁]
  exact gibbs_centered_mul _ _ _ _

end Kpz.Yangian

namespace Kpz.Yangian.RationalSquare
open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)

/-- The spin dipole of a cell. -/
def cellDipole (q : One d) (m : ℕ) : One (d^m) := ∑ a : Fin m, (a.val:ℂ) • inside a q

/-- **The microscopic current of a cell** as the current through its boundary. -/
theorem current_bond : (Q.currentTerm hc v).bond =
    Complex.I • adM (Q.localTerm (Nat.le_of_succ_le hc)).bond (total (cellDipole (V.act v) m)) +
      (m:ℂ) • FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m) := by
  have h₁ : (Q.currentTerm hc v).bond = Complex.I • adM (Q.localTerm (Nat.le_of_succ_le hc)).bond
      (twoMap d m (dipole m (V.act v))) := by
    have h₂ (a : Fin m) : (Q.currentTerm hc v).op (m*2) (index m 2 (0,a)) =
        Complex.I • adM (Q.flowDensity (index m 2 (0,a)) c) (dipole m (V.act v)) := by
      refine anchored_dipole ((Q.flow_local c _).widen (Nat.le_of_succ_le hc))
        (Q.flowDensity_direction c _ v) ?_ m
      rw [index_val]
      simp only [Fin.val_zero,mul_zero]
      omega
    rw [LocalTerm.bond,LocalTerm.bond,sum_congr rfl fun a _ => h₂ a,← smul_sum,map_smul]
    congr 1
    have h₃ : ∑ a : Fin m, adM (Q.flowDensity (index m 2 (0,a)) c) (dipole m (V.act v)) =
        adM (∑ a : Fin m, Q.flowDensity (index m 2 (0,a)) c) (dipole m (V.act v)) := by
      simp only [ad_apply,Finset.sum_mul,Finset.mul_sum,sum_sub_distrib]
    rw [h₃,ad_apply,ad_apply,map_sub,map_mul,map_mul]
    rfl
  have h₂ : twoMap d m (dipole m (V.act v)) = total (cellDipole (V.act v) m) -
      (m:ℂ) • (cellSpin (V.act v) m ⊗ₖ (1 : One (d^m))) := by
    have h₃ : twoMap d m (dipole m (V.act v)) = ∑ a : Fin m, ((a.val:ℂ)-m) •
        (inside a (V.act v) ⊗ₖ (1 : One (d^m))) + ∑ a : Fin m, (a.val:ℂ) •
          ((1 : One (d^m)) ⊗ₖ inside a (V.act v)) := by
      rw [dipole,map_sum,← Equiv.sum_comp (index m 2),Fintype.sum_prod_type,Fin.sum_univ_two]
      congr 1
      · refine sum_congr rfl fun a _ => ?_
        rw [map_smul,twoMap_left,index_val]
        simp
      · refine sum_congr rfl fun a _ => ?_
        rw [map_smul,twoMap_right,index_val]
        simp
    have hk₁ (f : Fin m → One (d^m)) (B : One (d^m)) : (∑ a, f a) ⊗ₖ B = ∑ a, f a ⊗ₖ B := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
    have hk₂ (f : Fin m → One (d^m)) (B : One (d^m)) : B ⊗ₖ (∑ a, f a) = ∑ a, B ⊗ₖ f a := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
    rw [h₃,total_apply,cellDipole,cellSpin_sum,hk₁,hk₂,hk₁,smul_sum]
    simp only [smul_kronecker,kronecker_smul,sub_smul,sum_sub_distrib]
    abel
  have h₃ : Complex.I • adM (Q.localTerm (Nat.le_of_succ_le hc)).bond
      (cellSpin (V.act v) m ⊗ₖ (1 : One (d^m))) =
        -FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m) := by
    refine density_left _ ?_
    rw [cellSpin_sum]
    exact Q.cell_conserves v _
  rw [h₁,h₂,map_sub,map_smul,smul_sub,smul_comm Complex.I (m:ℂ),h₃,smul_neg,sub_neg_eq_add]

/-- The overlap on the ring of sites in terms of cells. -/
theorem counted_overlap (β : ℝ) (n : ℕ) [NeZero n] (hL : 4 ≤ n) :
    let P := Q.countedRing hc β v n
    gibbs P.H β (P.Q*P.X*P.J) = m*connected
      (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
      (hamiltonian hL (Q.localTerm ((width_shift c).trans hc)).bond)
      (hamiltonian hL (cellSpin (V.act v) m ⊗ₖ (1 : One (d^m)))*
        hamiltonian hL (FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m))) := by
  have hS : Commute (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond)
      (charge (cellSpin (V.act v) m)) := by
    refine hamiltonian_charge hL ?_
    rw [cellSpin_sum]
    exact Q.cell_conserves v _
  have hw := fit (L := n) hc
  have hX : Commute (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond)
      (hamiltonian hL (Q.localTerm ((width_shift c).trans hc)).bond) := by
    rw [← Q.flow_grouped _ hL,← Q.flow_grouped _ hL]
    have h₄ : Commute (Q.flow (m*n) c) (Q.flow (m*n) (shift c)) :=
      Q.flow_commute (by omega) ((width_shift c).trans hw)
    exact h₄.map (reindexAlgEquiv ℂ ℂ (pack d m n))
  have hW : reindex (pack d m n) (pack d m n) (Q.flowCurrent (m*n) c (V.act v)) =
      Complex.I • adM (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond)
        (charge (cellDipole (V.act v) m)) +
      (m:ℂ) • hamiltonian hL (FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m)) := by
    rw [Q.current_grouped hc v hL,Q.current_bond hc v,hamiltonian_add_smul,hamiltonian_total]
  rw [hamiltonian_left,Q.countedRing_eq]
  exact (observe_overlap β _ _ _ _ _ _ _).trans (overlap_split (pack d m n)
    (Q.flow_grouped (Nat.le_of_succ_le hc) hL) (Q.flow_grouped ((width_shift c).trans hc) hL)
    (charge_grouped _) hW hX hS β)

/-- **The overlap of the cell spin and the cell current with the next charge.** -/
theorem cell_overlap (β : ℝ) (hv : V.act v ≠ 0) (hne : c ≠ 0) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ [NeZero n] (hL : 4 ≤ n), κ ≤
      ‖connected (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
        (hamiltonian hL (Q.localTerm ((width_shift c).trans hc)).bond)
        (hamiltonian hL (cellSpin (V.act v) m ⊗ₖ (1 : One (d^m)))*
          hamiltonian hL (FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m)))/n‖ := by
  let F : ℝ →ₗ[ℝ] Flows := LinearMap.toSpanSingleton ℝ Flows c
  have hF : F 1 = c := by simp [F]
  have hw (z : ℝ) : width (F z) + 1 ≤ m := by
    refine le_trans (Nat.succ_le_succ (width_le.mpr fun n hn => width_le.mp le_rfl n ?_)) hc
    exact Finsupp.support_smul hn
  obtain ⟨κ,hκ⟩ : ∃ κ, κ = G.Cadj/2*hess (Q.moment v) (β • c) (shift c) (shift c) := ⟨_,rfl⟩
  have hκ₀ : 0 < κ := by
    rw [hκ]
    exact mul_pos (half_pos G.Cadj_pos) (Q.successor_response v hv hne β).1
  have h : Tendsto (fun n : ℕ => let P := Q.countedRing hc β v n
      (gibbs P.H β (P.Q*P.X*P.J)).re/(m*n:ℕ)) atTop (𝓝 κ) := by
    have h₁ := (Q.ring_curvature_compact v F hv (isCompact_singleton (x := ((1:ℝ),β)))
      hw).tendsto_at (Set.mem_singleton _)
    have hr (n : ℕ) : Q.countedRing (hw 1) β v n = Q.countedRing hc β v n := by
      congr 1
    rw [hκ]
    have h₂ := h₁.congr (f₂ := fun n : ℕ => let P := Q.countedRing hc β v n
      (gibbs P.H β (P.Q*P.X*P.J)).re/(m*n:ℕ)) fun n => by
        dsimp only
        rw [← hr n]
    simp only [hF] at h₂
    exact h₂
  refine ⟨κ/2,by positivity,?_⟩
  filter_upwards [h.eventually_const_lt (half_lt_self hκ₀),eventually_ge_atTop 1] with n hn hn₁ _ hL
  dsimp only at hn
  rw [Q.counted_overlap hc v β n hL] at hn
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h₂ (z : ℂ) : ((m:ℂ)*z).re/((m*n:ℕ):ℝ) = (z/n).re := by
    rw [← Complex.ofReal_natCast m,Complex.re_ofReal_mul,← Complex.ofReal_natCast n,
      Complex.div_ofReal_re,Nat.cast_mul,mul_div_mul_left _ _ hm]
  rw [h₂] at hn
  exact hn.le.trans (Complex.re_le_norm _)

end Kpz.Yangian.RationalSquare
