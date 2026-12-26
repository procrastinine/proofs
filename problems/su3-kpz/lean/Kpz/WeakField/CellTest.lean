import Kpz.WeakField.UniformSlope

/-!
# A field test in the rational hierarchy

The spin, the Hamiltonian and its successor in the hierarchy
commute on each sufficiently long periodic chain. The covariance
of the successor with the current vanishes at zero field because
the mean current vanishes in every spin-invariant state.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

omit [NeZero d] in
lemma grouped_spin (hn : 4 ≤ n) :
    reindex (pack d m n) (pack d m n) (charge (V.act v)) =
      hamiltonian hn (spinTerm (V.act v) (V.act_herm v) m).bond :=
  (spinTerm (V.act v) (V.act_herm v) m).grouped hn

def experiment : Experiment (d^m) where
  h := (Q.localTerm (Nat.le_of_succ_le hc)).bond
  q := (spinTerm (V.act v) (V.act_herm v) m).bond
  x := (Q.localTerm ((width_shift _).trans hc)).bond
  j := (Q.currentTerm hc v).bond
  β := β
  energy := (Q.localTerm (Nat.le_of_succ_le hc)).bond_herm
  spin := (spinTerm (V.act v) (V.act_herm v) m).bond_herm
  test := (Q.localTerm ((width_shift _).trans hc)).bond_herm
  flux := (Q.currentTerm hc v).bond_herm
  conserved := by
    intro n _ hn
    rw [← Q.flow_grouped (Nat.le_of_succ_le hc) hn,← grouped_spin (V:=V) (m:=m) v hn]
    exact (Q.flow_direction (L:=m*n) c v).map (cellMap d m n)
  invariant := by
    intro n _ hn
    have hm := Nat.le_mul_of_pos_right m (NeZero.pos n)
    rw [← Q.flow_grouped (Nat.le_of_succ_le hc) hn,← Q.flow_grouped ((width_shift _).trans hc) hn]
    exact (Q.flow_commute ((Nat.le_of_succ_le hc).trans hm)
      (((width_shift c).trans hc).trans hm)).map (cellMap d m n)
  compat := by
    intro n _ hn
    rw [← Q.flow_grouped ((width_shift _).trans hc) hn,← grouped_spin (V:=V) (m:=m) v hn]
    exact (Q.flow_direction (L:=m*n) (shift c) v).symm.map (cellMap d m n)

theorem bounded {K : ℝ} (h : Q.CellBounds hc v β K) :
    (experiment Q hc v β).Bounded K := ⟨h.temp,h.energy,h.spin,h.next,h.flux⟩

theorem mean_current_zero (hn : 4 ≤ n) (s : ℝ) :
    let E := experiment Q hc v β
    gibbs (tilt (hamiltonian hn E.h) β (hamiltonian hn E.x) s) 1 (hamiltonian hn E.j) = 0 := by
  change gibbs (tilt (hamiltonian hn (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
    (hamiltonian hn (Q.localTerm ((width_shift c).trans hc)).bond) s) 1
    (hamiltonian hn (Q.currentTerm hc v).bond) = 0
  rw [← Q.flow_grouped (Nat.le_of_succ_le hc) hn,← Q.flow_grouped ((width_shift _).trans hc) hn,
    ← Q.current_grouped hc v hn,← tilt_reindex,gibbs_change]
  exact gibbs_totalCurrent (fun a => ((Q.flow_spin c a).smul_left β).add_left
    ((Q.flow_spin (shift c) a).smul_left s)) (Q.flowDensity_spin c) v 1

theorem mean_spin_zero (hn : 4 ≤ n) :
    let E := experiment Q hc v β
    gibbs (hamiltonian hn E.h) β (hamiltonian hn E.q) = 0 := by
  change gibbs (hamiltonian hn (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
    (hamiltonian hn (spinTerm (V.act v) (V.act_herm v) m).bond) = 0
  rw [← Q.flow_grouped (Nat.le_of_succ_le hc) hn,← grouped_spin (V:=V) (m:=m) v hn,gibbs_change]
  exact gibbs_charge (Q.flow_spin c) v β

theorem overlap_zero (hn : 4 ≤ n) : (experiment Q hc v β).overlap m n 0 = 0 := by
  let E := experiment Q hc v β
  have he : (fun s => gibbs (tilt (hamiltonian hn E.h) β (hamiltonian hn E.x) s)
      1 (hamiltonian hn E.j)) = fun _ => 0 := funext (mean_current_zero Q hc v β hn)
  have hd := tilt_mean_deriv β (hamiltonian_star hn E.energy) (hamiltonian_star hn E.test)
    (E.invariant hn) (hamiltonian hn E.j) 0
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const (0:ℝ) (0:ℂ))
  change E.overlap m n 0 = 0
  rw [E.overlap_eq hn,signal]
  simp only [connected,tilt_gibbs,neg_eq_zero] at hz ⊢
  rw [show E.β = β from rfl,hz,Complex.zero_re,zero_div]


lemma interchange {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H Y X J : Mat ι} (hH : Hᴴ = H) (hY : Yᴴ = Y)
    (h : Commute Y X) (hy : gibbs H β Y = 0) (hj : gibbs H β J = 0) :
    third (tilt H β Y 0) 1 Y X J = connected H β X (Y * J) := by
  rw [third_eq (tilt_herm hH hY β 0)]
  simp only [connected,tilt_gibbs,hy,hj,zero_mul,mul_zero,sub_zero,← Matrix.mul_assoc,h.eq]

theorem slope_exchange (hn : 4 ≤ n) :
    deriv ((experiment Q hc v β).overlap m n) 0 =
      deriv ((Q.countedRing hc β v n).drift β (m*n:ℕ)) 0 := by
  let E := experiment Q hc v β
  have he : (Q.countedRing hc β v n).drift β (m*n:ℕ) =
      fieldDrift m E.h E.x E.q E.j β hn := funext (Q.counted_drift hc β v hn)
  have hj : gibbs (hamiltonian hn E.h) β (hamiltonian hn E.j) = 0 := by
    rw [← tilt_gibbs (X:=hamiltonian hn E.x)]
    exact mean_current_zero Q hc v β hn 0
  change deriv (E.overlap m n) 0 = _
  rw [he,(E.slope hn m 0).deriv,show E.β = β from rfl,
    interchange β (hamiltonian_star hn E.energy) (hamiltonian_star hn E.spin)
      (E.compat hn) (mean_spin_zero Q hc v β hn) hj,
    (fieldDrift_hasDerivAt E.energy E.test E.j β hn (E.invariant hn) m E.q 0).deriv]
  simp only [connected,tilt_gibbs]

end Kpz.WeakField
