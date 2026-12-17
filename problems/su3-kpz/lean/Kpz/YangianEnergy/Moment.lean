import Kpz.YangianEnergy.CrossingLimit

/-!
# The physical first spatial moment in a hierarchy of commuting flows

We evaluate the spin product across a cut using adjacent intervals
whose lengths grow with the ring. Choosing factorial lengths makes
the limit independent of the cells used in the proof. Uniform
convergence holds along every real variation of finite support.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Cells Filter Topology

lemma Periodic.width_line {x y : Flows} {m : ℕ}
    (hx : width x ≤ m) (hy : width y ≤ m) (s : ℝ) : width (x + s • y) ≤ m := by
  rw [width_le] at *
  intro n hn
  by_cases h : n ∈ x.support
  · exact hx n h
  apply hy n
  by_contra h'
  simp only [Finsupp.mem_support_iff, ne_eq, not_not] at h h'
  simp [Finsupp.mem_support_iff, h, h'] at hn

namespace RationalSquare

variable {N d n m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x y : Flows}

def ringMoment (x : Flows) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0
  else
    let _ : NeZero n := ⟨hn⟩
    (gibbs (Q.flow (n*32) x) 1 (crossing (V.act v) (n*12) (n*16) (n*20))).re

omit [NeZero d] in
lemma ringMoment_explicit [NeZero n] [NeZero L] (x : Flows) (hl : n*32 = L) :
    Q.ringMoment v x n =
      (gibbs (Q.flow L x) 1 (crossing (V.act v) (n*12) (n*16) (n*20))).re := by
  subst L
  rw [ringMoment, dite_eq_right (NeZero.ne n)]

def moment (x : Flows) : ℝ :=
  limUnder atTop fun n : ℕ => Q.ringMoment v x n.factorial

def momentCurve (m : ℕ) (x y : Flows) (n : ℕ) (s : ℝ) :=
  Q.ringMoment v (x + s • y) (m*n)

variable [NeZero m] (hx : width x ≤ m) (hy : width y ≤ m)

omit [NeZero d] in
lemma momentCurve_eq [NeZero n] (s : ℝ) :
    Q.momentCurve v m x y n s = (gibbs
      (tilt (Q.flow (m*(n*32)) x) 1 (Q.flow (m*(n*32)) y) s) 1
      (crossing (V.act v) (m*(n*12)) (m*(n*16)) (m*(n*20)))).re := by
  rw [momentCurve, Q.ringMoment_explicit v _ (Nat.mul_assoc ..), map_add, map_smul,
    tilt, one_smul, Nat.mul_assoc m n 12, Nat.mul_assoc m n 16, Nat.mul_assoc m n 20]

include hx hy

theorem moment_geometric : Geometric (Set.Icc (-1) 1) (Q.momentCurve v m x y) := by
  let H := (Q.localTerm hx).bond
  let W := (Q.localTerm hy).bond
  have he {n : ℕ} [NeZero n] (hl : 4 ≤ n*32) (s : ℝ) :
      reindex (pack d m (n*32)) (pack d m (n*32)) (Q.flow (m*(n*32)) (x+s • y)) =
        hamiltonian hl (tilt H 1 W s) := by
    rw [map_add, map_smul, show Q.flow (m*(n*32)) x + s • Q.flow (m*(n*32)) y =
        tilt (Q.flow (m*(n*32)) x) 1 (Q.flow (m*(n*32)) y) s by rw [tilt, one_smul],
      tilt_reindex, Q.flow_grouped hx hl, Q.flow_grouped hy hl, tilt_hamiltonian]
  refine crossing_geometric (cellSpin (V.act v) m) (fun s => tilt H 1 W s)
    (K := ‖H‖ + ‖W‖) (by positivity)
    (fun s _ => tilt_herm (Q.localTerm hx).bond_herm (Q.localTerm hy).bond_herm 1 s)
    (fun s hs => ?_) ?_ ?_
  · simpa only [abs_one, one_mul] using tilt_norm H W (T := 1)
      (by norm_num : |(1:ℝ)| ≤ 1) (abs_le.mpr hs)
  · intro s _ n _ hl a b
    rw [← he hl, ← segmentSpin_grouped]
    unfold cellMap
    rw [coe_reindexAlgEquiv, gibbs_change]
    exact Q.segment_mean v ((width_line hx hy s).trans
      (Nat.le_mul_of_pos_right m (NeZero.pos _))) _ _
  · intro s _ n _ hl
    rw [momentCurve, Q.ringMoment_explicit v _ (Nat.mul_assoc ..),
      Nat.mul_assoc m n 12, Nat.mul_assoc m n 16, Nat.mul_assoc m n 20,
      ← gibbs_change (pack d m (n*32)), he hl]
    exact congrArg (fun X => (gibbs (hamiltonian hl (tilt H 1 W s)) 1 X).re)
      (crossing_grouped _ _ _ _)

theorem moment_curve_limit {s : ℝ} (hs : |s| ≤ 1) :
    Tendsto (fun n => Q.momentCurve v m x y n s) atTop (𝓝 (Q.moment v (x+s • y))) := by
  have hl := (Q.moment_geometric v hx hy).limit (abs_le.mp hs)
  have he := factorial_subsequence (m := m) (f := Q.ringMoment v (x+s • y)) hl
  rw [moment, he.limUnder_eq]
  exact hl

omit hy in
theorem moment_limit :
    Tendsto (fun n => Q.ringMoment v x (m*n)) atTop (𝓝 (Q.moment v x)) := by
  simpa only [momentCurve, zero_smul, add_zero] using
    Q.moment_curve_limit v hx hx (s := 0) (by norm_num)

omit hx hy [NeZero m] in
theorem moment_factorial (x : Flows) :
    Tendsto (fun n : ℕ => Q.ringMoment v x n.factorial) atTop (𝓝 (Q.moment v x)) := by
  let m := width x + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  exact factorial_subsequence (m := m) (Q.moment_limit v (by unfold m; omega))

end RationalSquare
end Kpz.Yangian
