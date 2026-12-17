import Kpz.YangianEnergy.ProbeRotation

/-!
# Static response in an arbitrary state of the hierarchy

For a fixed real spin direction, insert the total spin and either
another total spin or the current of a prescribed flow. Dividing by
the number of sites gives the susceptibility or the drift. Factorial
lengths fix a common limit for every choice of cell width. Convergence
along all multiples of each sufficiently large width follows, including
convergence of directional derivatives.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Cells Periodic Filter Topology

lemma factorial_subsequence {m : ℕ} [NeZero m] {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => f (m*n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => f n.factorial) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => n.factorial / m) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*m)] with n hn
    exact (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr (hn.trans n.self_le_factorial)
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact congrArg f (Nat.mul_div_cancel' (Nat.dvd_factorial (NeZero.pos m) hn))

namespace RationalSquare

variable {N d L m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d] (v : Fin N → ℝ)

def ringResponse (p : Probe) (x : Flows) (L : ℕ) : ℝ :=
  if hL : L = 0 then 0
  else
    let _ : NeZero L := ⟨hL⟩
    (gibbs (Q.flow L x) 1 (charge (V.act v) * Q.extensive v L p)).re / L

omit [NeZero d] in
lemma ringResponse_eq [NeZero L] (p : Probe) (x : Flows) :
    Q.ringResponse v p x L =
      (gibbs (Q.flow L x) 1 (charge (V.act v) * Q.extensive v L p)).re / L := by
  rw [ringResponse, dite_eq_right (NeZero.ne L)]

def response (p : Probe) (x : Flows) :=
  limUnder atTop fun n : ℕ => Q.ringResponse v p x n.factorial

def responseCurve (m : ℕ) (p : Probe) (x y : Flows) (n : ℕ) (s : ℝ) :=
  Q.ringResponse v p (x + s • y) (m*n)

variable [NeZero m] {x y : Flows} {p : Probe} (hp : p.width ≤ m)
    (hx : width x ≤ m) (hy : width y ≤ m)

theorem responseCurve_eq [NeZero L] (hn : 4 ≤ L) :
    Q.responseCurve v m p x y L =
      fieldDrift m (Q.localTerm hx).bond (Q.localTerm hy).bond
        (spinTerm (V.act v) (V.act_herm v) m).bond (Q.probeTerm v p hp).bond 1 hn := by
  ext s
  rw [responseCurve, ringResponse_eq, map_add, map_smul]
  have he : Q.flow (m*L) x + s • Q.flow (m*L) y =
      tilt (Q.flow (m*L) x) 1 (Q.flow (m*L) y) s := by rw [tilt, one_smul]
  have hY : reindex (pack d m L) (pack d m L) (charge (V.act v)) =
      hamiltonian hn (spinTerm (V.act v) (V.act_herm v) m).bond :=
    (spinTerm (V.act v) (V.act_herm v) m).grouped hn
  rw [he, ← gibbs_change (pack d m L), product_change, tilt_reindex, Q.flow_grouped hx hn,
    Q.flow_grouped hy hn, hY, Q.probe_grouped v p hp hn]
  rfl

include hp hx hy

theorem response_geometric :
    let f := Q.responseCurve v m p x y
    Geometric (Set.Ioo (-(1/2)) (1/2)) f ∧
    Geometric (Set.Ioo (-(1/2)) (1/2)) (fun n => deriv (f n)) ∧
    (∀ᶠ n : ℕ in atTop, Differentiable ℝ (f n)) := by
  let Y := spinTerm (V.act v) (V.act_herm v) m
  have hY {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
      reindex (pack d m n) (pack d m n) (charge (V.act v)) = hamiltonian hn Y.bond :=
    Y.grouped hn
  refine field_limit (m := m) (β := 1) (J := (Q.probeTerm v p hp).bond)
    (Q.localTerm hx).bond_herm (Q.localTerm hy).bond_herm Y.bond_herm
    (fun hn => Q.responseCurve_eq v hp hx hy hn) ?_ ?_ ?_
  · intro n _ hn
    have hm := Nat.le_mul_of_pos_right m (NeZero.pos n)
    rw [← Q.flow_grouped hx hn, ← Q.flow_grouped hy hn]
    exact (Q.flow_commute (hx.trans hm) (hy.trans hm)).map (cellMap d m n)
  · intro n _ hn s
    rw [← Q.flow_grouped hx hn, ← Q.flow_grouped hy hn, ← hY hn, ← tilt_reindex]
    exact (((Q.flow_direction (L := m*n) x v).smul_left (1:ℝ)).add_left
      ((Q.flow_direction y v).smul_left s)).map (cellMap d m n)
  · intro n _ hn s
    rw [← Q.flow_grouped hx hn, ← Q.flow_grouped hy hn, ← hY hn, ← tilt_reindex, gibbs_change]
    exact gibbs_charge (fun a => ((Q.flow_spin x a).smul_left (1:ℝ)).add_left
      ((Q.flow_spin y a).smul_left s)) v 1

theorem response_curve_limit {s : ℝ} (hs : |s| < 1/2) :
    Tendsto (fun n => Q.responseCurve v m p x y n s) atTop (𝓝 (Q.response v p (x+s • y))) := by
  have hl := (Q.response_geometric v hp hx hy).1.limit (abs_lt.mp hs)
  have he := factorial_subsequence (m := m) (f := Q.ringResponse v p (x+s • y)) hl
  rw [response, he.limUnder_eq]
  exact hl

theorem response_derivative_limit :
    Tendsto (fun n => deriv (Q.responseCurve v m p x y n) 0) atTop
      (𝓝 (direction (Q.response v p) x y)) := by
  obtain ⟨hf,hg,hd⟩ := Q.response_geometric v hp hx hy
  exact hf.deriv_limit isOpen_Ioo hg (hd.mono fun _ hn s _ => hn s)
    (u := fun s => Q.response v p (x+s • y))
    (fun s hs => Q.response_curve_limit v hp hx hy (abs_lt.mpr hs)) (by constructor <;> norm_num)

omit hy in
theorem response_limit :
    Tendsto (fun n => Q.ringResponse v p x (m*n)) atTop (𝓝 (Q.response v p x)) := by
  simpa only [responseCurve, zero_smul, add_zero] using
    Q.response_curve_limit v hp hx hx (s := 0) (by norm_num)

omit hp hx hy [NeZero m] in
theorem response_factorial (p : Probe) (x : Flows) :
    Tendsto (fun n : ℕ => Q.ringResponse v p x n.factorial) atTop (𝓝 (Q.response v p x)) := by
  let m := p.width + width x + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  exact factorial_subsequence (m := m) (Q.response_limit v (by unfold m; omega) (by unfold m; omega))

end RationalSquare
end Kpz.Yangian
