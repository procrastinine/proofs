import Kpz.Yangian.PairSpectrum
import Kpz.Yangian.Forest

/-!
# From the tensor-product graph to scattering phases

The ratio on a directed edge of coupling gap `d` is
`(u + i d/2)/(u - i d/2)`. It has no pole on the real line.
Root normalization and the edge equations already imply rationality,
continuity and unitarity. A forest supplies such labels by integration
in the multiplicative group of nonzero complex numbers.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

section Scalar

/-- Rationality with a denominator that never vanishes on the real axis. -/
def RealAxisRational (r : ℝ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, (∀ u : ℝ, Q.eval (u : ℂ) ≠ 0) ∧
    ∀ u : ℝ, r u = P.eval (u : ℂ) / Q.eval (u : ℂ)

lemma RealAxisRational.one : RealAxisRational (fun _ => 1) := by
  exact ⟨1,1, by simp, by simp⟩

lemma RealAxisRational.mul {r s : ℝ → ℂ} (hr : RealAxisRational r)
    (hs : RealAxisRational s) : RealAxisRational (fun u => r u * s u) := by
  obtain ⟨P,Q,hQ,hr⟩ := hr
  obtain ⟨U,V,hV,hs⟩ := hs
  refine ⟨P*U, Q*V, fun u => ?_, fun u => ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (hQ u) (hV u)
  · dsimp only
    rw [hr, hs, div_mul_div_comm, Polynomial.eval_mul, Polynomial.eval_mul]

lemma RealAxisRational.continuous {r : ℝ → ℂ} (hr : RealAxisRational r) : Continuous r := by
  obtain ⟨P,Q,hQ,hr⟩ := hr
  rw [funext hr]
  exact (P.continuous.comp Complex.continuous_ofReal).div
    (Q.continuous.comp Complex.continuous_ofReal) hQ

/-- The elementary scattering phase for a jump of `d` in the eigenvalue
of the two-spin coupling. -/
def phase (d u : ℝ) : ℂ :=
  ((u : ℂ) + Complex.I / 2 * d) / ((u : ℂ) - Complex.I / 2 * d)

variable {d : ℝ}

lemma phase_denom (hd : d ≠ 0) (u : ℝ) : (u : ℂ) - Complex.I / 2 * d ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact hd (by linarith)

lemma phase_num (hd : d ≠ 0) (u : ℝ) : (u : ℂ) + Complex.I / 2 * d ≠ 0 := by
  simpa only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add] using phase_denom (neg_ne_zero.mpr hd) u

theorem phase_rational (hd : d ≠ 0) : RealAxisRational (phase d) := by
  refine ⟨Polynomial.X + Polynomial.C (Complex.I / 2 * d),
    Polynomial.X - Polynomial.C (Complex.I / 2 * d), ?_, ?_⟩
  · simpa using phase_denom hd
  · simp [phase]

lemma phase_ne_zero (hd : d ≠ 0) (u : ℝ) : phase d u ≠ 0 :=
  div_ne_zero (phase_num hd u) (phase_denom hd u)

lemma phase_flip (d u : ℝ) : phase (-d) u = (phase d u)⁻¹ := by
  simp [phase, inv_div, sub_eq_add_neg]

lemma phase_unit (hd : d ≠ 0) (u : ℝ) : star (phase d u) * phase d u = 1 := by
  have hs : star (phase d u) = phase (-d) u := by
    simp [phase, sub_eq_add_neg, neg_div, neg_mul]
  rw [hs, phase_flip, inv_mul_cancel₀ (phase_ne_zero hd u)]

lemma phase_zero (hd : d ≠ 0) : phase d 0 = -1 := by
  rw [phase, div_eq_iff (phase_denom hd 0)]
  simp

lemma phase_deriv_zero (hd : d ≠ 0) :
    HasDerivAt (phase d) (Complex.I * 4 / d) (0 : ℝ) := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp)
  apply ((h.add_const (Complex.I/2*d)).div (h.sub_const (Complex.I/2*d))
    (phase_denom hd 0)).congr_deriv
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [Complex.ofReal_zero, one_mul, mul_one, zero_add, zero_sub]
  field_simp
  ring_nf
  simp [Complex.I_sq]

end Scalar

section Graph

variable {J : Type*} {Γ : SimpleGraph J}

theorem along_graph {p : J → Prop} (hc : Γ.Preconnected)
    {root : J} (h₀ : p root) (h : ∀ ⦃j k⦄, Γ.Adj j k → p k → p j) (j : J) :
    p j := by
  obtain ⟨w⟩ := hc j root
  clear hc
  induction w with
  | nil => exact h₀
  | cons e _ ih => exact h e (ih h₀)

private def phaseWeight (u d : ℝ) : Additive ℂˣ :=
  if h : d ≠ 0 then Additive.ofMul (Units.mk0 (phase d u) (phase_ne_zero h u)) else 0

private lemma phaseWeight_val (u : ℝ) {d : ℝ} (hd : d ≠ 0) :
    ((phaseWeight u d).toMul : ℂ) = phase d u := by
  rw [phaseWeight, dite_eq_left hd]
  rfl

private lemma phaseWeight_neg (u : ℝ) {d : ℝ} (hd : d ≠ 0) :
    phaseWeight u (-d) = -phaseWeight u d := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_neg, Units.val_inv_eq_inv_val, phaseWeight_val _ hd,
    phaseWeight_val _ (neg_ne_zero.mpr hd), phase_flip]

end Graph

namespace PairSpectrum

variable {N : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Rep G ι} {B : Rep G κ} {J : Type*} [Fintype J] (S : PairSpectrum A B J)

def Gaps : Prop := ∀ ⦃j k⦄, S.graph.Adj j k → S.x j ≠ S.x k

/-- Normalized solutions of the edge equations, with no regularity
or modulus condition built into the definition. -/
structure Labels (root : J) (z : ℝ → J → ℂ) : Prop where
  gaps : S.Gaps
  root_value : ∀ u, z u root = 1
  ratios : ∀ u, S.Ratio u (z u)

theorem ratio_iff_phase (hg : S.Gaps) {z : J → ℂ} {u : ℝ} :
    S.Ratio u z ↔ ∀ ⦃j k⦄, S.graph.Adj j k →
      z j = phase (S.x j - S.x k) u * z k := by
  have hh (j k : J) (he : S.graph.Adj j k) :
      z j * ((u : ℂ) - Complex.I / 2 * ((S.x j : ℂ) - S.x k)) =
      z k * ((u : ℂ) + Complex.I / 2 * ((S.x j : ℂ) - S.x k)) ↔
      z j = phase (S.x j - S.x k) u * z k := by
    rw [phase, mul_comm (_ / _) (z k), ← mul_div_assoc, eq_div_iff
      (phase_denom (sub_ne_zero.mpr (hg he)) u), Complex.ofReal_sub]
  exact ⟨fun h _ _ e => (hh _ _ e).mp (h e), fun h _ _ e => (hh _ _ e).mpr (h e)⟩

variable [Nonempty ι]

theorem forest_phase (ha : S.graph.IsAcyclic) (hg : S.Gaps) (root : J) (u : ℝ) :
    ∃ z : J → ℂ, z root = 1 ∧ S.Ratio u z := by
  let w (j k : J) := phaseWeight u (S.x k - S.x j)
  have hw : ∀ ⦃i j⦄, S.graph.Adj i j → w i j = -w j i := by
    intro i j he
    simpa only [w, neg_sub] using phaseWeight_neg u (sub_ne_zero.mpr (hg he))
  obtain ⟨f,h₀,hf⟩ := integrate_edges S.preconnected ha w hw root
  refine ⟨fun j => (f j).toMul, by simp [h₀], (S.ratio_iff_phase hg).mpr ?_⟩
  intro j k he
  have hh := sub_eq_iff_eq_add.mp (hf he.symm)
  dsimp only [w] at hh
  rw [hh, toMul_add, Units.val_mul, phaseWeight_val _ (sub_ne_zero.mpr (hg he))]

theorem forest (ha : S.graph.IsAcyclic) (hg : S.Gaps) (root : J) :
    ∃ z : ℝ → J → ℂ, S.Labels root z := by
  choose z hz hr using S.forest_phase ha hg root
  exact ⟨z,hg,hz,hr⟩

namespace Labels

variable {S} {root : J} {z : ℝ → J → ℂ} (h : S.Labels root z)

include h

omit [Nonempty ι] in
lemma step {j k : J} (he : S.graph.Adj j k) (u : ℝ) :
    z u j = phase (S.x j - S.x k) u * z u k :=
  (S.ratio_iff_phase h.gaps).mp (h.ratios u) he

theorem rational (j : J) : RealAxisRational (fun u => z u j) := by
  apply along_graph (p := fun k => RealAxisRational (fun u => z u k))
    S.preconnected (root := root) _ _ j
  · simpa only [h.root_value] using RealAxisRational.one
  · intro l k e hk
    rw [show (fun u => z u l) = (fun u => phase (S.x l - S.x k) u * z u k)
      from funext (h.step e)]
    exact (phase_rational (sub_ne_zero.mpr (h.gaps e))).mul hk

theorem continuous (j : J) : Continuous (fun u => z u j) := (h.rational j).continuous

theorem unit (u : ℝ) (j : J) : star (z u j) * z u j = 1 := by
  apply along_graph (p := fun k => star (z u k) * z u k = 1)
    S.preconnected (root := root) _ _ j
  · simp [h.root_value]
  · intro l k e hk
    rw [h.step e, star_mul, mul_assoc, ← mul_assoc (star (phase _ _)), phase_unit
      (sub_ne_zero.mpr (h.gaps e)) u, one_mul, hk]

theorem unique {z' : ℝ → J → ℂ} (h' : S.Labels root z') : z = z' := by
  funext u j
  apply along_graph (p := fun k => z u k = z' u k) S.preconnected (root := root) _ _ j
  · rw [h.root_value, h'.root_value]
  · intro l k e hk
    rw [h.step e, h'.step e, hk]

theorem unitary (u : ℝ) :
    (S.op (z u))ᴴ * S.op (z u) = 1 ∧ S.op (z u) * (S.op (z u))ᴴ = 1 :=
  S.op_unitary (h.unit u)

omit [Nonempty ι] in
theorem gate (u : ℝ) : GateAt A B u (S.op (z u)) := S.gate_iff.mpr (h.ratios u)

theorem continuous_op : Continuous (fun u => S.op (z u)) := S.op_continuous h.continuous

end Labels

theorem forest_unique (ha : S.graph.IsAcyclic) (hg : S.Gaps) (root : J) :
    ∃! z : ℝ → J → ℂ, S.Labels root z ∧
      (∀ j, RealAxisRational (fun u => z u j)) ∧
      (∀ u, (S.op (z u))ᴴ * S.op (z u) = 1 ∧ S.op (z u) * (S.op (z u))ᴴ = 1) ∧
      (∀ u, GateAt A B u (S.op (z u))) := by
  obtain ⟨z,hz⟩ := S.forest ha hg root
  exact ⟨z, ⟨hz, hz.rational, hz.unitary, hz.gate⟩, fun _ h => h.1.unique hz⟩

end PairSpectrum

end Kpz.Yangian
