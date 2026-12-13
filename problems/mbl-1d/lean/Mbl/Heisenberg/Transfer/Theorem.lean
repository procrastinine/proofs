module

public import Mbl.Heisenberg.Transfer.Line
public import Mbl.Heisenberg.Transfer.Coherent

/-!
# Transfer at a fixed cut for arbitrary initial states

The interval used for the domain wall also controls both signs of
charge transfer. The same random constant works for all preparations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Counting MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Transfer

variable {Λ : Finset ℤ} {x : ℤ} {W R ε a : ℝ} {ω : ℤ → ℝ} {U σ : Op Λ}

def TiltBound (x : ℤ) (U : Op Λ) (a : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1/2 → ‖tilt (left Λ x) U s‖ ≤ Real.exp (a/2)

lemma both_signs (h : NearCut Λ W ω x R ε) (t : ℝ)
    (ha : 2 * R + |t| * (Real.exp 1 * ε) ≤ a) :
    TiltBound x (propagator (H Λ W ω) (-t)) a := by
  intro s hs
  have hb := Real.exp_le_exp.mpr (show R + |t| * (Real.exp 1 * ε / 2) ≤ a/2 by linarith)
  rcases le_total s 0 with he | he
  · rw [abs_of_nonpos he] at hs
    rw [show s = -1/2 by linarith]
    exact (h.propagator_bound t).trans hb
  · rw [abs_of_nonneg he] at hs
    have hc := h.propagator_bound (-t)
    rw [neg_neg,abs_neg] at hc
    rw [hs,← norm_star,tilt,star_mul,star_mul,NormedSpace.star_exp,NormedSpace.star_exp,
      star_smul,star_smul,(left_selfAdjoint Λ x).star_eq,star_trivial (-(1/2:ℝ)),
      star_trivial (1/2:ℝ),
      Locality.propagator_neg (H_selfAdjoint Λ W ω),star_star,← mul_assoc]
    simpa only [Thermal.imag,neg_div,neg_neg] using! hc.trans hb

lemma TiltBound.moment_le_exp (h : TiltBound x U a) (hσ : σ.PosSemidef)
    (ht : trace σ = 1) {s : ℝ} (hs : |s| = 1) :
    moment (sector Λ x) reading σ U s ≤ Real.exp a := by
  have hi : |s / 2| = 1 / 2 := by rw [abs_div, hs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc := moment_le (projective Λ x) hσ ht reading U (s / 2)
  rw [show 2 * (s / 2) = s by ring,measured_charge] at hc
  refine hc.trans ((pow_le_pow_left₀ (norm_nonneg _) (h _ hi) 2).trans_eq ?_)
  rw [sq,← Real.exp_add,add_halves]

theorem TiltBound.bound (h : TiltBound x U a) (hσ : σ.PosSemidef) (ht : trace σ = 1)
    (u : ℝ) : probability x σ U {k : ℤ | a+u ≤ |(k:ℝ)|} ≤ 2*Real.exp (-u) := by
  have h1 := h.moment_le_exp hσ ht (s := 1) (by norm_num)
  have h2 := h.moment_le_exp hσ ht (s := -1) (by norm_num)
  have he : probability x σ U {k : ℤ | a+u ≤ |(k:ℝ)|} =
      tail (sector Λ x) reading σ U (a+u) := by
    unfold probability event tail
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hh : a+u ≤ |reading j - reading i| <;> simp [change_cast,hh]
  rw [he]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (a+u))
  refine (tail_le_moments hσ _ _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← two_mul,mul_left_comm,← Real.exp_add,add_neg_cancel_right]

/-- A block of the propagator between separated count ranges is small.
For the two-measurement experiment the conclusion bounds both tails. -/
def Controlled (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) : Prop :=
  (∀ c d : ℤ, x ∈ Icc c d →
    Coherent x (propagator (H (Icc c d) W ω) (-t)) a ∧
    ∀ σ : Op (Icc c d), σ.PosSemidef → trace σ = 1 → ∀ u : ℝ, 0 ≤ u →
      finite (Icc c d) W ω x σ t {k : ℤ | a+u ≤ |(k:ℝ)|} ≤ 2*Real.exp (-u)) ∧
  ∀ ρ : LineState, ∀ u : ℝ, 0 ≤ u →
    (lineLaw W ω x ρ t).real {k : ℤ | a+u ≤ |(k:ℝ)|} ≤ 2*Real.exp (-u)

lemma controlled_of_near {t : ℝ}
    (h : ∀ c d : ℤ, x ∈ Icc c d → NearCut (Icc c d) W ω x R ε)
    (ha : 2 * R + |t| * (Real.exp 1 * ε) ≤ a) : Controlled W ω x t a := by
  constructor
  · intro c d hx
    have hh := both_signs (h c d hx) t ha
    exact ⟨coherent_of_tilt hh,fun _ hσ ht u _ => hh.bound hσ ht u⟩
  · intro ρ u _
    apply le_of_tendsto ((line_tendsto W ω x ρ t _).comp box_tendsto)
    filter_upwards [box_contains {x}] with n hn
    exact (both_signs (h _ _ (hn (mem_singleton_self x))) t ha).bound
      (ρ.positive _) (ρ.normalized _) u

end Transfer

/-- With unit exchange and independent uniform fields, the transfer
bound holds simultaneously for all times, volumes and initial states. -/
theorem heisenberg_transfer {W : ℝ} (hW : 1 < W) (hL : 1000 ≤ Real.log (Real.log W))
    (x : ℤ) : ∃ K : (ℤ → ℝ) → ℝ, ExpMoment K ∧ ∀ᵐ ω ∂disorder, ∀ t : ℝ,
      Transfer.Controlled W ω x t (K ω * (1+|t|)^exponent (1/262144) W) := by
  obtain ⟨b,g,C,l₀,hl,hb,hg,hC,hz,h⟩ := Rotation.insulating_intervals hW hL
  have hw := lt_of_le_of_lt (div_le_div_of_nonneg_left hb.le hg
    (le_add_of_nonneg_right hb.le)) (((div_lt_div_iff_of_pos_right hg).mpr
      (by linarith : b < 3*b)).trans hz)
  obtain ⟨Y,hY,hs⟩ := h.near hb hC hl x
  obtain ⟨D,hD,hsel⟩ := Mbl.Limits.CutScale.select hg hb
    (show 0 ≤ Real.exp 1*C by positivity) hw l₀
  refine ⟨_,hY.scale hD,?_⟩
  filter_upwards [hs] with ω hω
  intro t
  obtain ⟨l,hl',ht⟩ := hsel (d := fun l => (Y ω:ℝ) * (l:ℝ)^2 * Real.exp (b*l))
    (Y := Y ω) (by positivity) (fun _ _ => le_rfl) t
  exact Transfer.controlled_of_near (hω l hl') (by linarith)

end Mbl.Heisenberg
