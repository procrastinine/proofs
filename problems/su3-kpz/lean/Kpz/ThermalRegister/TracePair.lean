import Kpz.ThermalRegister.TraceGate
import Kpz.ThermalRegister.BoundaryBias
import Kpz.ThermalRegister.CutComparator

/-!
# The test left after tracing a fresh register

The ordinary partial trace is the adjoint of adding a tracial
register. It is a contraction in the Gibbs norm associated to any
Hamiltonian on the old degrees of freedom.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H U Y X W : Matrix ι ι ℂ} {L θ : ℝ}

lemma TraceBound.adjoint (h : TraceBound H θ Y X W L) (hh : Hᴴ = H) :
    ‖gibbs H θ (Wᴴ * Y) - gibbs H θ (Xᴴ * Y)‖ ≤
    (L-1) * (thermalNorm H θ Y * thermalNorm H θ X) := by
  have h' := h.diff
  rw [← Complex.norm_conj,map_sub,gibbs_star _ _ _ hh,gibbs_star _ _ _ hh,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at h'
  exact h'

lemma thermalNorm_turn [Nonempty ι] (hu : Uᴴ * U = 1) (θ : ℝ) (H X : Matrix ι ι ℂ) :
    thermalNorm (turnBy U H) θ (turnBy U X) = thermalNorm H θ X := by
  rw [thermalNorm,thermalNorm,← turnBy_star,← turnBy_mul hu,← turnBy_gibbs hu]

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

def meanTest (A : Joint (α × γ) d n) : Joint γ d n := (dropFirst Aᴴ)ᴴ

lemma meanTest_half {b : Bool} {A : Joint (α × γ) d (n+1)}
    (h : Half b k A) : Half b k (meanTest A) := h.star.drop.star

variable [NeZero d] [Nonempty α] [Nonempty γ]

lemma thermalNorm_second (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (H X : Joint γ d n) (β : ℝ) :
    thermalNorm (eB2 α H) β (eB2 α X) = thermalNorm H β X := by
  rw [thermalNorm,thermalNorm,← eB2_conjTranspose,← map_mul,gibbs_hom]

lemma meanTest_pair (H : Joint γ d n) (β : ℝ)
    (B : Joint (α × γ) d n) (A : Joint γ d n) :
    gibbs H β ((meanTest B)ᴴ * A) = gibbs (eB2 α H) β (Bᴴ * eB2 α A) := by
  rw [meanTest,conjTranspose_conjTranspose,← dropFirst_right,dropFirst_gibbs]

lemma meanTest_size (H : Joint γ d n) (β : ℝ) (hh : Hᴴ = H)
    (B : Joint (α × γ) d n) :
    thermalNorm H β (meanTest B) ≤ thermalNorm (eB2 α H) β B := by
  have hx := thermalNorm_nonneg H β (meanTest B)
  rcases hx.eq_or_lt with hz | hp
  · exact hz.symm.trans_le (thermalNorm_nonneg _ _ _)
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,thermalNorm_sq _ _ _ hh,meanTest_pair]
  have h := thermalNorm_pair (eB2 α H) β B (eB2 α (meanTest B))
    (by rw [← eB2_conjTranspose,hh])
  rw [thermalNorm_second] at h
  exact (Complex.re_le_norm _).trans h

end Kpz.ThermalTransport.Auxiliary

namespace Kpz.ThermalTransport.Train

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S) (β : ℝ) (b : Bool)
    {D : ℝ} {F : Gate (α × γ) d} {Z : Train η F}

/-- Moving the sweep to the test leaves only the far boundary term. -/
theorem unsweep_bias (hT : T.B ≤ D) (hW : W.B ≤ D)
    (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) :
    let H := eB2 α (W.centre n)
    let B' := unfoldTest R b n B
    ‖gibbs (T.paired W b (edges n) (n+2)) β (Bᴴ * insertSide R b (n+2) A) -
      gibbs H β (B'ᴴ * eB2 α A)‖ ≤
      biasCost η β D * T.B * (thermalNorm H β B' * W.rms β n A) := by
  let U := eB2 α (outward S (!b) (n+2) : Joint γ d (edges n+1))
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  have hu : Uᴴ * U = 1 := right_unit (outward_unit _ _ _)
  have hv : turnBy U (eB2 α (W.centre n)) = sideState α W b (edges n) :=
    W.other_separate b hk
  have h := T.boundary_bias W β hT hW b (turnBy U (eB2 α A)) (turnBy U (unfoldTest R b n B))
  dsimp only at h ⊢
  rw [← hv,thermalNorm_turn hu,thermalNorm_turn hu,thermalNorm_second,
    ← turnBy_star,← turnBy_mul hu,← turnBy_gibbs hu] at h
  rw [T.paired_gibbs W b hk,turnBy_star]
  exact h

lemma second_rms (hW : W.B ≤ D) (hZ : Z.B ≤ D) (B : Joint (α × γ) d (edges n+1)) :
    thermalNorm (eB2 α (W.centre n)) β B ≤ splitCost η β D ^ 2 * Z.rms β n B := by
  let ι : Joint γ d (edges n+1) →⋆ₐ[ℂ] Joint (α × γ) d (edges n+1) :=
    { eB2 α with map_star' := fun M => eB2_conjTranspose M }
  have hh : (eB2 α (W.centre n))ᴴ = eB2 α (W.centre n) := by
    rw [← eB2_conjTranspose,W.centre_herm]
  have hp := splitCost_pos η β D
  have h := ((W.split_ratios β n).symm.map ι).compare
    ((W.split_ratios (β/2) n).symm.map ι)
    (show (eB2 α (splitFree η γ n))ᴴ = eB2 α (splitFree η γ n)
      by rw [← eB2_conjTranspose,splitFree_herm]) hh B
  change thermalNorm _ _ _ ≤ splitCost η β W.B *
    thermalNorm (eB2 α (splitFree η γ n)) β B at h
  rw [eB2_splitFree] at h
  rw [sq,mul_assoc]
  exact h.trans (mul_le_mul (splitCost_mono _ _ hW)
    ((Z.rms_to_split β n B).trans
      (mul_le_mul_of_nonneg_right (splitCost_mono _ _ hZ) (Z.rms_nonneg _ _ _)))
    (thermalNorm_nonneg _ _ _) hp.le)

lemma meanTest_rms (hW : W.B ≤ D) (hZ : Z.B ≤ D) (B : Joint (α × γ) d (edges n+1)) :
    W.rms β n (meanTest B) ≤ splitCost η β D ^ 2 * Z.rms β n B :=
  (meanTest_size _ _ (W.centre_herm n) B).trans (W.second_rms β hW hZ B)

/-- Transfer of an opposite-half test. The old test is its ordinary
register average. Neither state needs to be a product across the cut. -/
theorem trace_opposite (hT : T.B ≤ D) (hW : W.B ≤ D) (hZ : Z.B ≤ D)
    (hz : T.paired W b (edges n) (n+2) = Z.centre n)
    (hc : EntryControl R ε) (he : 0 ≤ ε)
    (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) (hb : Half (!b) (n+2) B) :
    let L := EntryControl.factor d ε ^ (edges n+1)
    ‖gibbs (Z.centre n) β (Bᴴ * insertSide R b (n+2) A) -
      gibbs (W.centre n) β ((meanTest B)ᴴ * A)‖ ≤
      (biasCost η β D * T.B * L + (L-1)) * splitCost η β D ^ 2 *
        Z.rms β n B * W.rms β n A := by
  let H := eB2 α (W.centre n)
  let B' := unfoldTest R b n B
  let M := thermalNorm H β B
  let L := EntryControl.factor d ε ^ (edges n+1)
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  have hl := hc.sweep he β _ A (W.centre_herm n) B b hk hb
  have ha := hl.adjoint (by rw [← eB2_conjTranspose,W.centre_herm])
  rw [thermalNorm_second] at ha
  have ht := T.unsweep_bias W β b hT hW A B
  dsimp only at ht ⊢
  rw [hz] at ht
  have hp := W.rms_nonneg β n A
  have hd := (T.local_term (edges n) b).nonneg
  have hy := biasCost_nonneg η β D
  have h₁ := hl.one
  have h₂ : 0 ≤ L := zero_le_one.trans h₁
  have h₃ : 0 ≤ L-1 := sub_nonneg.mpr h₁
  rw [meanTest_pair,← sub_add_sub_cancel _ (gibbs H β (B'ᴴ * eB2 α A))]
  refine (norm_add_le _ _).trans ((add_le_add ht ha).trans ?_)
  calc
    _ ≤ biasCost η β D * T.B * ((L * M) * W.rms β n A) +
        (L-1) * (W.rms β n A * M) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl.size hp)
        (mul_nonneg hy hd)) le_rfl
    _ = (biasCost η β D * T.B * L + (L-1)) * M * W.rms β n A := by ring
    _ ≤ _ := by
      rw [mul_assoc (_ + _) (splitCost _ _ _ ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (W.second_rms β hW hZ B) (add_nonneg (mul_nonneg (mul_nonneg hy hd) h₂) h₃)) hp

end Kpz.ThermalTransport.Train
