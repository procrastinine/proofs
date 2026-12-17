import Kpz.ThermalPressure.Head

/-!
# Uniform end estimates for finite spectral charts
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion
variable {N k m : ℕ} [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Rep G α} {J I : Type} [Fintype J] [Fintype I]
    {P : PairSpectrum A V J} {C : Coordinates J I} {w : ℂ} {i : RowIndex k}

def diagonalJet (P : PairSpectrum A V J) (C : Coordinates J I) (m : ℕ) (z : ℂ) (l : Fin m) :=
  centred (P.op (jetCoeff C z l.val))

omit [NeZero d] [Nonempty α] [NeZero m] in
lemma diagonal_analytic (P : PairSpectrum A V J) (h : GapFree C w) :
    AnalyticAt ℂ (diagonalJet P C m) w := by
  have hd (j : J) (l : ℕ) : AnalyticAt ℂ (iteratedDeriv l (phaseSum C j)) w := by
    induction l with
    | zero => simpa using h.analytic j
    | succ l ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hv (l : Fin m) : AnalyticAt ℂ (fun z => jetCoeff C z l.val) w :=
    AnalyticAt.pi (f := fun j z => jetCoeff C z l.val j) fun j =>
      analyticAt_const.mul (analyticAt_const.mul (hd j _))
  exact AnalyticAt.pi (f := fun l z => diagonalJet P C m z l) fun l =>
    ((centreMap d α).toContinuousLinearMap.analyticAt _).comp
      (((Sparse.spectralHom P).toLinearMap.toContinuousLinearMap.analyticAt _).comp (hv l))

lemma spectral_jet (h : C.Matches P) (i : RowIndex k)
    (B : ℝ) (hB : 0 < B)
    (h₁ : ∀ (l : Fin m) j, ‖chiefCoeff C i w l.val j‖ ≤ B * magnitude i w)
    (h₂ : ∀ (l : Fin m) j, ‖jetCoeff C w l.val j - chiefCoeff C i w l.val j‖ ≤
        B*((scale i w)⁻¹*magnitude i w)) :
    JetBound m i w A.T V (diagonalJet P C m w) (2*B) := by
  have ha := magnitude_pos i w
  have hs := zero_lt_one.trans_le (scale_one i w)
  refine ⟨fun l => ?_,fun l => ?_,?_,?_⟩
  · exact diagonal_ptr _ _
  · rw [head_eq h]
    exact diagonal_ptr _ _
  · rw [mul_assoc]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    rw [head_eq h]
    exact diagonal_norm _ (by positivity) (h₁ l)
  · rw [mul_assoc]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    rw [Pi.sub_apply,diagonalJet,head_eq h,diagonal_sub]
    exact diagonal_norm _ (by positivity) (h₂ l)

variable {Q : RationalSquare V} {D : ℕ}

def Chart (R : SpectralRow Q) (A : Rep G R.Aux) (i : RowIndex k) (D : ℕ) : Prop :=
  ∃ (J I : Type) (_ : Fintype J) (_ : Fintype I)
    (P : PairSpectrum A V J) (C : Coordinates J I),
    C.Matches P ∧ Phases C ∧ Depth C i D ∧ R.U = spectralGate P C

def ExtendedJet (rows : RowIndex k → SpectralRow Q)
    (A : ∀ i, Rep G (rows i).Aux) (m : ℕ) [NeZero m] :=
  ∃ B L : ℝ, 0 < B ∧ ∀ i, ∃ X : ℂ → Fin m → Term (rows i).Aux d,
    (∀ w, Jet.Strip.inside w → X w = fieldJet m (rows i).U w) ∧
    ∀ w, cone i.2 w → L ≤ scale i w →
      AnalyticAt ℂ X w ∧ JetBound m i w (A i).T V (X w) B

theorem chart_extension {rows : RowIndex k → SpectralRow Q}
    {A : ∀ i, Rep G (rows i).Aux}
    (h : ∀ i, Chart (rows i) (A i) i D) (m : ℕ) [NeZero m] :
    ExtendedJet rows A m := by
  obtain ⟨B,L,hB,he⟩ := uniform_jetCoeff k m D
  let W := 8*D*(1+(D:ℝ)) + B + 1
  have hp : 0 < W := by unfold W;positivity
  refine ⟨2*W,max L (2*(D:ℝ)),by positivity,?_⟩
  intro i
  obtain ⟨J,I,hJ,hI,P,C,hm,hf,hp',hu⟩ := h i
  refine ⟨diagonalJet P C m,fun w hw => ?_,fun w hw hs => ?_⟩
  · rw [hu]
    exact funext fun l => (field_eq P hf hw l).symm
  refine ⟨diagonal_analytic P (hp'.free hf hw ((le_max_right _ _).trans hs)),?_⟩
  have ha := magnitude_pos i w
  have hn := zero_lt_one.trans_le (scale_one i w)
  refine spectral_jet hm _ _ hp (fun l j => ?_) (fun l j => ?_)
  · exact (hp'.chief hf j hw l.val).trans (mul_le_mul_of_nonneg_right
      (show 8*D*(1+(D:ℝ)) ≤ W by unfold W;linarith) ha.le)
  · exact (he hp' hf j l w hw ((le_max_left _ _).trans hs)).trans (mul_le_mul_of_nonneg_right
      (show B ≤ W by unfold W;linarith [show 0 ≤ 8*D*(1+(D:ℝ)) by positivity]) (by positivity))

theorem chart_bound {rows : RowIndex k → SpectralRow Q}
    {A : ∀ i, Rep G (rows i).Aux}
    (h : ∀ i, Chart (rows i) (A i) i D) (m : ℕ) [NeZero m] :
    RateBound rows (fun i => (A i).T) m := by
  obtain ⟨B,L,hB,he⟩ := chart_extension h m
  refine ⟨B,max L 4,hB,fun i w hw hs => ?_⟩
  obtain ⟨X,hx,ha⟩ := he i
  obtain ⟨hL,h₄⟩ := max_le_iff.mp hs
  unfold Near
  rw [←hx w hw]
  exact (ha w (cone_strip hw h₄) hL).2

end Kpz.ThermalPressure
