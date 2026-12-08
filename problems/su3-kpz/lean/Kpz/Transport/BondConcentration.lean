import Kpz.Transport.BondMarginal
import Kpz.Transport.BondSpectrum

noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.ZeroMomentum

def transferBox (kl ku wl wu : ℝ) := {p : ℝ × ℝ | kl < |p.1| ∧ |p.1| < ku ∧ wl < |p.2| ∧ |p.2| < wu}

theorem measurable_transferBox (kl ku wl wu : ℝ) : MeasurableSet (transferBox kl ku wl wu) := by
  have hF : Measurable (fun p : ℝ × ℝ => |p.1|) := measurable_abs.comp measurable_fst
  have hS : Measurable (fun p : ℝ × ℝ => |p.2|) := measurable_abs.comp measurable_snd
  exact (measurableSet_lt (measurable_const (a := kl)) hF).inter ((measurableSet_lt hF (measurable_const (a := ku))).inter
    ((measurableSet_lt (measurable_const (a := wl)) hS).inter (measurableSet_lt hS (measurable_const (a := wu)))))

private theorem box_compl {kl ku wl wu : ℝ} (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    μ.real (transferBox kl ku wl wu)ᶜ ≤ μ.real (Prod.fst ⁻¹' {k : ℝ | |k| ≤ kl}) +
      μ.real (Prod.fst ⁻¹' {k : ℝ | ku ≤ |k|}) + μ.real (Prod.snd ⁻¹' {ω : ℝ | |ω| ≤ wl}) +
      μ.real (Prod.snd ⁻¹' {ω : ℝ | wu ≤ |ω|}) := by
  let a : Set (ℝ × ℝ) := Prod.fst ⁻¹' {k : ℝ | |k| ≤ kl}
  let b : Set (ℝ × ℝ) := Prod.fst ⁻¹' {k : ℝ | ku ≤ |k|}
  let c : Set (ℝ × ℝ) := Prod.snd ⁻¹' {ω : ℝ | |ω| ≤ wl}
  let e : Set (ℝ × ℝ) := Prod.snd ⁻¹' {ω : ℝ | wu ≤ |ω|}
  have hsub : (transferBox kl ku wl wu)ᶜ ⊆ ((a∪b)∪c)∪e := by
    intro p hp
    change ¬ (kl < |p.1| ∧ |p.1| < ku ∧ wl < |p.2| ∧ |p.2| < wu) at hp
    change ((|p.1| ≤ kl ∨ ku ≤ |p.1|) ∨ |p.2| ≤ wl) ∨ wu ≤ |p.2|
    push_neg at hp
    grind
  have h₁ := measureReal_union_le (μ := μ) ((a∪b)∪c) e
  have h₂ := measureReal_union_le (μ := μ) (a∪b) c
  have h₃ := measureReal_union_le (μ := μ) a b
  change _ ≤ μ.real a + μ.real b + μ.real c + μ.real e
  linarith [measureReal_mono (μ := μ) hsub]

def logTransferBox (B τ : ℝ) := transferBox (exp (-(2/3)*τ-B*Phi τ)) (exp (-(2/3)*τ+B*Phi τ))
  (exp (-τ-B*Phi τ)) (exp (-τ+B*Phi τ))

theorem bond_concentration_exp {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ τ in atTop, ∀ (q : Matrix (Fin d) (Fin d) ℂ)
      (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0), IsProbabilityMeasure (bondLaw hH h0 hq (exp τ)) ∧
      1-C*exp (-Phi τ) ≤ (bondLaw hH h0 hq (exp τ)).real (logTransferBox B τ) := by
  obtain ⟨l,u,D,T,hl,hu,hD,hT,G⟩ := bond_growth_log d hd
  obtain ⟨V,E,hV,hE,VU⟩ := local_small_upper hd
  obtain ⟨W,F,hW,hF,WT⟩ := local_tail_kernel hd
  obtain ⟨Y,J,hY,hJ,YT⟩ := wave_low_bound hd
  let B := 3*(D+2*E+F+J+1)
  let K := Y+π^2+V+W
  have hB : 0 < B := by dsimp [B]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T₀,h₀⟩ := Phi_little_o (inv_pos.mpr hB)
  refine ⟨B,K/l,hB,div_pos hK hl,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max T T₀))] with τ hτ
  intro q hH h0 hq
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτT : T ≤ τ := (le_max_left _ _).trans ((le_max_right _ _).trans hτ)
  have hτ₀ : T₀ ≤ τ := (le_max_right _ _).trans ((le_max_right _ _).trans hτ)
  have hτ0 : 0 ≤ τ := by linarith
  have hΦ := Phi_nonneg τ
  have hBΦ := mul_nonneg hB.le hΦ
  have hsmall := mul_le_mul_of_nonneg_left (h₀ τ hτ₀) hB.le
  rw [← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] at hsmall
  let kl := exp (-(2/3)*τ-B*Phi τ)
  let ku := exp (-(2/3)*τ+B*Phi τ)
  let wl := exp (-τ-B*Phi τ)
  let wu := exp (-τ+B*Phi τ)
  let μ := bondWeight hH h0 hq (exp τ)
  let m := bondVariance q (exp τ)
  let e := exp ((2/3)*τ-(D+1)*Phi τ)
  have Epos : 0 < e := exp_pos _
  have hIb (c : ℝ) (hc : c ≤ -(D+1)) : exp ((2/3)*τ+c*Phi τ) ≤ e := by
    apply exp_le_exp.mpr
    change _ ≤ (2/3)*τ-(D+1)*Phi τ
    have := mul_le_mul_of_nonneg_right hc hΦ; linarith
  have lowK : μ.real (Prod.fst ⁻¹' {k : ℝ | |k| ≤ kl}) ≤ Y*e := by
    refine (YT q hH h0 hq τ kl hτ1 (exp_pos _).le).trans ?_
    dsimp only [kl]; rw [mul_assoc,← exp_add]; apply mul_le_mul_of_nonneg_left _ hY
    convert hIb (J-B) (by dsimp [B]; linarith) using 2 <;> ring
  have hiK : μ.real (Prod.fst ⁻¹' {k : ℝ | ku ≤ |k|}) ≤ π^2*e := by
    refine (wave_high_bound hd hH h0 hq _ (r := ku) (exp_pos _)).trans ?_
    dsimp only [ku]; rw [div_eq_mul_inv,← exp_neg]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    convert hIb (-B) (by dsimp [B]; linarith) using 2 <;> ring
  have lowW : μ.real (Prod.snd ⁻¹' {ω : ℝ | |ω| ≤ wl}) ≤ V*e := by
    let s := {ω : ℝ | |ω| ≤ wl}
    have hm : MeasurableSet s := measurableSet_le continuous_abs.measurable measurable_const
    let L := τ+B*Phi τ
    have hL : 0 ≤ L := by dsimp [L]; linarith
    have hP := (Phi_mono hL (show L ≤ 2*τ by dsimp [L]; linarith)).trans (Phi_two_mul hτ0)
    have hw : s = Icc (-exp (-L)) (exp (-L)) := by
      have h : wl = exp (-L) := by dsimp [wl,L]; congr 1; ring
      ext x; change |x| ≤ wl ↔ _; rw [h]; exact abs_le
    change (bondWeight hH h0 hq (exp τ)).real (Prod.snd ⁻¹' s) ≤ _
    rw [bondWeight_freq hH h0 hq hm]
    have hi := local_kernel_integrable hH h0 hq (exp τ)
    calc _ ≤ ∫ _ in s, exp τ ^2 ∂localCurrent hH h0 hq :=
         setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hm (fun _ _ => kernT_le _ _)
      _ ≤ (V*exp (-(4/3)*L+E*Phi L))*exp τ^2 := by
        rw [setIntegral_const,smul_eq_mul,hw]; exact mul_le_mul_of_nonneg_right (VU q hH h0 hq L hL) (sq_nonneg _)
      _ ≤ V*e := by
        rw [mul_assoc,sq,← exp_add,← exp_add]
        apply mul_le_mul_of_nonneg_left _ hV.le
        refine (exp_le_exp.mpr ?_).trans (hIb (2*E-(4/3)*B) (by dsimp [B]; linarith))
        have := mul_le_mul_of_nonneg_left hP hE
        dsimp only [L] at *; linarith
  have hiW : μ.real (Prod.snd ⁻¹' {ω : ℝ | wu ≤ |ω|}) ≤ W*e := by
    let L := τ-B*Phi τ
    have hL : 0 ≤ L := sub_nonneg.mpr hsmall
    have hP := Phi_mono hL (show L ≤ τ by dsimp [L]; linarith)
    have hw : wu = exp (-L) := by dsimp [wu,L]; congr 1; ring
    change (bondWeight hH h0 hq (exp τ)).real _ ≤ _
    rw [bondWeight_freq hH h0 hq (measurableSet_le measurable_const continuous_abs.measurable),hw]
    refine (WT q hH h0 hq L (exp τ) hL).trans ?_
    apply mul_le_mul_of_nonneg_left _ hW.le
    refine (exp_le_exp.mpr ?_).trans (hIb (F-(2/3)*B) (by dsimp [B]; linarith))
    have := mul_le_mul_of_nonneg_left hP hF
    dsimp only [L] at *; linarith
  have hweight : μ.real (logTransferBox B τ)ᶜ ≤ K*e := by
    have h := box_compl (kl := kl) (ku := ku) (wl := wl) (wu := wu) μ
    change μ.real (transferBox kl ku wl wu)ᶜ ≤ _
    dsimp only [K]; linarith
  have hg := (G q hH h0 hq τ hτT).1
  have hm : 0 < m := (mul_pos hl (exp_pos _)).trans_le hg
  haveI hp := bondLaw_prob hd hH h0 hq hm
  refine ⟨hp,?_⟩
  have hs : MeasurableSet (logTransferBox B τ) := measurable_transferBox _ _ _ _
  have hrel : (bondLaw hH h0 hq (exp τ)).real (logTransferBox B τ)ᶜ = μ.real (logTransferBox B τ)ᶜ/m := by
    rw [Measure.real,bondLaw,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le]
    change m⁻¹*((μ (logTransferBox B τ)ᶜ).toReal) = ((μ (logTransferBox B τ)ᶜ).toReal)/m
    ring
  have hratio : μ.real (logTransferBox B τ)ᶜ/m ≤ K/l*exp (-Phi τ) := by
    rw [div_le_iff₀ hm]
    refine hweight.trans ?_
    have hu := mul_le_mul_of_nonneg_left hg (show 0 ≤ K/l*exp (-Phi τ) by positivity)
    change _ ≤ _ * m at hu
    refine le_trans (le_of_eq ?_) hu
    dsimp only [e]
    rw [show (2/3)*τ-(D+1)*Phi τ = -Phi τ + ((2/3)*τ-D*Phi τ) by ring,exp_add]
    field_simp
  rw [← hrel,measureReal_compl hs,probReal_univ] at hratio
  linarith

end Kpz.Transport
namespace Kpz.Main
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem bond_concentration (hd : 2 ≤ d) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ t in atTop, ∀ (q : Matrix (Fin d) (Fin d) ℂ)
      (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0), IsProbabilityMeasure (bondLaw hH h0 hq t) ∧
      1-C*exp (-Phi (log t)) ≤ (bondLaw hH h0 hq t).real
        (transferBox (t^(-(2/3):ℝ)*exp (-B*Phi (log t))) (t^(-(2/3):ℝ)*exp (B*Phi (log t)))
          (t⁻¹*exp (-B*Phi (log t))) (t⁻¹*exp (B*Phi (log t)))) := by
  obtain ⟨B,C,hB,hC,H⟩ := bond_concentration_exp hd
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [tendsto_log_atTop.eventually H,eventually_gt_atTop (0:ℝ)] with t ht hp
  have hk : t^(-(2/3):ℝ) = exp (-(2/3)*log t) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have he : exp (-log t) = t⁻¹ := by rw [exp_neg,exp_log hp]
  intro q hH h0 hq
  have hh := ht q hH h0 hq
  change IsProbabilityMeasure (bondLaw hH h0 hq (exp (log t))) ∧ _ at hh
  rw [exp_log hp] at hh
  simpa only [logTransferBox,sub_eq_add_neg,neg_mul,exp_add,hk,he] using hh
theorem bond_power_concentration (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => (bondLaw hH h0 hq t).real
      (transferBox (t^(-(2/3)-δ)) (t^(-(2/3)+δ)) (t^(-1-δ)) (t^(-1+δ)))) atTop (𝓝 1) := by
  obtain ⟨B,C,hB,hC,H⟩ := bond_concentration_exp hd
  have cv : Tendsto (fun t : ℝ => 1-C*exp (-Phi (log t))) atTop (𝓝 1) := by
    have hh := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_Phi_atTop)).comp tendsto_log_atTop).const_mul C
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub hh
  obtain ⟨L₀,h₀⟩ := Phi_little_o (div_pos hδ hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' cv (tendsto_const_nhds (x := (1:ℝ))) ?_ ?_
  · filter_upwards [tendsto_log_atTop.eventually H,eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_ge_atTop L₀] with t ht htp hL
    obtain ⟨hprob,hm⟩ := ht q hH h0 hq
    rw [exp_log htp] at hprob hm
    letI := hprob
    apply hm.trans (measureReal_mono (μ := bondLaw hH h0 hq t) ?_)
    intro p hp
    have h := h₀ (log t) hL
    rw [div_mul_eq_mul_div,le_div_iff₀ hB] at h
    change _ < |p.1| ∧ |p.1| < _ ∧ _ < |p.2| ∧ |p.2| < _
    change _ < |p.1| ∧ |p.1| < _ ∧ _ < |p.2| ∧ |p.2| < _ at hp
    simp only [Real.rpow_def_of_pos htp]
    exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by linarith)) hp.1,
      hp.2.1.trans_le (exp_le_exp.mpr (by linarith)),lt_of_le_of_lt (exp_le_exp.mpr (by linarith)) hp.2.2.1,
      hp.2.2.2.trans_le (exp_le_exp.mpr (by linarith))⟩
  · filter_upwards [tendsto_log_atTop.eventually H,eventually_gt_atTop (0:ℝ)] with t ht htp
    have hp := (ht q hH h0 hq).1
    rw [exp_log htp] at hp
    letI := hp
    exact measureReal_le_one
end Kpz.Main
