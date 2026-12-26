import Kpz.ThermalPressure.KernelShift
import Kpz.ThermalPressure.KernelSymbol
import Kpz.ThermalPressure.JointPoly
import Kpz.ThermalPressure.JointSine

/-!
# Approximation of test vectors by words of rows

A continuous function on the spectrum that is a polynomial in the row
phases, multiplied by a trigonometric polynomial in the momentum,
corresponds to a vector that is a finite combination of words of rows
applied to translated charges. Its distance to a test vector is the
distance of the spectral coordinates in mean square.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

lemma supported_mono {d : ℕ} [NeZero d] {x : Loc d} {r r' : ℕ} (hx : Supported x r)
    (hr : r ≤ r') : Supported x r' := by
  refine HL_mono ?_ hx
  intro y hy
  simp only [Iv,Set.mem_ofPred_eq] at hy ⊢
  omega

lemma supported_smul {d : ℕ} [NeZero d] {x : Loc d} {r : ℕ} (hx : ThermalTransport.Supported x r)
    (z : ℂ) : ThermalTransport.Supported (z • x) r := by
  unfold ThermalTransport.Supported at hx ⊢
  rw [Submodule.coe_smul]
  exact (HL _).smul_mem z hx

section Approx
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : Fusion.AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

namespace Rows
variable {X : FamilyRows hS D F hc g v}

lemma WordSum.zero (k : ℕ) (r : ℕ) : X.WordSum k 0 r 0 :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,by simp,fun j => j.elim0,fun j => j.elim0,
    fun j => j.elim0⟩

lemma WordSum.mono {k k' : ℕ} {Wt Wt' : ℝ} {r r' : ℕ} {b : g.form.H} (h : X.WordSum k Wt r b)
    (hk : k ≤ k') (hW : Wt ≤ Wt') (hr : r ≤ r') : X.WordSum k' Wt' r' b := by
  obtain ⟨N,a,l,l',x,rfl,ha,hl,hx,hx₁⟩ := h
  exact ⟨N,a,l,l',x,rfl,ha.trans hW,fun j => (hl j).trans hk,fun j => supported_mono (hx j) hr,hx₁⟩

lemma WordSum.smul {k : ℕ} {Wt : ℝ} {r : ℕ} {b : g.form.H} (h : X.WordSum k Wt r b) (z : ℂ) :
    X.WordSum k (‖z‖ * Wt) r (z • b) := by
  obtain ⟨N,a,l,l',x,rfl,ha,hl,hx,hx₁⟩ := h
  refine ⟨N,fun j => z * a j,l,l',x,?_,?_,hl,hx,hx₁⟩
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  · simp only [norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

lemma WordSum.sum {κ : Type*} (s : Finset κ) {k : ℕ} {Wt : κ → ℝ} {r : ℕ} {b : κ → g.form.H}
    (h : ∀ j ∈ s, X.WordSum k (Wt j) r (b j)) : X.WordSum k (∑ j ∈ s, Wt j) r (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordSum.zero (X := X) k r
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact WordSum.add X (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (X) (hv : v ≠ 0) (A : Model g.equilibrium (X.family hv).operators ρ)

omit [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma WordPoly.of_poly {k : ℕ} {Wt : ℝ} {σ : Ω → ℂ} (h : A.IsPoly k Wt σ) :
    ∃ f : C(Ω,ℂ), ⇑f = σ ∧ X.WordPoly k Wt (ρ f) := by
  obtain ⟨f,N,a,l,l',hf,hρ,ha,hl⟩ := h.rho
  exact ⟨f,hf,N,a,l,l',hρ,ha,hl⟩

omit [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma space_charge (k : ℤ) : ρ (A.space k) (cellCharge hS D hc g v) =
    g.form.embed (translate k (spinDensity (cellSpin ((spin hS D).act v) m))) := by
  rw [A.shift]
  exact g.form.T_embed k _

omit [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
/-- A polynomial in the row phases times a trigonometric polynomial in the momentum, applied
to the charge, is a combination of words of rows applied to translated charges. -/
theorem word_vector {k : ℕ} {Wt : ℝ} {σ : Ω → ℂ} (h : A.IsPoly k Wt σ) {rr : ℕ}
    (hr : Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr) (a : ℤ → ℂ) (L : ℕ) :
    ∃ f : C(Ω,ℂ), ⇑f = σ ∧
      X.WordSum k (Wt * max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
        ∑ j ∈ Finset.Icc (-(L:ℤ)) L, ‖a j‖) (rr + L)
        (ρ (f * ∑ j ∈ Finset.Icc (-(L:ℤ)) L, a j • A.space j) (cellCharge hS D hc g v)) := by
  obtain ⟨f,hf,hP⟩ := WordPoly.of_poly X hv A h
  refine ⟨f,hf,?_⟩
  set s := spinDensity (cellSpin ((spin hS D).act v) m)
  set q := max 1 ‖s‖
  have hq : 0 < q := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hx₁ (j : ℤ) : ‖translate j (((q⁻¹ : ℝ) : ℂ) • s)‖ ≤ 1 := by
    rw [norm_translate,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos hq]
    exact (inv_mul_le_one₀ hq).mpr (le_max_right _ _)
  have hW : 0 ≤ Wt := by
    obtain ⟨N,a,l,l',-,ha,-⟩ := hP
    exact (Finset.sum_nonneg fun j _ => norm_nonneg _).trans ha
  rw [map_mul,ContinuousLinearMap.mul_apply,map_sum,ContinuousLinearMap.sum_apply,map_sum,
    Finset.mul_sum]
  refine WordSum.sum _ fun j hj => ?_
  have hj' : j.natAbs ≤ L := by
    have := Finset.mem_Icc.mp hj
    omega
  rw [map_smul,ContinuousLinearMap.smul_apply,map_smul,space_charge X hv A j]
  have he : g.form.embed (translate j s) =
      (q : ℂ) • g.form.embed (translate j (((q⁻¹ : ℝ) : ℂ) • s)) := by
    rw [map_smul,map_smul,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hq.ne',
      Complex.ofReal_one,one_smul]
  rw [he,map_smul,smul_smul]
  have := ((WordPoly.apply X hP (supported_translate (supported_smul hr _) j) (hx₁ j)).mono le_rfl le_rfl
    (Nat.add_le_add_left hj' rr)).smul (a j * q)
  convert this using 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  ring

open SineSymbol Riemann in
/-- At one time, the test vector localized in momentum by a hat is within an explicit
distance of a combination of words of rows applied to translated charges. -/
theorem approx_at (he : ‖cellCharge hS D hc g v‖ = 1) (Dt : Transform ρ (cellCharge hS D hc g v))
    {κ : Flows} {M U T B Δ h t k₀ hψ : ℝ} {q K L rr r : ℕ} {b : RowIndex d × ℝ → ℝ}
    (hreg : ∀ i, RegularRow (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F)
    (hE : ∀ i ∈ rowSupport d M,
      PhaseEnergy (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F T B)
    (hsite : site ∈ rowSupport d M) (hT : 1/2 ≤ T) (hb : BandBound M U q b) (hm : 2 ≤ M)
    (hU : 0 ≤ U) (hr : 1 ≤ r) (hh : 0 < h)
    (hK : Frequency.order κ r * h ≤ PhaseEnergy.jetRadius (Frequency.order κ r + 1))
    (hΔ : 0 ≤ Δ) (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1)
    (hψ₀ : 0 < hψ) (hψπ : hψ ≤ Real.pi)
    (hrr : ThermalTransport.Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr)
    (Z : Jet.Test Ω) (hZ : ∀ w, Z.z w = Real.sin (t * (frequency (RowFamily.extend A Dt site).F κ r w -
      Cut.weighted (rowMeasure d) b (RowSum.angle fun j => (RowFamily.extend A Dt j).F) w))) :
    ∃ b₁ b₂ : g.form.H, coeff Dt b₁ =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
        (fun w => ((A.bump k₀ hψ w : ℝ) : ℂ) * (Z.z w : ℂ)) ∧ ‖b₁‖ ≤ 1 ∧
      X.WordSum (wordLength κ r h t + (rowSupport d M).card * (2*K))
        (productWeight b M Δ K t * max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
          ∑ n ∈ Finset.Icc (-(L:ℤ)) L,
            ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖) (rr + L) b₂ ∧
      ‖b₁ - b₂‖ ≤ Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ r b M B Δ K h t +
        2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1)))^2) := by
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := cyclicLaw_probability ρ _ he
  set Fx := fun j => (RowFamily.extend A Dt j).F
  set a : ℤ → ℂ := fun n => (hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))
  obtain ⟨f,hf,hw⟩ := word_vector X hv A (Model.symbol_poly (A := A) site κ r b M Δ K h t) hrr a L
  set φ := f * ∑ j ∈ Finset.Icc (-(L:ℤ)) L, a j • A.space j
  set u : Ω → ℂ := fun w => ((A.bump k₀ hψ w : ℝ) : ℂ) * (Z.z w : ℂ)
  have hZ₁ (w : Ω) : ‖(Z.z w : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact Z.bound w
  have hψ₁ (w : Ω) : ‖((A.bump k₀ hψ w : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast A.bump_le_one hψ₀ w
  have hu : Measurable u :=
    (Complex.measurable_ofReal.comp (measurable_subtype_coe.comp (A.bump_measurable k₀ hψ))).mul
      (Complex.measurable_ofReal.comp Z.measurable)
  have hu₁ (w : Ω) : ‖u w‖ ≤ 1 := by
    simp only [u,norm_mul]
    exact mul_le_one₀ (hψ₁ w) (norm_nonneg _) (hZ₁ w)
  obtain ⟨b₁,hb₁,hn₁,hd⟩ := test_vector Dt he hu hu₁ φ
  refine ⟨b₁,ρ φ (cellCharge hS D hc g v),hb₁,hn₁,hw,?_⟩
  set ε := 2 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1))
  have hε : 0 ≤ ε := by positivity
  have hf₁ (w : Ω) : ‖f w‖ ≤ 1 := by
    rw [hf]
    exact symbol_norm (fun w u => A.phases_unit _ _ _) (fun i _ w u => A.phases_unit _ _ _) w
  have hpt (w : Ω) : ‖u w - φ w‖^2 ≤ 4 * ‖(Z.z w : ℂ) - f w‖ + 2 * ε^2 := by
    have h₁ : φ w = f w * ∑ j ∈ Finset.Icc (-(L:ℤ)) L, a j * A.space j w := by
      simp [φ,ContinuousMap.coe_sum,Finset.sum_apply]
    have h₂ := A.bump_truncate (k₀ := k₀) hψ₀ hψπ L w
    have hZf : ‖(Z.z w : ℂ) - f w‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hZ₁ w,hf₁ w])
    have hdec : u w - φ w = ((A.bump k₀ hψ w : ℝ) : ℂ) * ((Z.z w : ℂ) - f w) +
        f w * (((A.bump k₀ hψ w : ℝ) : ℂ) - ∑ j ∈ Finset.Icc (-(L:ℤ)) L, a j * A.space j w) := by
      rw [h₁]; simp only [u]; ring
    have h₃ : ‖u w - φ w‖ ≤ ‖(Z.z w : ℂ) - f w‖ + ε := by
      rw [hdec]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hψ₁ w))
      · rw [norm_mul]
        exact (mul_le_mul (hf₁ w) h₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₄ := norm_nonneg (u w - φ w)
    have h₅ := norm_nonneg ((Z.z w : ℂ) - f w)
    nlinarith [mul_le_mul h₃ h₃ h₄ (add_nonneg h₅ hε),mul_nonneg h₅ (sub_nonneg.mpr hZf),
      sq_nonneg (‖(Z.z w : ℂ) - f w‖ - ε)]
  have hfm : Measurable fun w => ‖(Z.z w : ℂ) - f w‖ :=
    ((Complex.measurable_ofReal.comp Z.measurable).sub f.continuous.measurable).norm
  have hfi : Integrable (fun w => ‖(Z.z w : ℂ) - f w‖) (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 2 (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hZ₁ w,hf₁ w])
  have hgi : Integrable (fun w => 4 * ‖(Z.z w : ℂ) - f w‖ + 2 * ε^2)
      (cyclicLaw ρ (cellCharge hS D hc g v)) := (hfi.const_mul 4).add (integrable_const _)
  have hint : ∫ w, ‖u w - φ w‖^2 ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤
      4 * (∫ w, ‖(Z.z w : ℂ) - f w‖ ∂cyclicLaw ρ (cellCharge hS D hc g v)) + 2 * ε^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) hgi
      (ae_of_all _ hpt)).trans (le_of_eq ?_)
    rw [integral_add (hfi.const_mul 4) (integrable_const _),integral_const_mul,integral_const]
    simp
  have hmom := sine_moment (μ := cyclicLaw ρ (cellCharge hS D hc g v)) (F := Fx) (c := κ) (site := site) hreg hE hsite hT
    hb hm hU hr hh hK hΔ hs
  have hB := (hE site hsite).large
  have hbd := bound_nonneg (μ := cyclicLaw ρ (cellCharge hS D hc g v)) (c := κ) (r := r) (b := b) (M := M) (K := K) (t := t)
    hB hh.le hΔ
  have hae := Model.symbol_ae (A := A) (μ := cyclicLaw ρ (cellCharge hS D hc g v)) (F := Fx)
    (fun i u => (RowFamily.extend A Dt i).real u) site κ r b M Δ K h t
  have hZf : ∫ w, ‖(Z.z w : ℂ) - f w‖ ∂cyclicLaw ρ (cellCharge hS D hc g v) ≤ bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ r b M B Δ K h t := by
    have hzm : Measurable fun w => (Z.z w : ℂ) - f w :=
      (Complex.measurable_ofReal.comp Z.measurable).sub f.continuous.measurable
    rw [integral_norm_eq_lintegral_eNorm hzm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hbd (le_trans (le_of_eq ?_) hmom)
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with w hw
    rw [hZ w,hf,← hw]
  rw [← Real.sqrt_sq (norm_nonneg (b₁ - ρ φ (cellCharge hS D hc g v))),hd]
  exact Real.sqrt_le_sqrt (by linarith)

open SineSymbol Riemann in
/-- The sine comparison for the spectral law localized in momentum by a hat. The word length,
the total weight, the support and the distance are explicit in the time resolution, the Riemann
step of the band, the step of the frequency differences and the truncation of the hat. The flow
`κ` of the frequency need not be the flow `c` of the Gibbs state. -/
theorem sine_comparison (hF : Canonical hS D F) (hT : F.spectrum T) (he : ‖cellCharge hS D hc g v‖ = 1)
    {W : Fusion.Family d} {r : ℕ} {J : ℂ} (hw : WeightLaw (tiltWeight F T hc) W r J) :
    ∃ Cr δr Cs : ℝ, 0 < δr ∧ 0 ≤ Cr ∧ 0 ≤ Cs ∧ ∀ (_ : DoubleRows hS D (registers F) hc g v)
      (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) (C : Cutoff)
      {κ : Flows} {M U Tw Bw Δ h δ k₀ hψ Tap : ℝ} {q K L rr : ℕ},
      (∀ i, RegularRow (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F) →
      (∀ i ∈ rowSupport d M,
        PhaseEnergy (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F Tw Bw) →
      site ∈ rowSupport d M → 1/2 ≤ Tw →
      BandBound M U q (bandDensity (tiltWeight F T hc) W r C M) → 2 ≤ M → 0 ≤ U →
      1 ≤ r → 0 < h →
      Frequency.order κ r * h ≤ PhaseEnergy.jetRadius (Frequency.order κ r + 1) → 0 ≤ Δ →
      0 < δ → (∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
        |δ⁻¹ * cell (bandDensity (tiltWeight F T hc) W r C M) Δ K i k| ≤ 1) →
      0 < hψ → hψ ≤ Real.pi →
      ThermalTransport.Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr →
      1/2 < Tap → Tap < 1 →
      1 - Tap ≤ δr / (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
        (wordBound κ r h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr + L)
        (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
            |cell (bandDensity (tiltWeight F T hc) W r C M) Δ K i k|) *
          max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
          ∑ n ∈ Finset.Icc (-(L:ℤ)) L,
            ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖))^2 →
      RowSum.SineComparison ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
          (fun w => A.bump k₀ hψ w))
        (fun j => (RowFamily.extend A Dt j).F) site κ (tiltWeight F T hc) W r C M Tap δ
        ((∑ i ∈ rowSupport d M, ∫ x, |RowSum.g W r i x * (1+|x|)|) *
          (2 * Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ r
              (bandDensity (tiltWeight F T hc) W r C M) M Bw Δ K h δ⁻¹ +
              2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1)))^2) +
            Cr * (2 + Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ r
              (bandDensity (tiltWeight F T hc) W r C M) M Bw Δ K h δ⁻¹ +
              2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1)))^2)) *
            (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
              (wordBound κ r h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr + L)
              (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
                  |cell (bandDensity (tiltWeight F T hc) W r C M) Δ K i k|) *
                max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
                ∑ n ∈ Finset.Icc (-(L:ℤ)) L,
                  ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖))^2 *
            (1 - Tap))) := by
  obtain ⟨Cr,δr,Cs,hδr,hCr,hCs,hmain⟩ := X.sine_of_approx (Ω := Ω) (ρ := ρ) hF hT hv he hw
  refine ⟨Cr,δr,Cs,hδr,hCr,hCs,?_⟩
  intro Y A Dt C κ M U Tw Bw Δ h δ k₀ hψ Tap q K L rr hreg hE hsite hTw hb hm hU hr hh hK hΔ hδ hs
    hψ₀ hψπ hrr hT₁ hT₂ hT₃
  have hB := (hE site hsite).large
  refine hmain Y A Dt (A.bump_measurable k₀ hψ) (fun w => A.bump_le_one hψ₀ w) C (by linarith)
    (by positivity) (by positivity) (supported_mono hrr (Nat.le_add_right _ _)) ?_ hT₁ hT₂ hT₃
  intro t ht Z hZ
  have htt : |t| ≤ δ⁻¹ := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hs' : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
      |t * cell (bandDensity (tiltWeight F T hc) W r C M) Δ K i k| ≤ 1 := by
    intro i hi k hk
    refine le_trans ?_ (hs i hi k hk)
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_mul_of_nonneg_right htt (abs_nonneg _)
  obtain ⟨b₁,b₂,h₁,h₂,h₃,h₄⟩ := approx_at X hv A he Dt (k₀ := k₀) (L := L) hreg hE hsite hTw hb
    hm hU hr hh hK hΔ hs' hψ₀ hψπ hrr Z (fun w => by rw [hZ w]; rfl)
  refine ⟨b₁,b₂,h₁,h₂,h₃.mono (Nat.add_le_add_right (wordLength_le htt) _) ?_ le_rfl,
    h₄.trans (Real.sqrt_le_sqrt ?_)⟩
  · have h₅ : 0 ≤ ∑ n ∈ Finset.Icc (-(L:ℤ)) L,
        ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    gcongr
    exact productWeight_le htt
  · have := bound_mono (μ := cyclicLaw ρ (cellCharge hS D hc g v)) (c := κ) (r := r)
      (b := bandDensity (tiltWeight F T hc) W r C M) (M := M) (K := K) hB hh.le hΔ htt
    linarith

end Rows

end Approx

end Kpz.ThermalPressure.Kernel
