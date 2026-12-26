import Kpz.ThermalOrder.MeanTransport
import Kpz.ThermalOrder.FastGrowth

/-!
# Comparing the transport of charges that a symmetry relates

The second moment of the spin function, without its normalization, is a positive quadratic form of the charge. A rotation of the sites that commutes with the field and with the interaction does not change it.
The charges whose second moments are bounded by the one of a given charge are therefore a linear space that is closed under commutators with the generators of these rotations.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Setting Kpz.LaxFamily Kpz.Lax Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open Kpz.CurrentBound (locAlg)
open scoped Matrix Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ q r A : One d}

/-- Rotations of one site act on the whole chain through the sum of the generators. -/
theorem evo_total {n : ℕ} (A q : One d) (s : ℝ) (j : Fin n) : evo (∑ i, loc i A) s (loc j q) = loc j (evo A s q) := by
  have hexp (t : ℝ) : expI (loc j A : Obs d n) t = loc j (expI A t) := by
    letI : NormedAlgebra ℚ (One d) := NormedAlgebra.restrictScalars ℚ ℝ _
    let f : One d →ₐ[ℂ] Obs d n := locAlg j
    have h := NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional ((t:ℂ)•(Complex.I•A))
    rw [map_smul,map_smul] at h
    unfold expI
    rw [← Complex.coe_smul,← Complex.coe_smul]
    exact h.symm
  have hne (X : One d) : Commute (∑ i ∈ univ.erase j, (loc i A : Obs d n)) (loc j X) := Commute.sum_left _ _ _ fun i hi => loc_comm (ne_of_mem_erase hi) _ _
  rw [← add_sum_erase _ _ (mem_univ j),evo_add_of_commute (hne A) (hne q),evo,evo,hexp,hexp,loc_mul_loc,loc_mul_loc]

theorem conserves_add (hq : η.Conserves q) (hr : η.Conserves r) : η.Conserves (q+r) := by
  have e : (loc 0 (q+r)+loc 1 (q+r) : Obs d 2) = (loc 0 q+loc 1 q)+(loc 0 r+loc 1 r) := by
    rw [Kpz.Lax.loc_add,Kpz.Lax.loc_add]
    abel
  rw [Bond.Conserves,e]
  exact Commute.add_right hq hr

theorem conserves_smul (z : ℂ) (hq : η.Conserves q) : η.Conserves (z•q) := by
  rw [Bond.Conserves,Kpz.Lax.loc_smul,Kpz.Lax.loc_smul,← smul_add]
  exact Commute.smul_right hq z

/-- The conserved Hermitian charges with mean zero in all open chains. -/
def neutral (η : Bond d) (β : ℝ) (ψ : One d) : Submodule ℝ (One d) where
  carrier := {q | η.Conserves q ∧ qᴴ = q ∧ trace q = 0 ∧ ∀ (n : ℕ) (x : Fin (n+1)), gibbs (fieldEnergy η β ψ n) 1 (loc x q) = 0}
  zero_mem' := ⟨conserves_zero η,conjTranspose_zero,trace_zero _ _,fun n x => by rw [Kpz.Lax.loc_zero,gibbs_zero_matrix]⟩
  add_mem' := fun {q r} ⟨h₁,h₂,h₃,h₄⟩ ⟨k₁,k₂,k₃,k₄⟩ => ⟨conserves_add h₁ k₁,by rw [conjTranspose_add,h₂,k₂],by rw [trace_add,h₃,k₃,add_zero],fun n x => by rw [Kpz.Lax.loc_add,gibbs_add,h₄,k₄,add_zero]⟩
  smul_mem' := fun a q ⟨h₁,h₂,h₃,h₄⟩ => by
    rw [← Complex.coe_smul]
    exact ⟨conserves_smul a h₁,by rw [conjTranspose_smul,h₂,RCLike.star_def,Complex.conj_ofReal],by rw [trace_smul,h₃,smul_zero],fun n x => by rw [Kpz.Lax.loc_smul,gibbs_smul,h₄,mul_zero]⟩

theorem mem_neutral : q ∈ neutral η β ψ ↔ η.Conserves q ∧ qᴴ = q ∧ trace q = 0 ∧ ∀ (n : ℕ) (x : Fin (n+1)), gibbs (fieldEnergy η β ψ n) 1 (loc x q) = 0 := Iff.rfl

/-- The increment of the second moment of the spin function, without a normalization. -/
def momentSum (η : Bond d) (β : ℝ) (ψ q : One d) (t : ℝ) : ℝ := ∑' x : ℤ, |(x:ℝ)|^(2:ℝ)*(limUnder atTop (polarSpin η β ψ q t x)-limUnder atTop (polarSpin η β ψ q 0 x))

theorem polar_zero_charge (t : ℝ) (x : ℤ) : Tendsto (polarSpin η β ψ 0 t x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  rw [polarSpin,Kpz.Lax.loc_zero,Matrix.zero_mul,gibbs_zero_matrix,Complex.zero_re]

theorem momentSum_zero (t : ℝ) : momentSum η β ψ 0 t = 0 := by
  simp only [momentSum,(polar_zero_charge _ _).limUnder_eq,sub_self,mul_zero,tsum_zero]

/-- The unnormalized moment is a positive multiple of the variance of the current spectrum. -/
theorem momentSum_variance (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) (hn : q ≠ 0) :
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 ((polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn).correlation.C t x))) ∧
    ∀ t, momentSum η β ψ q t = (polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn).correlation.χ*(polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn).spectrum.symm.variance 0 t := by
  let A := polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn
  have hz : bulkMean η β ψ q = 0 := tendsto_nhds_unique (tendsto_bulkMean hψ q) (tendsto_const_nhds.congr fun n => (hq.2.2.2 _ _).symm)
  have hs := spin_limit (β:=β) hψ hq.1 hq.2.1 hq.2.2.1 hn hz
  refine ⟨hs,fun t => ?_⟩
  have h := moment_variance hψ hq.1 hq.2.2.1 hn hs t
  have hχ : ∑' x : ℤ, limUnder atTop (polarSpin η β ψ q 0 x) = A.correlation.χ := tsum_congr fun x => (hs 0 x).limUnder_eq
  rw [polarMoment,hχ,div_eq_iff A.correlation.χ_pos.ne'] at h
  exact h.trans (mul_comm _ _)

theorem momentSum_nonneg (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) (t : ℝ) : 0 ≤ momentSum η β ψ q t := by
  by_cases hn : q = 0
  · rw [hn,momentSum_zero]
  · rw [(momentSum_variance hψ hq hn).2]
    exact mul_nonneg (Correlation.χ_pos _).le (Spectrum.variance_nonneg _ 0 t)

theorem momentSum_continuous (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) : Continuous (momentSum η β ψ q) := by
  by_cases hn : q = 0
  · rw [hn]
    exact continuous_const.congr fun t => (momentSum_zero t).symm
  · exact (continuous_const.mul (Spectrum.variance_time _)).congr fun t => ((momentSum_variance hψ hq hn).2 t).symm

/-- The spin function has a limit whose increments have a finite second moment. -/
theorem polar_limits (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) : ∃ C : ℝ → ℤ → ℝ, (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (C t x))) ∧ ∀ t, Summable fun x : ℤ => |(x:ℝ)|^(2:ℝ)*(C t x-C 0 x) := by
  by_cases hn : q = 0
  · refine ⟨fun _ _ => 0,fun t x => hn ▸ polar_zero_charge t x,fun t => ?_⟩
    simp only [sub_self,mul_zero]
    exact summable_zero
  · let A := polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn
    refine ⟨A.correlation.C,(momentSum_variance hψ hq hn).1,fun t => ?_⟩
    have h := (A.correlation.summable_moment t two_pos le_rfl).mul_left A.correlation.χ
    refine Summable.of_norm (h.congr fun x => ?_)
    have hχ := A.correlation.χ_pos
    rw [Correlation.change,abs_div,abs_of_pos hχ,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    field_simp

theorem momentSum_eq {C : ℝ → ℤ → ℝ} (h : ∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (C t x))) (t : ℝ) : momentSum η β ψ q t = ∑' x : ℤ, |(x:ℝ)|^(2:ℝ)*(C t x-C 0 x) :=
  tsum_congr fun x => by rw [(h t x).limUnder_eq,(h 0 x).limUnder_eq]

theorem polar_form (t : ℝ) (x : ℤ) (n : ℕ) (hn : x.natAbs ≤ n) : ∃ j : Fin (edges n+1), ∀ q : One d, polarSpin η β ψ q t x n = (gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q*evo (chainH η n) t (loc j q))).re := by
  obtain ⟨j,hj,-⟩ := inBox_spin_at (1:One d) x n hn
  refine ⟨j,fun q => ?_⟩
  obtain ⟨j',hj',e⟩ := inBox_spin_at q x n hn
  have hjj : j' = j := by
    apply Fin.ext
    unfold offset at hj hj'
    omega
  rw [polarSpin,e,hjj]

/-- The parallelogram identity. -/
theorem momentSum_parallelogram (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) (hr : r ∈ neutral η β ψ) (t : ℝ) :
    momentSum η β ψ (q+r) t+momentSum η β ψ (q-r) t = 2*momentSum η β ψ q t+2*momentSum η β ψ r t := by
  obtain ⟨C₁,h₁,s₁⟩ := polar_limits hψ (Submodule.add_mem _ hq hr)
  obtain ⟨C₂,h₂,s₂⟩ := polar_limits hψ (Submodule.sub_mem _ hq hr)
  obtain ⟨C₃,h₃,s₃⟩ := polar_limits hψ hq
  obtain ⟨C₄,h₄,s₄⟩ := polar_limits hψ hr
  have key (t : ℝ) (x : ℤ) : C₁ t x+C₂ t x = 2*C₃ t x+2*C₄ t x := by
    refine tendsto_nhds_unique ((h₁ t x).add (h₂ t x)) ((((h₃ t x).const_mul 2).add ((h₄ t x).const_mul 2)).congr' ?_)
    filter_upwards [eventually_ge_atTop x.natAbs] with n hn
    obtain ⟨j,hj⟩ := polar_form (η:=η) (β:=β) (ψ:=ψ) t x n hn
    rw [hj,hj,hj,hj,← Complex.add_re,← gibbs_add]
    have e (z : ℂ) : 2*z.re = ((2:ℂ)*z).re := by simp
    rw [e,e,← Complex.add_re,← gibbs_smul,← gibbs_smul,← gibbs_add]
    congr 2
    simp only [sub_eq_add_neg,Kpz.Lax.loc_add,← neg_one_smul ℂ r,Kpz.Lax.loc_smul,evo_add,evo_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,two_smul]
    module
  rw [momentSum_eq h₁,momentSum_eq h₂,momentSum_eq h₃,momentSum_eq h₄,← (s₁ t).tsum_add (s₂ t),← tsum_mul_left,← tsum_mul_left,← ((s₃ t).mul_left 2).tsum_add ((s₄ t).mul_left 2)]
  refine tsum_congr fun x => ?_
  linear_combination |(x:ℝ)|^(2:ℝ)*(key t x-key 0 x)

theorem momentSum_add (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) (hr : r ∈ neutral η β ψ) (t : ℝ) : momentSum η β ψ (q+r) t ≤ 2*momentSum η β ψ q t+2*momentSum η β ψ r t := by
  have h₁ := momentSum_parallelogram hψ hq hr t
  have h₂ := momentSum_nonneg hψ (Submodule.sub_mem _ hq hr) t
  linarith

theorem momentSum_smul (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) (a t : ℝ) : momentSum η β ψ (a•q) t = a^2*momentSum η β ψ q t := by
  obtain ⟨C,h,-⟩ := polar_limits hψ hq
  have h' (t : ℝ) (x : ℤ) : Tendsto (polarSpin η β ψ (a•q) t x) atTop (𝓝 (a^2*C t x)) := by
    refine ((h t x).const_mul (a^2)).congr' ?_
    filter_upwards [eventually_ge_atTop x.natAbs] with n hn
    obtain ⟨j,hj⟩ := polar_form (η:=η) (β:=β) (ψ:=ψ) t x n hn
    rw [hj,hj,← Complex.coe_smul,Kpz.Lax.loc_smul,Kpz.Lax.loc_smul,evo_smul,Matrix.smul_mul,Matrix.mul_smul,gibbs_smul,gibbs_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    ring
  rw [momentSum_eq h',momentSum_eq h,← tsum_mul_left]
  exact tsum_congr fun x => by ring

/-- Rotations of the sites that commute with the field and the interaction preserve the neutral charges. -/
theorem neutral_evo (hψ : Admissible η ψ) (hc : η.Conserves A) (hA : Aᴴ = A) (hAψ : Commute A ψ) (hq : q ∈ neutral η β ψ) (s : ℝ) : evo A s q ∈ neutral η β ψ := by
  refine ⟨?_,by rw [evo_conjTranspose hA,hq.2.1],by rw [trace_evo,hq.2.2.1],fun n x => ?_⟩
  · have h₁ : (∑ i : Fin 2, loc i A : Obs d 2) = loc 0 A+loc 1 A := Fin.sum_univ_two _
    have h₂ : Commute η.h (∑ i : Fin 2, loc i A) := by rw [h₁]; exact hc
    have h₃ := congrArg (evo (∑ i : Fin 2, loc i A) s) hq.1
    rw [evo_mul,evo_mul,evo_add,evo_total,evo_total,evo_of_commute h₂.symm] at h₃
    exact h₃
  · rw [← evo_total,gibbs_evo _ _ _ (hψ.total hc hAψ β n)]
    exact hq.2.2.2 n x

theorem momentSum_evo (hψ : Admissible η ψ) (hc : η.Conserves A) (hAψ : Commute A ψ) (hq : q ∈ neutral η β ψ) (s t : ℝ) : momentSum η β ψ (evo A s q) t = momentSum η β ψ q t := by
  obtain ⟨C,h,-⟩ := polar_limits hψ hq
  have h' (t : ℝ) (x : ℤ) : Tendsto (polarSpin η β ψ (evo A s q) t x) atTop (𝓝 (C t x)) := by
    refine (h t x).congr' ?_
    filter_upwards [eventually_ge_atTop x.natAbs] with n hn
    obtain ⟨j,hj⟩ := polar_form (η:=η) (β:=β) (ψ:=ψ) t x n hn
    let S := ∑ i : Fin (edges n+1), (loc i A : Obs d (edges n+1))
    have hS : Commute (chainH η n) S := η.HZ_comm_total hc 0 _
    have e : evo (chainH η n) t (evo S s (loc j q)) = evo S s (evo (chainH η n) t (loc j q)) := by
      have hcomm (a b : ℝ) : Commute (expI (chainH η n) a) (expI S b) := by
        unfold expI
        exact (((hS.smul_left Complex.I).smul_right Complex.I).smul_left a |>.smul_right b).exp_left.exp_right
      simp only [evo]
      calc _ = (expI (chainH η n) t*expI S s)*loc j q*(expI S (-s)*expI (chainH η n) (-t)) := by simp only [Matrix.mul_assoc]
        _ = (expI S s*expI (chainH η n) t)*loc j q*(expI (chainH η n) (-t)*expI S (-s)) := by rw [(hcomm t s).eq,(hcomm (-t) (-s)).eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hj,hj,← evo_total,← evo_total,e,← evo_mul,gibbs_evo _ _ _ (hψ.total hc hAψ β _)]
  rw [momentSum_eq h',momentSum_eq h]

/-- The charges whose second moments are bounded by the one of `q₀`, up to a ballistic term. -/
def dominated (hψ : Admissible η ψ) (β : ℝ) (q₀ : One d) : Submodule ℝ (One d) where
  carrier := {q | q ∈ neutral η β ψ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∫ t in (0:ℝ)..T, momentSum η β ψ q t ≤ C*(T^2+|∫ t in (0:ℝ)..T, momentSum η β ψ q₀ t|)}
  zero_mem' := ⟨Submodule.zero_mem _,0,le_rfl,fun T _ => by simp [momentSum_zero]⟩
  add_mem' := fun {q r} ⟨h₁,C,hC,h₂⟩ ⟨k₁,D,hD,k₂⟩ => ⟨Submodule.add_mem _ h₁ k₁,2*C+2*D,by positivity,fun T hT => by
    have i₁ := (momentSum_continuous hψ h₁).intervalIntegrable (μ:=MeasureTheory.volume) 0 T
    have i₂ := (momentSum_continuous hψ k₁).intervalIntegrable (μ:=MeasureTheory.volume) 0 T
    have h := intervalIntegral.integral_mono_on (by linarith) ((momentSum_continuous hψ (Submodule.add_mem _ h₁ k₁)).intervalIntegrable (μ:=MeasureTheory.volume) 0 T) ((i₁.const_mul 2).add (i₂.const_mul 2)) fun t _ => momentSum_add hψ h₁ k₁ t
    rw [intervalIntegral.integral_add (i₁.const_mul 2) (i₂.const_mul 2),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    linarith [h₂ T hT,k₂ T hT]⟩
  smul_mem' := fun a q ⟨h₁,C,hC,h₂⟩ => ⟨Submodule.smul_mem _ a h₁,a^2*C,by positivity,fun T hT => by
    simp only [momentSum_smul hψ h₁,intervalIntegral.integral_const_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₂ T hT) (sq_nonneg a)⟩

theorem dominated_self (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) : q ∈ dominated hψ β q :=
  ⟨hq,1,zero_le_one,fun T _ => by rw [one_mul]; exact (le_abs_self _).trans (le_add_of_nonneg_left (sq_nonneg T))⟩

/-- The space is closed under commutators with the generators of the symmetries of the state. -/
theorem dominated_commutator (hψ : Admissible η ψ) {q₀ : One d} (hc : η.Conserves A) (hA : Aᴴ = A) (hAψ : Commute A ψ) (hq : q ∈ dominated hψ β q₀) : Complex.I•(A*q-q*A) ∈ dominated hψ β q₀ := by
  have h₁ (s : ℝ) : evo A s q ∈ dominated hψ β q₀ := by
    obtain ⟨h,C,hC,h'⟩ := hq
    exact ⟨neutral_evo hψ hc hA hAψ h s,C,hC,fun T hT => by simp only [momentSum_evo hψ hc hAψ h]; exact h' T hT⟩
  have h₂ := hasDerivAt_evo (H:=A) q 0
  rw [evo_zero_time] at h₂
  have h₃ : IsClosed (dominated hψ β q₀ : Set (One d)) := Submodule.closed_of_finiteDimensional _
  refine h₃.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp h₂) (Eventually.of_forall fun s => ?_)
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h₁ s) (h₁ 0))

/-- A charge that spreads at most diffusively is dominated by every other charge. -/
theorem AtMostDiffusive.dominated (hψ : Admissible η ψ) {q₀ : One d} (hq : q ∈ neutral η β ψ) (h : AtMostDiffusive η β ψ q) : q ∈ dominated hψ β q₀ := by
  obtain ⟨_,_,_,hn,_,C,_,h₁,_⟩ := h
  let A := polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn
  have hχ := A.correlation.χ_pos
  have hC : 0 ≤ C := (A.spectrum.symm.diffusivity_nonneg one_pos).trans (h₁ 1 le_rfl)
  refine ⟨hq,A.correlation.χ*(8*C),by positivity,fun T hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  simp only [(momentSum_variance hψ hq hn).2,intervalIntegral.integral_const_mul]
  have h₂ := (A.spectrum.symm.variance_diffusivity hT₀).trans (mul_le_mul_of_nonneg_left (h₁ T hT) (by positivity))
  calc _ ≤ A.correlation.χ*(8*T^2*C) := mul_le_mul_of_nonneg_left h₂ hχ.le
    _ = A.correlation.χ*(8*C)*T^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

/-- Dominated charges have comparable current responses. -/
theorem comparable_dominated {ι : Type} [Fintype ι] {D : ι → One d} (hψ : Admissible η ψ) (hq : q ∈ neutral η β ψ) (h : ∀ i, D i ∈ dominated hψ β q) : Comparable η β ψ D q := by
  classical
  by_cases hn₀ : q = 0
  · exact ⟨0,fun _ i _ _ _ _ _ hn' => (hn' hn₀).elim⟩
  obtain ⟨c,hc,hlow⟩ := variance_lower
  let B := polarCharge η β hψ.conserved hψ.herm q hq.1 hq.2.2.1 hn₀
  have hB := B.correlation.χ_pos
  have key (i : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (hc : η.Conserves (D i)) (ht : trace (D i) = 0) (hn : D i ≠ 0), ∀ T : ℝ, 1 ≤ T →
      (polarCharge η β hψ.conserved hψ.herm (D i) hc ht hn).spectrum.symm.diffusivity T ≤ C*(1+B.spectrum.symm.diffusivity T) := by
    by_cases hn : D i = 0
    · exact ⟨0,le_rfl,fun _ _ hn' => (hn' hn).elim⟩
    obtain ⟨hi,C,hC,hdom⟩ := h i
    let A := polarCharge η β hψ.conserved hψ.herm (D i) hi.1 hi.2.2.1 hn
    have hA := A.correlation.χ_pos
    refine ⟨C*(1+8*B.correlation.χ)/(c*A.correlation.χ),by positivity,fun _ _ _ T hT => ?_⟩
    have hT₀ : 0 < T := by linarith
    have h₁ := hdom T hT
    simp only [(momentSum_variance hψ hi hn).2,(momentSum_variance hψ hq hn₀).2,intervalIntegral.integral_const_mul] at h₁
    have h₂ := hlow A.spectrum.symm T hT₀
    have h₃ := B.spectrum.symm.variance_diffusivity hT₀
    have h₄ : 0 ≤ ∫ t in (0:ℝ)..T, B.spectrum.symm.variance 0 t := intervalIntegral.integral_nonneg hT₀.le fun t _ => B.spectrum.symm.variance_nonneg 0 t
    have h₅ := B.spectrum.symm.diffusivity_nonneg hT₀
    rw [abs_of_nonneg (mul_nonneg hB.le h₄)] at h₁
    change A.spectrum.symm.diffusivity T ≤ _
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
    calc _ = A.correlation.χ*(c*T^2*A.spectrum.symm.diffusivity T) := by ring
      _ ≤ A.correlation.χ*∫ t in (0:ℝ)..T, A.spectrum.symm.variance 0 t := mul_le_mul_of_nonneg_left h₂ hA.le
      _ ≤ C*(T^2+B.correlation.χ*(8*T^2*B.spectrum.symm.diffusivity T)) := h₁.trans (by gcongr)
      _ = T^2*(C*(1+8*B.correlation.χ*B.spectrum.symm.diffusivity T)) := by ring
      _ ≤ T^2*(C*((1+8*B.correlation.χ)*(1+B.spectrum.symm.diffusivity T))) := by
        gcongr
        nlinarith [mul_nonneg hB.le h₅]
      _ = _ := by ring
  choose C hC hkey using key
  refine ⟨∑ i, C i,fun hψ' i hci hti hni hc' ht' hn' T hT => (hkey i hci hti hni T hT).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => hC j) (mem_univ i)) (by linarith [B.spectrum.symm.diffusivity_nonneg (show 0 < T by linarith)])

end Kpz.ThermalOrder
