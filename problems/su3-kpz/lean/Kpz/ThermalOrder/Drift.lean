import Kpz.ThermalState.RealCone
import Kpz.ThermalTransport.Integrated
import Kpz.ThermalOrder.Blocks

/-!
# Time integrals of evolved operators

The time integral of an evolved operator satisfies a linear differential equation. For a product of two operators there is a formula of integration by parts, and for a local operator the integral is local
up to an exponentially small error.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Setting Kpz.Singlet Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι] (H X : Matrix ι ι ℂ) (β : ℝ) {H₀ : Matrix ι ι ℂ}

/-- The time integral of an evolved operator. -/
def drift (t : ℝ) : Matrix ι ι ℂ := ∫ s in (0:ℝ)..t, evo H s X

theorem evo_continuous : Continuous fun s => evo H s X := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_evo H X s).continuousAt

theorem drift_zero : drift H X 0 = 0 := intervalIntegral.integral_same

/-- A linear map of matrices as a continuous real linear map. -/
def realMap {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [ContinuousSMul ℝ E] (L : Matrix ι ι ℂ →ₗ[ℂ] E) :
    Matrix ι ι ℂ →L[ℝ] E := (L.restrictScalars ℝ).toContinuousLinearMap

theorem drift_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (L : Matrix ι ι ℂ →ₗ[ℂ] E) (t : ℝ) : L (drift H X t) = ∫ s in (0:ℝ)..t, L (evo H s X) :=
  ((realMap L).intervalIntegral_comp_comm ((evo_continuous H X).intervalIntegrable 0 t (μ:=MeasureTheory.volume))).symm

theorem evo_combination {J : Type*} (s : Finset J) (c : J → ℂ) (f : J → Matrix ι ι ℂ) (r : ℝ) : evo H r (∑ j ∈ s, c j•f j) = ∑ j ∈ s, c j•evo H r (f j) := by
  simp only [evo,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem drift_sum {J : Type*} (s : Finset J) (c : J → ℂ) (f : J → Matrix ι ι ℂ) (t : ℝ) : drift H (∑ j ∈ s, c j•f j) t = ∑ j ∈ s, c j•drift H (f j) t := by
  simp only [drift,evo_combination]
  rw [intervalIntegral.integral_finsetSum (f:=fun j r => c j•evo H r (f j)) fun j _ => ((evo_continuous H (f j)).const_smul (c j)).intervalIntegrable 0 t]
  exact sum_congr rfl fun j _ => intervalIntegral.integral_smul _ _

theorem drift_sub (Y : Matrix ι ι ℂ) (t : ℝ) : drift H (X-Y) t = drift H X t-drift H Y t := by
  simp only [drift,evo_sub]
  exact intervalIntegral.integral_sub ((evo_continuous H X).intervalIntegrable 0 t) ((evo_continuous H Y).intervalIntegrable 0 t)

theorem drift_flow (t : ℝ) : spinDeriv H (drift H X t) = evo H t X-X := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := Complex.I•(LinearMap.mulLeft ℂ H-LinearMap.mulRight ℂ H)
  change L (drift H X t) = _
  rw [drift_map]
  have h₂ (s : ℝ) : HasDerivAt (fun r => evo H r X) (L (evo H s X)) s := by
    convert hasDerivAt_evo H X s using 1
    exact (evo_commutator H s X).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h₂ s) (((realMap L).continuous.comp (evo_continuous H X)).intervalIntegrable 0 t),evo_zero_time]

theorem drift_deriv' (t : ℝ) : HasDerivAt (drift H X) (evo H t X) t :=
  intervalIntegral.integral_hasDerivAt_right ((evo_continuous H X).intervalIntegrable 0 t) ((evo_continuous H X).stronglyMeasurableAtFilter _ _) (evo_continuous H X).continuousAt

theorem drift_deriv (t : ℝ) : HasDerivAt (drift H X) (spinDeriv H (drift H X t)+X) t := by
  rw [drift_flow,sub_add_cancel]
  exact drift_deriv' H X t

theorem drift_continuous : Continuous (drift H X) := continuous_iff_continuousAt.mpr fun s => (drift_deriv' H X s).continuousAt

theorem drift_mean [Nonempty ι] (hc : Commute H H₀) (hX : gibbs H β X = 0) (t : ℝ) : gibbs H β (drift H₀ X t) = 0 := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun V => gibbs H β V
      map_add' := fun V W => gibbs_add H V W β
      map_smul' := fun z V => by rw [gibbs_smul]; rfl }
  change L (drift H₀ X t) = 0
  rw [drift_map]
  have h₂ (s : ℝ) : L (evo H₀ s X) = 0 := (gibbs_evo H₀ X β hc s).trans hX
  simp only [h₂,intervalIntegral.integral_zero]

/-- Integration by parts in the time integral of an evolved product. -/
theorem drift_mul (Y : Matrix ι ι ℂ) (t : ℝ) : drift H (X*Y) t = drift H X t*evo H t Y-∫ s in (0:ℝ)..t, drift H X s*evo H s (spinDeriv H Y) := by
  have h₁ (s : ℝ) : HasDerivAt (fun s => drift H X s*evo H s Y) (evo H s (X*Y)+drift H X s*evo H s (spinDeriv H Y)) s := by
    rw [evo_mul]
    exact (drift_deriv' H X s).mul (hasDerivAt_evo H Y s)
  have c₁ : Continuous fun s => evo H s (X*Y) := evo_continuous H _
  have c₂ : Continuous fun s => drift H X s*evo H s (spinDeriv H Y) := (drift_continuous H X).mul (evo_continuous H _)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h₁ s) ((c₁.add c₂).intervalIntegrable 0 t)
  rw [drift_zero,Matrix.zero_mul,sub_zero,intervalIntegral.integral_add (c₁.intervalIntegrable 0 t) (c₂.intervalIntegrable 0 t)] at h₂
  exact eq_sub_of_add_eq h₂

theorem drift_norm (hH : Hᴴ = H) {t : ℝ} (ht : 0 ≤ t) : ‖drift H X t‖ ≤ ‖X‖*t := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (f:=fun s => evo H s X) (C:=‖X‖) fun s _ => (opnorm_evo hH s X).le
  rwa [sub_zero,abs_of_nonneg ht] at this

/-- The time integrals of two nearby evolutions are close. -/
theorem drift_near {K : Matrix ι ι ℂ} {t e : ℝ} (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → s ≤ t → ‖evo H s X-evo K s X‖ ≤ e) : ‖drift H X t-drift K X t‖ ≤ e*t := by
  rw [drift,drift,← intervalIntegral.integral_sub ((evo_continuous H X).intervalIntegrable 0 t) ((evo_continuous K X).intervalIntegrable 0 t)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (f:=fun s => evo H s X-evo K s X) (C:=e) fun s hs => by
    rw [Set.uIoc_of_le ht] at hs
    exact h s hs.1.le hs.2
  rwa [sub_zero,abs_of_nonneg ht] at this

theorem deviation_evo (hS : Stationary H₀ H) (t : ℝ) : deviation H β (evo H₀ t X) = deviation H β X := by
  rw [deviation,deviation,covariance_evo H₀ X X β hS.energy hS.commute]

/-- The size of an integral. -/
theorem deviation_integral [Nonempty ι] (hH : Hᴴ = H) {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f) {t c : ℝ} (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → s ≤ t → deviation H β (f s) ≤ c) : deviation H β (∫ s in (0:ℝ)..t, f s) ≤ c*t := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
    { toFun := fun V => Weighted.rep H β (centered H β V)
      map_add' := fun V W => by
        rw [← map_add]
        refine congrArg _ ?_
        simp only [centered,gibbs_add,add_smul]
        abel
      map_smul' := fun z V => by
        rw [RingHom.id_apply,← map_smul]
        refine congrArg _ ?_
        simp only [centered,gibbs_smul,smul_sub,smul_smul] }
  have hz := Real.sqrt_pos.mpr (partition_pos H β hH)
  have e (V : Matrix ι ι ℂ) : deviation H β V = ‖realMap L V‖/√(partition H β).re := deviation_eq _ _ _ hH
  rw [e,← (realMap L).intervalIntegral_comp_comm (hf.intervalIntegrable 0 t (μ:=MeasureTheory.volume)),div_le_iff₀ hz]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (f:=fun s => realMap L (f s)) (C:=c*√(partition H β).re) fun s hs => by
    rw [Set.uIoc_of_le ht] at hs
    have := h s hs.1.le hs.2
    rwa [e,div_le_iff₀ hz] at this
  rw [sub_zero,abs_of_nonneg ht] at this
  linarith

/-- The average over the length of a time interval of the time integrals of an operator, with the opposite sign. -/
def relaxed (t : ℝ) : Matrix ι ι ℂ := -((t⁻¹:ℝ):ℂ)•∫ s in (0:ℝ)..t, drift H X s

/-- The derivative of this average is the operator minus its time average. -/
theorem relaxed_flow {t : ℝ} (ht : 0 < t) : spinDeriv H (relaxed H X t)-X = -((t⁻¹:ℝ):ℂ)•drift H X t := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := Complex.I•(LinearMap.mulLeft ℂ H-LinearMap.mulRight ℂ H)
  change L (relaxed H X t)-X = _
  have h₁ : L (∫ s in (0:ℝ)..t, drift H X s) = ∫ s in (0:ℝ)..t, (evo H s X-X) := by
    refine ((realMap L).intervalIntegral_comp_comm ((drift_continuous H X).intervalIntegrable 0 t (μ:=MeasureTheory.volume))).symm.trans ?_
    exact intervalIntegral.integral_congr fun s _ => drift_flow H X s
  rw [relaxed,map_smul,h₁,intervalIntegral.integral_sub ((evo_continuous H X).intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t),intervalIntegral.integral_const,sub_zero,smul_sub]
  change _•drift H X t-_-X = _
  have h₂ : -((t⁻¹:ℝ):ℂ)•(t•X) = -X := by
    rw [← Complex.coe_smul t X,smul_smul,← Complex.ofReal_neg,← Complex.ofReal_mul,neg_mul,inv_mul_cancel₀ ht.ne',Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
  rw [h₂,sub_neg_eq_add,add_sub_cancel_right]

theorem deviation_drift [Nonempty ι] (hS : Stationary H₀ H) {t : ℝ} (ht : 0 ≤ t) : deviation H β (drift H₀ X t) ≤ deviation H β X*t :=
  deviation_integral H β hS.state (evo_continuous H₀ X) ht fun s _ _ => (deviation_evo H X β hS s).le

theorem relaxed_norm {t : ℝ} (ht : 0 < t) : ‖(-((t⁻¹:ℝ):ℂ))‖ = t⁻¹ := by
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

/-- The correlation of the average with another operator. -/
theorem relaxed_pair (Y : Matrix ι ι ℂ) {t c : ℝ} (ht : 0 < t) (h : ∀ s, 0 ≤ s → s ≤ t → ‖gibbs H β (Y*evo H₀ s X)‖ ≤ c) : ‖gibbs H β (Y*relaxed H₀ X t)‖ ≤ c*t := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun V => gibbs H β (Y*V)
      map_add' := fun V W => by rw [Matrix.mul_add,gibbs_add]
      map_smul' := fun z V => by rw [Matrix.mul_smul,gibbs_smul]; rfl }
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0 le_rfl ht.le)
  have k (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ t) : ‖L (drift H₀ X s)‖ ≤ c*t := by
    rw [drift_map]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (f:=fun r => L (evo H₀ r X)) (C:=c) fun r hr => by
      rw [Set.uIoc_of_le hs] at hr
      exact h r hr.1.le (hr.2.trans hs')
    rw [sub_zero,abs_of_nonneg hs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs' hc)
  change ‖L (relaxed H₀ X t)‖ ≤ _
  rw [relaxed,map_smul,norm_smul,relaxed_norm ht,inv_mul_le_iff₀ ht]
  have e : L (∫ s in (0:ℝ)..t, drift H₀ X s) = ∫ s in (0:ℝ)..t, L (drift H₀ X s) := ((realMap L).intervalIntegral_comp_comm ((drift_continuous H₀ X).intervalIntegrable 0 t (μ:=MeasureTheory.volume))).symm
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (f:=fun r => L (drift H₀ X r)) (C:=c*t) fun r hr => by
    rw [Set.uIoc_of_le ht.le] at hr
    exact k r hr.1.le hr.2
  rw [sub_zero,abs_of_nonneg ht.le] at this
  linarith

end Finite

section Local
variable {d n : ℕ} [NeZero d]

omit [NeZero d] in
theorem Avoid.integral {P : Fin n → Prop} {f : ℝ → Obs d n} (hf : Continuous f) (h : ∀ s, Avoid P (f s)) (t : ℝ) : Avoid P (∫ s in (0:ℝ)..t, f s) := by
  intro i hi a b
  let E := (siteMU i).E a b
  let L : Obs d n →ₗ[ℂ] Obs d n := LinearMap.mulRight ℂ E-LinearMap.mulLeft ℂ E
  have h₁ : L (∫ s in (0:ℝ)..t, f s) = ∫ s in (0:ℝ)..t, L (f s) := ((realMap L).intervalIntegral_comp_comm (hf.intervalIntegrable 0 t (μ:=MeasureTheory.volume))).symm
  have h₂ (s : ℝ) : L (f s) = 0 := sub_eq_zero.mpr (h s i hi a b)
  simp only [h₂,intervalIntegral.integral_zero] at h₁
  exact sub_eq_zero.mp h₁

/-- The evolution of a local operator agrees with an evolution that does not leave a larger neighbourhood, up to an exponentially small error. -/
theorem local_motion (η : Bond d) : ∃ k : ℝ, 0 < k ∧ ∀ (n l r : ℕ) (x : ℤ) (X : Obs d (n+1)), Near l x X → (X ≠ 0 → 0 ≤ x ∧ x ≤ n) → ∃ K : Obs d (n+1), Kᴴ = K ∧ ∀ t : ℝ, 0 ≤ t → Near ((l+r:ℕ):ℝ) x (evo K t X) ∧
    ‖evo (η.HZ 0 (n+1)) t X-evo K t X‖ ≤ ‖X‖*(1/2:ℝ)^r*Real.exp (k*t) := by
  let K₀ := 4*‖η.h‖+1
  have hK : 0 < K₀ := by positivity
  refine ⟨2*K₀,by positivity,fun n l r x X hX hx => ?_⟩
  by_cases h₀ : X = 0
  · refine ⟨0,conjTranspose_zero,fun t _ => ?_⟩
    rw [h₀,evo_zero_arg,evo_zero_arg,sub_zero,norm_zero]
    exact ⟨Avoid.zero,by positivity⟩
  obtain ⟨h₁,h₂⟩ := hx h₀
  let i : Fin (n+1) := ⟨x.toNat,by omega⟩
  have hi : ((i.val:ℕ):ℤ) = x := by simp only [i]; omega
  have near (m : ℕ) (Y : Obs d (n+1)) : Near (m:ℝ) x Y ↔ SupportedAt i m Y := by
    have e (j : Fin (n+1)) : (m:ℝ) < |((j.val:ℕ):ℝ)-(x:ℝ)| ↔ m < (offset i j).natAbs := by
      have e₁ : |((j.val:ℕ):ℝ)-(x:ℝ)| = (((offset i j).natAbs:ℕ):ℝ) := by
        rw [Nat.cast_natAbs,Int.cast_abs,← hi]
        simp only [offset]
        push_cast
        ring_nf
      rw [e₁]
      exact Nat.cast_lt
    exact ⟨fun h => Avoid.mono h fun j hj => (e j).mpr hj,fun h => Avoid.mono h fun j hj => (e j).mp hj⟩
  have hs := (near l X).mp hX
  have hf₀ : bondEnergy η (univ : Finset (Fin n)) = η.HZ 0 (n+1) := by rw [Kpz.Yangian.HZ_bonds,bondEnergy]
  refine ⟨nearH η i (l+r),bondEnergy_herm η _,fun t ht => ⟨(near (l+r) _).mpr (hs.evolved η (by omega) t),?_⟩⟩
  by_cases hr : l+r ≤ n
  · have := hs.truncate hK (show 4*‖η.h‖ ≤ K₀ by simp only [K₀]; linarith) hr ht
    rwa [hf₀] at this
  · have hf : ballBonds i (l+r) = univ := by
      ext j
      simp only [mem_ballBonds,mem_univ,iff_true]
      omega
    rw [nearH,hf,hf₀,sub_self,norm_zero]
    positivity

end Local

end Kpz.ThermalOrder
