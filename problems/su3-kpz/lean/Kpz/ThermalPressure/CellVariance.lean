import Kpz.ThermalPressure.VarianceBound
import Kpz.ThermalPressure.FlowMotion
import Kpz.ThermalPressure.SiteMoment
import Kpz.ThermalCorrected.PhysicalPowers
import Kpz.ThermalRegister.CellTrace

/-!
# The variance of the integrated current for every flow

At a fundamental site the variance of the integrated current at a fixed
momentum is at most `t + (|J| t)^{4/3}`, up to logarithms, uniformly over the
momentum. Here `J` is the time factor. The bound does not assume that `J` is
different from zero.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

section Scale
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H}

/-- The spectra of a multiple of a charge are those of the charge. -/
lemma Charge.variance_smul (A B : Charge E) {r : ℝ} (hr : r ≠ 0) (hq : B.q = (r:ℂ) • A.q)
    (hj : B.j = (r:ℂ) • A.j) (k t : ℝ) : B.spectrum.variance k t = A.spectrum.variance k t := by
  have h (x : ℤ) (s : ℝ) (e : H) : ⟪(r:ℂ) • e,E.T x (E.U s ((r:ℂ) • e))⟫_ℂ =
      ((r^2:ℝ):ℂ)*⟪e,E.T x (E.U s e)⟫_ℂ := by
    rw [map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    push_cast; ring
  have h₁ (s : ℝ) : (E.phi B.j B.j k s).re = r^2*(E.phi A.j A.j k s).re := by
    unfold Equilibrium.phi
    simp only [hj,h,mul_left_comm]
    rw [tsum_mul_left,Complex.re_ofReal_mul]
  have h₂ : B.correlation.χ = r^2*A.correlation.χ := by
    rw [B.susceptibility,A.susceptibility,← tsum_mul_left]
    refine tsum_congr fun x => ?_
    have h₃ := h x 0 A.q
    simp only [E.time_zero] at h₃
    rw [hq,h₃,Complex.re_ofReal_mul]
  rw [B.variance_phi,A.variance_phi,h₂]
  simp only [h₁]
  rw [show (fun s => 2*(t-s)*(r^2*(E.phi A.j A.j k s).re)) =
    fun s => r^2*(2*(t-s)*(E.phi A.j A.j k s).re) by funext s; ring,
    intervalIntegral.integral_const_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr)

end Scale

/-- The current of a charge at finite temperature has a finite first moment that grows at most as
the square of the time. -/
theorem GibbsLimit.charge_tempered {d : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β : ℝ}
    (g : GibbsLimit (openBond hh) β) {q : One d} (hq : qᴴ = q) (hc : (openBond hh).Conserves q)
    (hp : 0 < g.susceptibility q) :
    ∃ C : ℝ, 0 ≤ C ∧ g.equilibrium.Tempered (g.charge q hc hp).j C 2 := by
  obtain ⟨D⟩ := Comparison.exists_comparison hh β
  obtain ⟨C,hC,h⟩ := D.tempered g (FiniteRow.density (openBond hh) q)
    (FiniteRow.density_star _ hq)
  refine ⟨C,hC,?_⟩
  have hj : spinCurrent (openBond hh) q = bondDensity (FiniteRow.density (openBond hh) q) := by
    apply Subtype.ext
    change emb 0 2 ((openBond hh).jcur2 q) = emb 0 2 (toCfg _)
    rw [FiniteRow.density_eq]
  change g.equilibrium.Tempered (g.form.embed (spinCurrent (openBond hh) q)) C 2
  rw [hj]
  exact h

lemma spinCurrent_smul {d : ℕ} [NeZero d] (η : Bond d) (r : ℂ) (q : One d) :
    spinCurrent η (r • q) = r • spinCurrent η q := by
  apply Subtype.ext
  change emb 0 2 (η.jcur2 (r • q)) = r • emb 0 2 (η.jcur2 q)
  rw [← emb_smul]
  congr 1
  unfold Bond.jcur2
  have h : loc (1 : Fin 2) (r • q) = r • loc 1 q := by
    ext σ τ
    simp only [loc,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  rw [h,mul_smul_comm,smul_mul_assoc,← smul_sub,smul_comm]

end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Kernel
open Joint

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {c : Flows} (hc : Periodic.width c + 1 ≤ m)

/-- The charge of a cell of sites. -/
abbrev cellCharges (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0) :=
  (chain hS D).totalCharge hc v β (site_act hS D hv)

section Motion
variable {hS D hc} {κ : Flows}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}

/-- **The variance of the integrated current under the dynamics of a flow `κ`**, in the Gibbs
state of a flow `c`. The scale `M` satisfies `t ≤ M⁴` and `|J| t ≤ M³`, where `J` is the leading
coefficient of the weight that resolves the frequency of `κ`. -/
theorem motion_variance (hF : Canonical hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ) (B : Charge Y.E)
    (hB : B.q = cellCharge hS D hc g v) {C : ℝ} (hC : 0 ≤ C) (htemp : Y.E.Tempered B.j C 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k M t : ℝ, |k| ≤ Real.pi → 4 ≤ M → Fusion.width site ≤ M → 0 ≤ t → t ≤ M^4 →
      |ϑ.J| *t ≤ M^3 → B.spectrum.variance k t ≤ K*(M^4*(1+Real.log M)^14) := by
  obtain ⟨Ω,_,_,_,ρ,A,A₂,hspace,-⟩ := Y.realize hv
  let : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  have hint (k₀ ℓ : ℝ) : A₂.interval k₀ ℓ = A.interval k₀ ℓ := by
    unfold Model.interval Model.angle; rw [hspace]
  obtain ⟨Dt⟩ := transform_exists ρ he
  obtain ⟨ω,-,hω⟩ := A₂.frequency Dt (Y.core _)
  obtain ⟨K,hK,h⟩ := interval_energy (ρ := ρ) hF hT hκ ϑ X hv hR he 16 32
  have hsize : ‖(ϑ.J : ℂ)‖ = |ϑ.J| := by rw [Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨χ,hχ⟩ : ∃ χ, χ = B.correlation.χ := ⟨_,rfl⟩
  have hχ₀ : 0 < χ := by rw [hχ]; exact B.correlation.χ_pos
  refine ⟨96*C/χ+12*Real.pi^3*K/χ,by positivity,fun k M t hk hM hwidth ht htM hJ => ?_⟩
  have hM₀ : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hℓ₁ : (1/M^16) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (hM.trans (le_self_pow₀ (by linarith) (by norm_num)))
  have h₁ := variance_interval B A₂ hC htemp
    (K := K) (Y := M^4*(1+Real.log M)^14) (Z := 1/M^32) (t := t) (ℓ := 1/M^16) (k := k)
    ht hk (by positivity) hℓ₁ hK.le (by positivity) (by positivity) (fun k₀ => by
      have h₂ := h A Dt (N := M) (k₀ := k₀) (ℓ := 1/M^16) (M := M) (t := t)
        (by rw [one_div,inv_mul_cancel₀ (by positivity)]) (by linarith) hM hwidth le_rfl ht htM
        (by rw [hsize]; exact hJ) ω (Y.isFrequency A₂ Dt hω) (A₂.time t)
        (fun w => (A₂.time_norm t w).le) (hω t)
      rw [mul_assoc (chordSup k₀ (1/M^16)^2)] at h₂
      rw [hint,hB]
      exact h₂)
  rw [← hχ] at h₁
  refine h₁.trans ?_
  have hY : 1 ≤ M^4*(1+Real.log M)^14 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have h₂ : 1/M^16*(1+t)^(2+2) ≤ 16 := by
    have h₃ : 1+t ≤ 2*M^4 := by
      have : 1 ≤ M^4 := one_le_pow₀ (by linarith)
      linarith
    have h₄ : (1+t)^(2+2) ≤ (2*M^4)^4 := pow_le_pow_left₀ (by linarith) h₃ 4
    rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    exact h₄.trans (le_of_eq (by ring))
  have h₃ : 1/M^32/(1/M^16)^2 = 1 := by field_simp
  rw [h₃]
  obtain ⟨Y',hY'⟩ : ∃ Y, Y = M^4*(1+Real.log M)^14 := ⟨_,rfl⟩
  rw [← hY'] at hY ⊢
  calc _ = 6*C/χ*(1/M^16*(1+t)^(2+2)) + 6*Real.pi^3*K/χ*(Y'+1) := by ring
    _ ≤ 6*C/χ*(16*Y') + 6*Real.pi^3*K/χ*(2*Y') :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = _ := by ring

end Motion

variable {β : ℝ}

/-- The charge of a cell is linear in the direction of the spin. -/
lemma cellVector_smul
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) β)
    (r : ℝ) (v : Fin n → ℝ) :
    g.form.embed (spinDensity (cellSpin
      ((spin hS D).act (r • v)) m)) =
    (r:ℂ) • g.form.embed (spinDensity (cellSpin
      ((spin hS D).act v) m)) := by
  rw [Origin.cell_siteVector,Origin.cell_siteVector,map_sum,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => siteSpin_smul hS D hc g r v _

/-- The variance for a charge whose sum over a cell is a unit vector. -/
lemma unit_variance (hb : Periodic.width (β • c) + 1 ≤ m) {v : Fin n → ℝ} (hv : v ≠ 0)
    (he : ‖cellCharge hS D hb (gibbsState _
      ((chain hS D).cellLimit hc β) hb) v‖ = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k M t : ℝ, |k| ≤ Real.pi → 4 ≤ M → Fusion.width site ≤ M → 0 ≤ t → t ≤ M^4 →
      |flowTime hS D c β| *t ≤ M^3 →
      (cellCharges hS D hc β hv).spectrum.variance k t ≤ K*(M^4*(1+Real.log M)^14) := by
  obtain ⟨F,T,hF,hE,hT,hR⟩ :=
    exterior_data hS D
  obtain ⟨X⟩ := rows_exist hS D
    (registers F) hb (gibbsState _
      ((chain hS D).cellLimit hc β) hb) hv
  obtain ⟨C,hC,htemp⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ((chain hS D).cellLimit hc β).equilibrium.Tempered
        (cellCharges hS D hc β hv).j C 2 :=
    GibbsLimit.charge_tempered _ (cellSpin_star (LaxFamily.Rep.act_herm _ v)) _ _
  obtain ⟨K,hK,h⟩ := motion_variance hF hT hc
    (gibbsWeight hF hT hc β hb) X hv (hR v)
    he (gibbsMotion X hv)
    (GibbsLimit.absorbedCharge _ (energy_multiple _ hc hb) (cellCharges hS D hc β hv))
    (GibbsLimit.absorbedCharge_q _ (energy_multiple _ hc hb) _ rfl) hC
    (GibbsLimit.absorbedCharge_tempered _ (energy_multiple _ hc hb) _ htemp)
  refine ⟨K,hK,fun k M t hk hM hwidth ht htM hJ => ?_⟩
  have h₁ := h k M t hk hM hwidth ht htM
    ((le_of_eq (congrArg (fun x => |x| *t) (flowTime_factor hS D hc β))).trans hJ)
  exact (GibbsLimit.absorbedCharge_variance _ (energy_multiple _ hc hb) _ k t).symm.trans_le h₁

/-- **The variance of the integrated current of a cell** for the dynamics of a flow in its Gibbs
state at an arbitrary inverse temperature. The scale `M` satisfies `t ≤ M⁴` and `|J| t ≤ M³`,
where `J` is the time factor. -/
theorem cell_variance {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ k M t : ℝ, 4 ≤ M → 0 ≤ t → t ≤ M^4 → |flowTime hS D c β| *t ≤ M^3 →
      (cellCharges hS D hc β hv).spectrum.variance k t ≤ K*(M^4*(1+Real.log M)^14) := by
  have hb : Periodic.width (β • c) + 1 ≤ m := (Nat.succ_le_succ (smul_width c β)).trans hc
  obtain ⟨r,w,hr₀,hw₀,hvw,hw₁⟩ := unit_direction hS D hb (gibbsState _
    ((chain hS D).cellLimit hc β) hb) hv
  have hw : w = r⁻¹ • v := by rw [hvw,smul_smul,inv_mul_cancel₀ hr₀.ne',one_smul]
  obtain ⟨K,hK,h⟩ := unit_variance hS D hc hb hw₀ hw₁
  obtain ⟨s,hs⟩ : ∃ s, s = Fusion.width site := ⟨_,rfl⟩
  have hs₁ : 1 ≤ s := by
    rw [hs,Fusion.width]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs₁
  refine ⟨K*(s^4*(1+Real.log s)^14),by positivity,fun k M t hM ht htM hJ => ?_⟩
  have hvar : (cellCharges hS D hc β hw₀).spectrum.variance k t =
      (cellCharges hS D hc β hv).spectrum.variance k t := by
    have hcs : cellSpin ((spin hS D).act w) m =
        ((r⁻¹:ℝ):ℂ) • cellSpin ((spin hS D).act v) m := by
      rw [hw,LaxFamily.Rep.act_smul]
      exact Kpz.ThermalRegister.Response.Cell.spin_smul _ _ _
    refine Charge.variance_smul _ _ (inv_ne_zero hr₀.ne') ?_ ?_ k t
    · have h₁ := cellVector_smul hS D hc
        ((chain hS D).cellLimit hc β) r⁻¹ v
      rw [← hw] at h₁
      exact h₁
    · refine Eq.trans ?_ (map_smul _ _ _)
      rw [← spinCurrent_smul,← hcs]
      rfl
  obtain ⟨j,hj⟩ := exists_shift k
  rw [← hvar,← variance_periodic _ t k j]
  have hM₀ : 0 < M := by linarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hMs : M ≤ s*M := le_mul_of_one_le_left hM₀.le hs₁
  refine (h _ (s*M) t hj (hM.trans hMs) (by rw [← hs]; nlinarith) ht
    (htM.trans (pow_le_pow_left₀ hM₀.le hMs 4)) (hJ.trans (pow_le_pow_left₀ hM₀.le hMs 3))).trans ?_
  have hl : 1+Real.log (s*M) ≤ (1+Real.log s)*(1+Real.log M) := by
    rw [Real.log_mul (by positivity) hM₀.ne']
    nlinarith [mul_nonneg hls hlM]
  have hl₀ : 0 ≤ 1+Real.log (s*M) := by
    have := Real.log_nonneg (by linarith : 1 ≤ s*M)
    linarith
  calc K*((s*M)^4*(1+Real.log (s*M))^14)
      ≤ K*((s*M)^4*((1+Real.log s)*(1+Real.log M))^14) := by gcongr
    _ = _ := by ring

end Kpz.ThermalPressure.Kernel
