import Kpz.ThermalCells.RingLower
import Kpz.ThermalTransport.TestPacket
import Kpz.ThermalTransport.MomentLower
import Kpz.ThermalFlow.MeasuredTransfer

/-!
# A lower bound for the spatial moments of every flow

The overlap of the spin and its current with the next charge forces the
integrated current of a slowly varying packet to be at least diffusive, up to
logarithms, if it is at most diffusive at every momentum. The spatial moments of the order
`ℓ < 2` are then at least `t^{ℓ/2}`, up to a power of the logarithm.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Rows.Finite Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.Transport Kpz.ThermalTransport.Equilibrium
open scoped Topology InnerProductSpace Kronecker

namespace Kpz.Yangian

/-- The moment in terms of the size, from the lower bound for the variance of a packet of the
width `M`. -/
lemma moment_numerics {ℓ c D n M y X A : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) (hc : 0 < c) (hD : 0 < D)
    (hn : 0 < n) (hM : 0 < M) (hy : 1 ≤ y) (hMn : M ≤ 8*(Real.sqrt n*y^17)) (hA : M/2 ≤ A)
    (h : c*(n*A/y^2) ≤ D*M^(3-ℓ)*X) : c/(128*D)*(n^(ℓ/2)/y^36) ≤ X := by
  have hy₀ : 0 < y := by linarith
  have h₁ : M^(2-ℓ) ≤ 64*(n^(1-ℓ/2)*y^34) := by
    calc M^(2-ℓ) ≤ (8*(Real.sqrt n*y^17))^(2-ℓ) :=
          Real.rpow_le_rpow hM.le hMn (by linarith)
      _ = 8^(2-ℓ)*(Real.sqrt n^(2-ℓ)*(y^17)^(2-ℓ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by positivity)
            (by positivity)]
      _ ≤ 8^(2:ℝ)*(n^(1-ℓ/2)*(y^17)^(2:ℝ)) := by
          have h₂ : Real.sqrt n^(2-ℓ) = n^(1-ℓ/2) := by
            rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]; congr 1; ring
          rw [h₂]
          have h₃ : (1:ℝ) ≤ y^17 := one_le_pow₀ hy
          gcongr
          · norm_num
          · linarith
          · linarith
      _ = _ := by rw [Real.rpow_two,Real.rpow_two]; ring
  have h₂ : M^(3-ℓ) = M*M^(2-ℓ) := by
    rw [← Real.rpow_one_add' hM.le (by linarith)]; congr 1; ring
  have h₃ : c*(n*(M/2)/y^2) ≤ D*M^(3-ℓ)*X := le_trans (by gcongr) h
  have hX : 0 < X := by
    have h₄ : 0 < c*(n*(M/2)/y^2) := by positivity
    have h₅ : 0 < D*M^(3-ℓ) := by positivity
    exact pos_of_mul_pos_right (h₄.trans_le h₃) h₅.le
  have h₄ : c*n ≤ 2*D*y^2*(M^(2-ℓ)*X) := by
    have h₅ : c*(n*(M/2)/y^2) = M*(c*n/(2*y^2)) := by field_simp
    have h₆ : D*M^(3-ℓ)*X = M*(D*(M^(2-ℓ)*X)) := by rw [h₂]; ring
    rw [h₅,h₆] at h₃
    have h₇ := le_of_mul_le_mul_left h₃ hM
    rw [div_le_iff₀ (by positivity)] at h₇
    linarith
  have h₅ : c*n ≤ 128*D*(n^(1-ℓ/2)*y^36)*X := by
    calc _ ≤ _ := h₄
      _ ≤ 2*D*y^2*(64*(n^(1-ℓ/2)*y^34)*X) := by gcongr
      _ = _ := by ring
  have h₆ : n = n^(1-ℓ/2)*n^(ℓ/2) := by
    rw [← Real.rpow_add hn]; norm_num
  have h₇ : 0 < n^(1-ℓ/2) := by positivity
  have h₈ : c*n^(ℓ/2) ≤ 128*D*y^36*X := by
    refine le_of_mul_le_mul_left ?_ h₇
    calc n^(1-ℓ/2)*(c*n^(ℓ/2)) = c*(n^(1-ℓ/2)*n^(ℓ/2)) := by ring
      _ = c*n := by rw [← h₆]
      _ ≤ _ := h₅
      _ = _ := by ring
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  linarith

/-- The width of the packet compared with the size of the ring. -/
lemma width_choice : ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, 0 < M ∧ 8*M < n ∧
    (M:ℝ) ≤ 8*(Real.sqrt n*(Real.log n)^17) ∧ n*(Real.log n)^34*(16/M) ≤ (M:ℝ)/2 := by
  have h₁ : ∀ᶠ n : ℕ in atTop, (Real.log n)^34 ≤ (1/14400)*n := by
    have h := ((Real.isLittleO_pow_log_id_atTop (n := 34)).bound (by norm_num : (0:ℝ) < 1/14400))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n hn hn₁
    have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
    have h₂ : 0 ≤ Real.log n := Real.log_nonneg hn₀
    simpa only [Real.norm_of_nonneg (pow_nonneg h₂ 34),id,
      Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ n)] using hn
  filter_upwards [h₁,eventually_ge_atTop 64] with n hn hn₁
  have hn₂ : (64:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : (0:ℝ) < n := by linarith
  have hy : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn₀]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨w,hw⟩ : ∃ w, w = Real.sqrt n*(Real.log n)^17 := ⟨_,rfl⟩
  have hw₂ : w^2 = n*(Real.log n)^34 := by
    rw [hw,mul_pow,Real.sq_sqrt hn₀.le]; ring
  have hw₀ : 0 < w := by rw [hw]; positivity
  have hw₁ : 1 ≤ w := by
    rw [hw]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (one_le_pow₀ hy)
  have hw₃ : w ≤ n/120 := by
    refine (pow_le_pow_iff_left₀ hw₀.le (by positivity) two_ne_zero).mp ?_
    rw [hw₂]
    calc (n:ℝ)*(Real.log n)^34 ≤ n*((1/14400)*n) := by gcongr
      _ = (n/120)^2 := by ring
  have hM := Nat.le_ceil (7*w)
  have hM' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 7*w)
  have hM₀ : (0:ℝ) < ⌈7*w⌉₊ := by linarith
  refine ⟨⌈7*w⌉₊,by exact_mod_cast hM₀,?_,?_,?_⟩
  · have h₂ : (8:ℝ)*⌈7*w⌉₊ < n := by linarith
    exact_mod_cast h₂
  · rw [← hw]; linarith
  · rw [← hw₂,← mul_div_assoc,div_le_iff₀ hM₀]
    nlinarith

end Kpz.Yangian

namespace Kpz.ThermalTransport.Equilibrium

/-- The sum of `m` phases is of the order `m` at all momenta of the smaller zone. -/
lemma phaseSum_lower {m : ℕ} [NeZero m] {k : ℝ} (hk : |k| ≤ Real.pi) :
    2/Real.pi ≤ ‖phaseSum m (k/m)‖ := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hπ := Real.pi_pos
  rcases eq_or_ne k 0 with rfl | hk₀
  · have h₁ : phaseSum m (0/m) = m := by simp [phaseSum,ph]
    rw [h₁,Complex.norm_natCast,div_le_iff₀ hπ]
    nlinarith [Real.pi_gt_three]
  · have h₁ := Test.phaseSum_product m (k/m)
    rw [div_mul_cancel₀ _ hm.ne'] at h₁
    have h₂ := Dk_ge_abs_jordan hk
    have h₃ : Dk (k/m) ≤ |k| := by
      have h₄ := Dk_sq_le (k/m)
      rw [← sq_abs (k/m)] at h₄
      have h₅ : 0 ≤ Dk (k/m) := by unfold Dk; positivity
      refine ((pow_le_pow_iff_left₀ h₅ (abs_nonneg _) two_ne_zero).mp h₄).trans ?_
      rw [abs_div,abs_of_pos hm]
      exact div_le_self (abs_nonneg _) hm₁
    rw [← h₁] at h₂
    refine le_of_mul_le_mul_right (h₂.trans ?_) (abs_pos.mpr hk₀)
    exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)

end Kpz.ThermalTransport.Equilibrium

namespace Kpz.Yangian.RationalSquare
open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)

/-- **The integrated current of a slowly varying packet of cells.** -/
theorem cell_packet (β : ℝ) (hv : V.act v ≠ 0) (hne : c ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hvar : ∀ k u : ℝ, 0 ≤ u → (Q.totalCharge hc v β hv).spectrum.variance k u ≤
      K*((1+u)*(1+Real.log (1+u))^14)) :
    ∃ w b : ℝ, 1 ≤ w ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (T : ℝ), 1 ≤ T → w*T ≤ n →
      n ≤ 2*w*T → ∀ φ : Fin n → ℝ, (∀ x, φ x ≠ 0 → 0 < x.val ∧ 2*x.val < n) →
      n*(Real.log n)^34*Packet.gap φ 1 ≤ ∑ x, φ x^2 →
      b*(n*(∑ x, φ x^2)/(Real.log n)^2) ≤
        ∫ k in (-Real.pi)..Real.pi, ‖hat (fun x : Fin n => (x.val:ℤ)) φ k‖^2*
          (Q.totalCharge hc v β hv).spectrum.variance k T := by
  obtain ⟨κ,hκ,hover⟩ := Q.cell_overlap hc v β hv hne
  have hq := cellSpin_star (m := m) (V.act_herm v)
  have hcons : Commute (Q.localTerm (Nat.le_of_succ_le hc)).bond (total (cellSpin (V.act v) m)) := by
    rw [cellSpin_sum]
    exact Q.cell_conserves v _
  have hcomm {n : ℕ} [NeZero n] (hL : 4 ≤ n) :
      Commute (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond)
        (hamiltonian hL (Q.localTerm ((width_shift c).trans hc)).bond) := by
    have hw := fit (L := n) hc
    rw [← Q.flow_grouped _ hL,← Q.flow_grouped _ hL]
    have h₄ : Commute (Q.flow (m*n) c) (Q.flow (m*n) (shift c)) :=
      Q.flow_commute (by omega) ((width_shift c).trans hw)
    exact h₄.map (reindexAlgEquiv ℂ ℂ (pack d m n))
  have hs {n : ℕ} [NeZero n] (hL : 4 ≤ n) :
      gibbs (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
        (hamiltonian hL (cellSpin (V.act v) m ⊗ₖ (1 : One (d^m)))) = 0 := by
    rw [hamiltonian_left,← Q.flow_grouped _ hL,← charge_grouped,gibbs_change]
    exact gibbs_charge (Q.flow_spin c) v β
  have hj {n : ℕ} [NeZero n] (hL : 4 ≤ n) :
      gibbs (hamiltonian hL (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
        (hamiltonian hL (FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m))) = 0 := by
    have h₁ := Q.current_mean hc v β hL
    rw [Q.current_bond hc v,hamiltonian_add_smul,hamiltonian_total,gibbs_add,gibbs_smul,
      gibbs_smul,ad_apply,gibbs_sub,gibbs_cycle _ _ _ _ (Commute.refl _),sub_self,mul_zero,
      zero_add] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hA : (Q.totalCharge hc v β hv).j = (Q.cellLimit hc β).form.embed
      (bondDensity (FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m))) := by
    have h₁ : spinCurrent (Q.cellEnergy hc) (cellSpin (V.act v) m) =
        bondDensity (FiniteRow.density (Q.cellEnergy hc) (cellSpin (V.act v) m)) := by
      apply Subtype.ext
      change emb 0 2 ((Q.cellEnergy hc).jcur2 _) = emb 0 2 (toCfg _)
      rw [FiniteRow.density_eq]
    rw [← h₁]
    rfl
  obtain ⟨w,b,hw,hb,h⟩ := packet_lower (Q.localTerm (Nat.le_of_succ_le hc)).bond_herm
    (Q.localTerm ((width_shift c).trans hc)).bond_herm hcomm hq hcons hs hj hκ hover
    (Q.cellLimit hc β) (Q.totalCharge hc v β hv) hA hK hvar
  have hχ := (Q.totalCharge hc v β hv).correlation.χ_pos
  have hπ := Real.pi_pos
  refine ⟨w,2*Real.pi*b/(Q.totalCharge hc v β hv).correlation.χ,hw,by positivity,?_⟩
  filter_upwards [h] with n hn _ T hT hvT hTn φ hφ hgap
  rw [Charge.packet_variance _ _ _ (by linarith),div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hχ.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn T hT hvT hTn φ hφ hgap) (by positivity)

/-- The lower bound for a moment of the site spin in terms of the size of the packet. -/
lemma moment_size (β : ℝ) (hv : V.act v ≠ 0) (hne : c ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hvar : ∀ k u : ℝ, 0 ≤ u → (Q.totalCharge hc v β hv).spectrum.variance k u ≤
      K*((1+u)*(1+Real.log (1+u))^14)) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    ∃ w b : ℝ, 1 ≤ w ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 1 ≤ T → w*T ≤ n → n ≤ 2*w*T →
      b*((n:ℝ)^(ℓ/2)/(Real.log n)^36) ≤ (Q.physicalCharge hc v β hv).correlation.moment ℓ T := by
  obtain ⟨w,b,hw,hb,h₁⟩ := Q.cell_packet hc v β hv hne hK hvar
  obtain ⟨C,hC,h₂⟩ := Equilibrium.Balance.variance_comparison
    ((Q.cellLimit hc β).components (Q.cell_eq hc) (fun i : Fin m => inside i (V.act v))
      (Q.cell_conserves v (Nat.le_of_succ_le hc))) (Q.totalCharge hc v β hv)
    (by rw [GibbsLimit.sum_components,GibbsLimit.probe_left,← cellSpin_sum]; rfl)
    (by rw [GibbsLimit.sum_components]; exact Q.cell_positive hc v β hv)
  have hnorm := momentNormalizer_pos hℓ hℓ'
  have hπ := Real.pi_pos
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨D,hD⟩ : ∃ D, D = 2*Real.pi^8*m^3*momentNormalizer ℓ := ⟨_,rfl⟩
  have hD₀ : 0 < D := by rw [hD]; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, (4*Real.pi^3*C)*(Real.log n)^3 ≤ b*n := by
    have h := ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound
      (by positivity : 0 < b/(4*Real.pi^3*C+1)))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n hn hn₁
    have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
    have h₃ : 0 ≤ (Real.log n)^3 := pow_nonneg (Real.log_nonneg hn₀) 3
    rw [Real.norm_of_nonneg h₃,id,Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ n),
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hn
    linarith
  refine ⟨w,b/2/(128*D),hw,by positivity,?_⟩
  filter_upwards [h₁,width_choice,hsmall,eventually_ge_atTop 64] with n h₁ hwidth hsmall hn T hT
    hwT hTn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨M,hM,hMn,hMs,hMg⟩ := hwidth
  have hM₀ : (0:ℝ) < M := by exact_mod_cast hM
  have hn₁ : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  obtain ⟨y,hy⟩ : ∃ y, y = Real.log n := ⟨_,rfl⟩
  have hy₁ : 1 ≤ y := by
    rw [hy,Real.le_log_iff_exp_le hn₀]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨φ,hφ⟩ : ∃ φ : Fin n → ℝ, φ = fun x => Test.wave M x.val := ⟨_,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a, a = ∑ x, φ x^2 := ⟨_,rfl⟩
  have ha₁ : (M:ℝ)/2 ≤ a := by rw [ha,hφ]; exact Test.wave_square hM (by omega)
  have ha₀ : 0 < a := by linarith
  have hlow := h₁ T hT hwT hTn φ (fun x hx => by
      rw [hφ] at hx
      have := Test.wave_support hx
      omega) (by
      rw [← ha]
      refine le_trans ?_ (hMg.trans ha₁)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hφ]
      exact Test.wave_gap hM (by omega))
  rw [← ha,← hy] at hlow
  obtain ⟨N,τ,hτ,hτ',hN⟩ := dyadic_time hT
  have hTN : T ≤ 2^(N+1) := by
    rw [hN,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left hτ' (by positivity)
  have hN₂ : (N:ℝ) ≤ 2*y := by
    have h₃ : (2:ℝ)^N ≤ n := by
      calc (2:ℝ)^N ≤ T := by rw [hN]; exact le_mul_of_one_le_left (by positivity) hτ
        _ ≤ w*T := le_mul_of_one_le_left (by linarith) hw
        _ ≤ n := hwT
    have h₄ := Real.log_le_log (by positivity) h₃
    rw [Real.log_pow,← hy] at h₄
    nlinarith [Real.log_two_gt_d9,(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  obtain ⟨S,hS⟩ : ∃ S : ℝ → ℝ, S = fun k => (Q.physicalCharge hc v β hv).spectrum.variance k T :=
    ⟨_,rfl⟩
  have hSc : Continuous S := by rw [hS]; exact Charge.variance_continuous _ T
  obtain ⟨g,hg⟩ : ∃ g : ℝ → ℝ, g = fun k => ‖hat (fun x : Fin n => (x.val:ℤ)) φ k‖^2 := ⟨_,rfl⟩
  have hgc : Continuous g := by rw [hg]; exact (hat_continuous _ _).norm.pow 2
  have hg₀ (k : ℝ) : 0 ≤ g k := by rw [hg]; positivity
  have hgi : ∫ k in (-Real.pi)..Real.pi, g k = 2*Real.pi*a := by
    rw [hg,ha]
    exact hat_integral φ (fun x y h => Fin.ext (by simpa using h))
  have hup : ∫ k in (-Real.pi)..Real.pi, g k*(Q.totalCharge hc v β hv).spectrum.variance k T ≤
      Real.pi^2/4*(2*(∫ k in (-Real.pi)..Real.pi, g k*S (k/m)) + C*(4*y)*(2*Real.pi*a)) := by
    have hi₁ : Continuous fun k => g k*(Q.totalCharge hc v β hv).spectrum.variance k T :=
      hgc.mul (Charge.variance_continuous _ T)
    have hi₂ : Continuous fun k => g k*S (k/m) := hgc.mul (hSc.comp (continuous_id.div_const _))
    have h₃ : ∫ k in (-Real.pi)..Real.pi, Real.pi^2/4*(2*(g k*S (k/m)) + C*(4*y)*g k) =
        Real.pi^2/4*(2*(∫ k in (-Real.pi)..Real.pi, g k*S (k/m)) + C*(4*y)*(2*Real.pi*a)) := by
      have hj₁ : Continuous fun k => 2*(g k*S (k/m)) := continuous_const.mul hi₂
      have hj₂ : Continuous fun k => C*(4*y)*g k := continuous_const.mul hgc
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (hj₁.intervalIntegrable _ _) (hj₂.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,hgi]
    rw [← h₃]
    refine intervalIntegral.integral_mono_on (by linarith) (hi₁.intervalIntegrable _ _)
      ((continuous_const.mul ((continuous_const.mul hi₂).add
        (continuous_const.mul hgc))).intervalIntegrable _ _) fun k hk => ?_
    have h₄ := phaseSum_lower (m := m) (abs_le.mpr ⟨hk.1,hk.2⟩)
    have h₅ : ‖phaseSum m (k/m)‖^2*(Q.totalCharge hc v β hv).spectrum.variance (m*(k/m)) T ≤
        2*S (k/m) + C*((N+1:ℕ)+1) := by
      rw [hS]; exact h₂ (k/m) (by linarith : 0 < T) hTN
    rw [mul_div_cancel₀ _ hm.ne'] at h₅
    have h₆ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ 2)
      ((Q.totalCharge hc v β hv).spectrum.variance_nonneg k T)).trans h₅
    have h₇ : C*((N+1:ℕ)+1) ≤ C*(4*y) := mul_le_mul_of_nonneg_left (by push_cast; linarith) hC
    have h₈ : (Q.totalCharge hc v β hv).spectrum.variance k T ≤
        Real.pi^2/4*(2*S (k/m) + C*(4*y)) := by
      have h₉ : 2*S (k/m) + C*((N+1:ℕ)+1) ≤ 2*S (k/m) + C*(4*y) := by linarith
      have h₁₀ := h₆.trans h₉
      calc _ = Real.pi^2/4*((2/Real.pi)^2*(Q.totalCharge hc v β hv).spectrum.variance k T) := by
            field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁₀ (by positivity)
    refine (mul_le_mul_of_nonneg_left h₈ (hg₀ k)).trans (le_of_eq ?_)
    ring
  have hmom := Correlation.moment_packet (Q.physicalCharge hc v β hv).correlation
    (Q.physicalCharge hc v β hv).transform hℓ hℓ' (m := m) (F := 4*Real.pi^4*(M:ℝ)^(3-ℓ))
    (t := T) (g := g) (by positivity) hgc (Charge.variance_continuous _ T) (fun k hk hk' => by
      have h₃ := Test.wave_bound (n := n) hM (by omega) hk hk' hℓ hℓ'
      rw [hg,hφ]
      refine h₃.trans (le_of_eq ?_)
      rw [Real.mul_rpow hM₀.le (abs_nonneg _),show 3-ℓ = 2+(1-ℓ) by ring,Real.rpow_add hM₀,
        Real.rpow_two]
      ring)
  obtain ⟨X,hX⟩ : ∃ X, X = (Q.physicalCharge hc v β hv).correlation.moment ℓ T := ⟨_,rfl⟩
  rw [← hX] at hmom ⊢
  have hmom' : ∫ k in (-Real.pi)..Real.pi, g k*S (k/m) ≤
      Real.pi^2*m^3*(4*Real.pi^4*(M:ℝ)^(3-ℓ))*(momentNormalizer ℓ*X) := by rw [hS]; exact hmom
  have hlow' : b*(n*a/y^2) ≤
      ∫ k in (-Real.pi)..Real.pi, g k*(Q.totalCharge hc v β hv).spectrum.variance k T := by
    rw [hg]; exact hlow
  rw [← hy] at hsmall hMs ⊢
  refine moment_numerics hℓ hℓ' (by positivity) hD₀ hn₀ hM₀ hy₁ hMs ha₁ ?_
  have hy₀ : 0 < y := by linarith
  have h₃ : Real.pi^2/4*(C*(4*y)*(2*Real.pi*a)) ≤ b/2*(n*a/y^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc _ = (4*Real.pi^3*C*y^3)*(a/2) := by ring
      _ ≤ (b*n)*(a/2) := by gcongr
      _ = _ := by ring
  have h₄ := hlow'.trans hup
  have h₅ : Real.pi^2/4*(2*(∫ k in (-Real.pi)..Real.pi, g k*S (k/m))) ≤ D*(M:ℝ)^(3-ℓ)*X := by
    calc _ ≤ Real.pi^2/4*(2*(Real.pi^2*m^3*(4*Real.pi^4*(M:ℝ)^(3-ℓ))*(momentNormalizer ℓ*X))) := by
          gcongr
      _ = _ := by rw [hD]; ring
  rw [mul_add] at h₄
  linarith

/-- **The lower bound for the spatial moments of the site spin.** If the integrated current is at
most diffusive at every momentum, up to logarithms, the moment of the order `ℓ` is at least
`T^{ℓ/2}`, up to a power of the logarithm. The flow is only required to be different from zero. -/
theorem moment_lower (β : ℝ) (hv : V.act v ≠ 0) (hne : c ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hvar : ∀ k u : ℝ, 0 ≤ u → (Q.totalCharge hc v β hv).spectrum.variance k u ≤
      K*((1+u)*(1+Real.log (1+u))^14)) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ T : ℝ in atTop, b*(T^(ℓ/2)/(Real.log T)^36) ≤
      (Q.physicalCharge hc v β hv).correlation.moment ℓ T := by
  obtain ⟨w,b,hw,hb,h⟩ := Q.moment_size hc v β hv hne hK hvar hℓ hℓ'
  have hw₀ : 0 < w := by linarith
  have ht : Tendsto (fun T : ℝ => ⌈w*T⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hw₀)
  refine ⟨b/2^36,by positivity,?_⟩
  filter_upwards [ht.eventually h,eventually_ge_atTop (2*w),eventually_ge_atTop 3] with T hT hTw hT₃
  have hT₀ : 0 < T := by linarith
  have hwT : T ≤ w*T := le_mul_of_one_le_left hT₀.le hw
  have h₁ := Nat.le_ceil (w*T)
  have h₂ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w*T)).le
  have h₃ : (⌈w*T⌉₊:ℝ) ≤ 2*w*T := by linarith
  refine le_trans ?_ (hT T (by linarith) h₁ h₃)
  obtain ⟨n,hn⟩ : ∃ n : ℝ, n = ⌈w*T⌉₊ := ⟨_,rfl⟩
  rw [← hn] at h₁ h₃ ⊢
  have hTn : T ≤ n := hwT.trans h₁
  have hn₀ : 0 < n := by linarith
  have hl : Real.log n ≤ 2*Real.log T := by
    have h₄ : n ≤ T^2 := h₃.trans (by nlinarith)
    have h₅ := Real.log_le_log (by linarith) h₄
    rw [Real.log_pow] at h₅
    exact_mod_cast h₅
  have hl₀ : 0 < Real.log n := Real.log_pos (by linarith)
  have hl₁ : 0 < Real.log T := Real.log_pos (by linarith)
  rw [div_mul_eq_mul_div,mul_div_assoc,← div_mul_eq_div_div_swap]
  rw [← mul_pow]
  gcongr

end Kpz.Yangian.RationalSquare
