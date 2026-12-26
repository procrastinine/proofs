import Kpz.ThermalOrder.Superdiffusion
import Kpz.ThermalOrder.Density
import Kpz.ThermalCorrected.Exceptions

/-!
# A general criterion for superdiffusion

The spins of a chain with conserved ordered pairs spread faster than diffusively whenever the operator at the left end of the conservation law has a nonzero correlation with the total spin. The correlation
is analytic in the inverse temperature. If it is nonzero at infinite temperature, it can vanish only at isolated temperatures.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

variable {d w w' m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] {D : ι → One d} {c : ι × ι → ℝ} {c' : σ → ι × ι → ℝ} {Z L R : Obs d w} {q : One d}

/-- An operator placed at the left end of every chain. -/
def atLeft (L : Obs d w) (n : ℕ) : Obs d (n+1) := placeAt L n 0

theorem atLeft_first (L : Obs d w) : FirstSites (atLeft L) w where
  before n hn := by
    rw [atLeft,placeAt,ite_eq_left (by omega)]
    exact (pad_before L).weaken (by simp)
  grow n hn := by
    rw [atLeft,atLeft,placeAt,placeAt,ite_eq_left (by omega),ite_eq_left (by omega)]
    exact pad_nested (by omega) (by omega) L

theorem atLeft_probe (η : Bond d) (β : ℝ) (L : Obs d w) (q : One d) (n : ℕ) : edgeProbe η β (atLeft L) q n = gibbs (fieldEnergy η β 0 n) 1 (placeAt L n 0*sumSpin q (n+1)) := by
  rw [edgeProbe,edgeMatrix_value,fieldEnergy_zero,gibbs_scale]
  rfl

/-- Without a cutoff the truncated pairs are the ordered sum. -/
theorem truncated_full (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (n : ℕ) : truncated D c Z n (cutoff (n+1) (n+1)) (Finset.Ico 0 (n+1:ℕ)) = ordered D c Z n := by
  have h (x : ℕ) (hx : x ∈ Finset.Ico 0 (n+1)) : mixed (fun p => (c p:ℂ)) (placeAt Z n) (positive (cutoff (n+1) (n+1))) (fun p => spinAt (D p.1) n) (fun p => spinAt (D p.2) n) x = first D c Z n x := by
    have hx' := Finset.mem_Ico.mp hx
    rw [mixed,first]
    refine congrArg _ (sum_congr rfl fun p _ => congrArg _ ?_)
    rw [row,sum_box _ fun y hy => by rw [spinAt_outside _ hy,mul_zero,smul_zero],mul_sum]
    symm
    refine sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl) (fun y hy => ?_) fun y hy => ?_
    · have hy' : ¬(1:ℤ) ≤ (y:ℕ)-(x:ℕ) := by
        have := mem_sdiff.mp hy
        rw [Finset.mem_Ico,Finset.mem_Ico] at this
        omega
      rw [positive,ite_eq_right hy',zero_smul]
    · have hy' := Finset.mem_Ico.mp hy
      rw [positive,ite_eq_left (by omega),cutoff_one (by omega) (by rw [abs_of_nonneg (by omega)]; omega),one_smul]
  rw [truncated,ordered]
  symm
  refine sum_bij (fun x _ => (x:ℤ)) (fun x hx => ?_) (fun a _ b _ h => by exact_mod_cast h) (fun x hx => ?_) fun x hx => (h x hx).symm
  · have := Finset.mem_Ico.mp hx
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · have := Finset.mem_Ico.mp hx
    exact ⟨x.toNat,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩

theorem zero_spinAt (hz : ∀ n, ∀ i : Fin (n+1), gibbs (fieldEnergy η β ψ n) 1 (loc i q) = 0) (n : ℕ) (x : ℤ) : gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0 := by
  unfold spinAt
  split
  · exact hz _ _
  · rw [gibbs,mul_zero,trace_zero,zero_div]

theorem zeroSpin_field (hz : ZeroSpin η β q) (n : ℕ) (i : Fin (n+1)) : gibbs (fieldEnergy η β 0 n) 1 (loc i q) = 0 := by
  rw [fieldEnergy_zero,gibbs_scale]
  exact hz _ _

theorem charge_zeroSpin (h : Charges η β 0 D) (v : ι → ℝ) : ZeroSpin η β (chargeOf D v) := fun n i => by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have := chargeOf_zero h v n i
    rwa [fieldEnergy_zero,gibbs_scale] at this

/-- **The response at the left end is the coupling of the current to the ordered pairs.** -/
theorem EndConserved.response (he : EndConserved η D c Z L R m) (hC : Charges η β 0 D) (hc : η.Conserves q) (hz : ZeroSpin η β q) :
    Tendsto (fun n => (gibbs (fieldEnergy η β 0 (2*n)) 1 (placeAt (η.jcur2 q) (2*n) n*ordered D c Z (2*n))).re) atTop (𝓝 (edgeResponse η β (atLeft L) q)) := by
  obtain ⟨l,A,κ,hκ,hA,h⟩ := he.overlap hC hc (Commute.zero_right q) (zero_spinAt (zeroSpin_field hz))
  have h₁ := (edgeResponse_limit hz (atLeft_first L)).comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
  refine h₁.congr_dist ?_
  let g (n : ℕ) := n/2-1
  have hg : Tendsto g atTop atTop := (tendsto_sub_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by norm_num))
  have l₁ : Tendsto (fun h : ℕ => A*((4*(h:ℝ)+9)^2*Real.exp (-(κ*h)))) atTop (𝓝 0) := by
    have := (((power_exp 2 hκ).const_mul 16).add ((power_exp 1 hκ).const_mul 72)).add ((power_exp 0 hκ).const_mul 81) |>.const_mul A
    simp only [mul_zero,add_zero] at this
    refine this.congr fun h => ?_
    ring
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (l₁.comp hg)
  filter_upwards [hg.eventually_gt_atTop (2*l),eventually_ge_atTop (m+4)] with n h₂ h₃
  have h₄ := h (2*n) (2*n+1) (g n) (2*n+1) (cutoff (2*n+1) (2*n+1)) 0 n (taper_cutoff (by omega)) (by omega) h₂ (by simp only [g]; omega) le_rfl (by push_cast; omega) (by simp only [g]; omega) (by simp only [g]; omega)
  rw [show (0:ℤ)+((2*n+1:ℕ):ℤ) = (2*n+1:ℕ) by omega,truncated_full] at h₄
  change dist ((edgeProbe η β (atLeft L) q (2*n)).re) _ ≤ A*((4*((g n:ℕ):ℝ)+9)^2*Real.exp (-(κ*((g n:ℕ):ℝ))))
  rw [dist_comm,Real.dist_eq,← Complex.sub_re,atLeft_probe]
  refine (Complex.abs_re_le_norm _).trans (h₄.trans ?_)
  have h₅ : ((2*n:ℕ):ℝ)+3 ≤ 4*(g n:ℕ)+9 := by exact_mod_cast (by simp only [g]; omega : 2*n+3 ≤ 4*g n+9)
  gcongr

/-- Superdiffusion of a conserved charge in the infinite Gibbs state with the field `ψ`, without a power. The variance of a localized disturbance is `polarMoment η β ψ q 2`. -/
def Superdiffusive (η : Bond d) (β : ℝ) (ψ q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0), let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧ Tendsto A.spectrum.symm.diffusivity atTop atTop ∧
    Tendsto (fun T => T⁻¹^2*∫ t in (0:ℝ)..T, polarMoment η β ψ q 2 t) atTop atTop ∧ Tendsto (fun t => polarMoment η β ψ q 2 t/t^2) atTop (𝓝 0) ∧
    ∀ M, Tendsto (fun T => volume.real {t | t ∈ Set.Icc 0 T ∧ polarMoment η β ψ q 2 t ≤ M*t}/T) atTop (𝓝 0)

/-- The correlation of the operator at the left end with the total charge stays away from zero on all long chains. -/
def Responds (η : Bond d) (β : ℝ) (ψ : One d) (L : Obs d w) (q : One d) : Prop := ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ᶠ n in atTop, ℓ ≤ ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖

/-- Without a field a nonzero limit of the response at the left end is seen on all long chains. -/
theorem response_eventually (hz : ZeroSpin η β q) (hℓ : edgeResponse η β (atLeft L) q ≠ 0) : Responds η β 0 L q := by
  refine ⟨|edgeResponse η β (atLeft L) q|/2,half_pos (abs_pos.mpr hℓ),?_⟩
  have h₁ := (edgeResponse_limit hz (atLeft_first L)).abs
  filter_upwards [h₁.eventually_const_le (half_lt_self (abs_pos.mpr hℓ))] with n hn
  rw [atLeft_probe] at hn
  exact hn.trans (Complex.abs_re_le_norm _)

/-- The second moment is the variance of the integrated current at wave number zero. -/
theorem moment_variance (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0) (hs : ∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 ((polarCharge η β hψ.conserved hψ.herm q hc ht hn).correlation.C t x))) (t : ℝ) :
    polarMoment η β ψ q 2 t = (polarCharge η β hψ.conserved hψ.herm q hc ht hn).spectrum.symm.variance 0 t := by
  let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
  change _ = A.spectrum.symm.variance 0 t
  rw [← A.correlation.second_variance A.transform (A.symm_continuous t),polarMoment_eq hψ hc ht hn hs]

/-- **Superdiffusion from conservation of order and an end response**, for every nonzero combination of the charges. -/
theorem superdiffusion (ho : Ordered η D c') (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) {v : ι → ℝ} (hv : v ≠ 0) (he : EndConserved η D c Z L R m)
    (hqψ : Commute (chargeOf D v) ψ) (hℓ : Responds η β ψ L (chargeOf D v)) : Superdiffusive η β ψ (chargeOf D v) := by
  obtain ⟨hψ,hc,ht,hn,hs,-,-,hM,-,-⟩ := no_ballistic_weight ho h hD hv
  obtain ⟨ℓ,hℓ,hend⟩ := hℓ
  let q := chargeOf D v
  let G := hψ.limit β
  let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
  have hp := G.susceptibility_positive _ ht hn
  have hX : A.spectrum.symm.Superdiffusive := he.superdiffusive h (fun i => by
    have := ho.smooth h hD (Pi.single i 1)
    rwa [chargeOf_single] at this) G hc hqψ hp (chargeOf_herm h v) (zero_spinAt (chargeOf_zero h v)) hℓ hend
  have hvar (t : ℝ) : polarMoment η β ψ q 2 t = A.spectrum.symm.variance 0 t := moment_variance hψ hc ht hn hs t
  have hcont : Continuous (A.spectrum.symm.variance 0) := A.spectrum.symm.variance_time
  refine ⟨hψ,hc,ht,hn,hs,hX.response,?_,hM,fun M => ?_⟩
  · refine hX.congr fun T => ?_
    simp_rw [← hvar]
    rfl
  · refine (hX.density hcont M).congr fun T => ?_
    simp_rw [← hvar]
    rfl

/-- **The end response at infinite temperature decides superdiffusion at almost all temperatures.** -/
theorem superdiffusion_exceptions (ho : Ordered η D c') (h : ∀ β, Charges η β 0 D) (hD : LinearIndependent ℝ D) {v : ι → ℝ} (hv : v ≠ 0) (he : EndConserved η D c Z L R m) :
    AnalyticOnNhd ℝ (fun β => edgeResponse η β (atLeft L) (chargeOf D v)) Set.univ ∧
      (edgeResponse η 0 (atLeft L) (chargeOf D v) ≠ 0 → ∀ K : Set ℝ, IsCompact K → {β ∈ K | ¬Superdiffusive η β 0 (chargeOf D v)}.Finite) := by
  have ha := edgeResponse_beta η (atLeft_first L) fun β => charge_zeroSpin (h β) v
  refine ⟨ha,fun h₀ K hK => (finite_zeros ha h₀ hK).subset fun β hβ => ⟨hβ.1,?_⟩⟩
  by_contra hℓ
  exact hβ.2 (superdiffusion ho (h β) hD hv he (Commute.zero_right _) (response_eventually (charge_zeroSpin (h β) v) hℓ))

variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- **Superdiffusion of the spins of a simple Lie algebra.** The antisymmetric ordered pairs are conserved after a local correction, and a combination of them has a nonzero end response at infinite
temperature. The conclusion can fail only at isolated temperatures. -/
theorem spin_superdiffusion (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (ho : ∀ a, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (fun p => 𝔤.f a p.1 p.2) Z L R m)
    {v : Fin N → ℝ} (hv : V.act v ≠ 0) {c : Fin N × Fin N → ℝ} (hc : EndConserved η V.T c Z L R m) (h₀ : edgeResponse η 0 (atLeft L) (V.act v) ≠ 0) :
    (∀ β, edgeResponse η β (atLeft L) (V.act v) ≠ 0 → Superdiffusive η β 0 (V.act v)) ∧ ∀ K : Set ℝ, IsCompact K → {β ∈ K | ¬Superdiffusive η β 0 (V.act v)}.Finite :=
  have hv' : v ≠ 0 := fun h₀ => hv (by rw [h₀,V.act_zero])
  ⟨fun β h => superdiffusion ⟨ho,structure_span 𝔤⟩ (spin_charges he hi β) (spin_independent hv) hv' hc (Commute.zero_right _) (response_eventually (charge_zeroSpin (spin_charges he hi β) v) h),
    (superdiffusion_exceptions ⟨ho,structure_span 𝔤⟩ (spin_charges he hi) (spin_independent hv) hv' hc).2 h₀⟩

end Kpz.ThermalOrder
