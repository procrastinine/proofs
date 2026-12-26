import Kpz.ThermalCells.RingOverlap
import Kpz.ThermalTransport.PacketVariance
import Kpz.ThermalHierarchy.ClippedCharge
import Kpz.ThermalCorrected.PlaneView

/-!
# Packets on a ring and on the infinite chain

Before the time at which a signal can travel around the ring, the correlations
of a packet on the ring agree with those of the same packet on the infinite
chain, up to an exponentially small error. The same is therefore true for the
time integral of the packet. On the ring the change of a packet of spins is the
time integral of the current with the discrete derivative of the amplitudes.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.ThermalTransport.Weighted
open scoped Topology InnerProductSpace Kronecker

namespace Kpz.ThermalTransport.Weighted
section
open scoped Matrix.Norms.Frobenius

/-- The change of an observable in the Gibbs Hilbert space is the integral of its derivative. -/
theorem motion_change {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : Hᴴ = H)
    (β L : ℝ) (Q : Matrix ι ι ℂ) (u : ℝ) :
    motion H u (perSite H β L Q) - perSite H β L Q =
      Scale.orbit (motion H) u (perSite H β L (Complex.I • (H*Q - Q*H))) := by
  let F : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ (ι × ι) := LinearMap.toContinuousLinearMap
    ((((Real.sqrt (L * (partition H β).re) : ℂ)⁻¹) • rep H β).restrictScalars ℝ)
  have hd (s : ℝ) : HasDerivAt (fun s => motion H s (perSite H β L Q))
      (motion H s (perSite H β L (Complex.I • (H*Q - Q*H)))) s := by
    simp only [motion_perSite]
    exact F.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_evo H Q s)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ Set.uIcc 0 u) => hd s)
    (((motion_group H hH).cont _).intervalIntegrable _ _)
  rw [(motion_group H hH).zero] at h
  exact h.symm

end
end Kpz.ThermalTransport.Weighted

namespace Kpz.Yangian.Periodic
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} {β : ℝ}

lemma ringPacket_star [NeZero n] (hL : 4 ≤ n) {W : Two d} (hW : Wᴴ = W) (φ : Fin n → ℝ) :
    (ringPacket hL W φ)ᴴ = ringPacket hL W φ := by
  unfold ringPacket
  rw [conjTranspose_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul,link_star hL hW,Complex.star_def,Complex.conj_ofReal]

lemma evo_ringPacket [NeZero n] (hL : 4 ≤ n) (H : ChainOp d n) (W : Two d) (φ : Fin n → ℝ) (s : ℝ) :
    evo H s (ringPacket hL W φ) = ∑ x, ((φ x:ℝ):ℂ) • evo H s (link hL W x) := by
  unfold ringPacket evo
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_smul_comm,smul_mul_assoc]

variable [NeZero d]

/-- The correlation of a packet on the ring as a double sum. -/
lemma ringPacket_pair [NeZero n] (hL : 4 ≤ n) {h W : Two d} (hh : hᴴ = h) (hW : Wᴴ = W)
    (hz : gibbs (hamiltonian hL h) β (hamiltonian hL W) = 0) (φ : Fin n → ℝ) (s : ℝ) :
    ⟪perSite (hamiltonian hL h) β 1 (ringPacket hL W φ),
      motion (hamiltonian hL h) s (perSite (hamiltonian hL h) β 1 (ringPacket hL W φ))⟫_ℂ =
      ∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*ringPair hL h W W β s x y := by
  rw [motion_perSite,inner_perSite _ _ _ (hamiltonian_star hL hh) one_pos,Complex.ofReal_one,
    div_one,ringPacket_star hL hW,evo_ringPacket]
  unfold ringPacket
  rw [Finset.sum_mul_sum,gibbs_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [gibbs_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_mul_smul_comm,gibbs_smul,ringPair,connected,link_zero hL hz x,zero_mul,sub_zero]
  push_cast; rfl

/-- A pair in the first half of the ring compared with the infinite chain. -/
lemma pair_error {h : Two d} {hh : hᴴ = h} (D : Comparison hh β) (G : GibbsLimit (openBond hh) β)
    {W : Two d} (hW : Wᴴ = W) (hn : 64 ≤ n) [NeZero n] (hL : 4 ≤ n) {x y : Fin n}
    (hx : 2*x.val < n) (hy : 2*y.val < n) {t : ℝ} (ht : 0 ≤ t)
    (hv : speedFor D.K*t ≤ (n/64:ℕ)) :
    ‖ringPair hL h W W β t x y - G.bondPair W W t ((y.val:ℤ)-x.val)‖ ≤
      2*((4+3*D.C)*‖toCfg W‖*‖toCfg W‖)*D.ρ^(n/64) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h₁ := D.centered_error G W W hW hn (y-x) ht hv
  have h₂ := ringPair_add hL h W W β t 0 (y-x) x
  rw [zero_add,sub_add_cancel] at h₂
  have h₃ : separation (l+1) (y-x) = (y.val:ℤ)-x.val := by
    change (if 2*(y-x).val < l+1 then ((y-x).val:ℤ) else ((y-x).val:ℤ)-(l+1:ℕ)) = _
    rw [Fin.sub_def]
    simp only
    rcases le_total x.val y.val with h | h
    · have h₄ : (l+1-x.val+y.val) % (l+1) = y.val-x.val := by
        rw [show l+1-x.val+y.val = y.val-x.val+(l+1) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h₄]
      split_ifs <;> omega
    · rcases h.eq_or_lt with h | h
      · rw [show l+1-x.val+y.val = l+1 by omega,Nat.mod_self]
        split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
  rw [← h₂,← h₃]
  exact h₁

lemma root_rate {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ n : ℕ, ρ^(n/64) ≤ ρ⁻¹*σ^n := by
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = ρ^((64:ℕ):ℝ)⁻¹ := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; positivity
  have hσ₁ : σ < 1 := by rw [hσ]; exact Real.rpow_lt_one hρ.le hρ' (by positivity)
  have hp : σ^64 = ρ := by rw [hσ]; exact Real.rpow_inv_natCast_pow hρ.le (by norm_num)
  refine ⟨σ,hσ₀,hσ₁,fun n => ?_⟩
  rw [← div_eq_inv_mul,le_div_iff₀ hρ,← hp,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one hσ₀.le hσ₁.le (by omega)

lemma sum_abs_sq (φ : Fin n → ℝ) : (∑ x, |φ x|)^2 ≤ n*∑ x, φ x^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : Fin n => |φ x|)
  simpa only [card_univ,Fintype.card_fin,sq_abs] using h

/-- **The integrated packet on the ring and on the chain.** -/
theorem ringPacket_compare {h : Two d} (hh : hᴴ = h) (G : GibbsLimit (openBond hh) β) {W : Two d}
    (hW : Wᴴ = W) : ∃ (v ρ C : ℝ), 0 < v ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      (hL : 4 ≤ n), 64 ≤ n → gibbs (hamiltonian hL h) β (hamiltonian hL W) = 0 →
      ∀ φ : Fin n → ℝ, (∀ x, φ x ≠ 0 → 2*x.val < n) → ∀ {t : ℝ}, 0 ≤ t → v*t ≤ n →
      |‖Scale.orbit (motion (hamiltonian hL h)) t
          (perSite (hamiltonian hL h) β 1 (ringPacket hL W φ))‖^2 -
        ‖Scale.orbit G.equilibrium.U t (G.equilibrium.packetSum (fun x : Fin n => (x.val:ℤ)) φ
          (G.form.embed (bondDensity W)))‖^2| ≤ C*n*ρ^n*t^2*∑ x, φ x^2 := by
  obtain ⟨D⟩ := Comparison.exists_comparison hh β
  obtain ⟨F,hF⟩ : ∃ F, F = 2*((4+3*D.C)*‖toCfg W‖*‖toCfg W‖) := ⟨_,rfl⟩
  have hC := D.nonneg
  have hF₀ : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨σ,hσ,hσ',hroot⟩ := root_rate D.rate_pos D.upper
  have hρ := D.rate_pos
  have hsp := speedFor_pos D.pos
  refine ⟨128*speedFor D.K,σ,2*(F*D.ρ⁻¹)+1,by positivity,hσ,hσ',by positivity,?_⟩
  intro n _ hL hn hz φ hφ t ht hv
  have hv' (s : ℝ) (hs : s ≤ t) : speedFor D.K*s ≤ (n/64:ℕ) := by
    have h₁ : n ≤ 128*(n/64) := by omega
    have h₂ : (n:ℝ) ≤ 128*(n/64:ℕ) := by exact_mod_cast h₁
    nlinarith [mul_le_mul_of_nonneg_left hs hsp.le]
  have hS : 0 ≤ ∑ x, φ x^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (Scale.orbit_compare (motion_group _ (hamiltonian_star hL hh)) G.equilibrium.group _ _
    (ε := F*D.ρ⁻¹*σ^n*(n*∑ x, φ x^2)) ht fun s hs => ?_).trans ?_
  · rw [ringPacket_pair hL hh hW hz,G.equilibrium.packetSum_pair,← Complex.sub_re,
      ← sum_sub_distrib]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h₁ (x y : Fin n) : ‖((φ x*φ y:ℝ):ℂ)*ringPair hL h W W β s x y -
        ((φ x*φ y:ℝ):ℂ)*⟪G.form.embed (bondDensity W),G.equilibrium.T ((y.val:ℤ)-x.val)
          (G.equilibrium.U s (G.form.embed (bondDensity W)))⟫_ℂ‖ ≤
        |φ x| *|φ y| *(F*D.ρ⁻¹*σ^n) := by
      by_cases hx : φ x = 0
      · simp [hx]
      by_cases hy : φ y = 0
      · simp [hy]
      have h₂ := pair_error D G hW hn hL (hφ x hx) (hφ y hy) hs.1 (hv' s hs.2)
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (by positivity)
      rw [← hF,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hroot n) hF₀
    refine (norm_sum_le_of_le _ fun x _ => ?_).trans (b := ∑ x, ∑ y,
      |φ x| *|φ y| *(F*D.ρ⁻¹*σ^n)) ?_
    · rw [← sum_sub_distrib]
      exact norm_sum_le_of_le _ fun y _ => h₁ x y
    · have h₂ : ∑ x, ∑ y, |φ x| *|φ y| *(F*D.ρ⁻¹*σ^n) = (∑ x, |φ x|)^2*(F*D.ρ⁻¹*σ^n) := by
        rw [sq,Finset.sum_mul_sum,Finset.sum_mul]
        exact sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      rw [h₂,mul_comm]
      exact mul_le_mul_of_nonneg_left (sum_abs_sq φ) (by positivity)
  · have h₁ : 0 ≤ n*σ^n*t^2*∑ x, φ x^2 := by positivity
    calc _ = 2*(F*D.ρ⁻¹)*(n*σ^n*t^2*∑ x, φ x^2) := by ring
      _ ≤ (2*(F*D.ρ⁻¹)+1)*(n*σ^n*t^2*∑ x, φ x^2) := by nlinarith
      _ = _ := by ring

/-- A summable kernel bounds its quadratic form. -/
lemma kernel_form {c : ℤ → ℝ} (hc : ∀ m, 0 ≤ c m) (hs : Summable c) (φ : Fin n → ℝ) :
    ∑ x : Fin n, ∑ y : Fin n, |φ x| *|φ y| *c ((y.val:ℤ)-x.val) ≤ (∑' m, c m)*∑ x, φ x^2 := by
  have hrow (x : Fin n) : ∑ y : Fin n, c ((y.val:ℤ)-x.val) ≤ ∑' m, c m := by
    have h := hs.sum_le_tsum (univ.map ⟨fun y : Fin n => (y.val:ℤ)-x.val,fun a b h => by
      simp only at h; exact Fin.ext (by omega)⟩) (fun m _ => hc m)
    rwa [sum_map] at h
  have hcol (y : Fin n) : ∑ x : Fin n, c ((y.val:ℤ)-x.val) ≤ ∑' m, c m := by
    have h := hs.sum_le_tsum (univ.map ⟨fun x : Fin n => (y.val:ℤ)-x.val,fun a b h => by
      simp only at h; exact Fin.ext (by omega)⟩) (fun m _ => hc m)
    rwa [sum_map] at h
  calc _ ≤ ∑ x : Fin n, ∑ y : Fin n, (φ x^2/2*c ((y.val:ℤ)-x.val) +
        φ y^2/2*c ((y.val:ℤ)-x.val)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hc _)
        nlinarith [sq_nonneg (|φ x|-|φ y|),sq_abs (φ x),sq_abs (φ y)]
    _ = ∑ x : Fin n, φ x^2/2*∑ y : Fin n, c ((y.val:ℤ)-x.val) +
        ∑ y : Fin n, φ y^2/2*∑ x : Fin n, c ((y.val:ℤ)-x.val) := by
        simp only [sum_add_distrib,mul_sum]
        congr 1
        exact sum_comm
    _ ≤ ∑ x : Fin n, φ x^2/2*∑' m, c m + ∑ y : Fin n, φ y^2/2*∑' m, c m := by
        gcongr with x _ y _
        · exact hrow x
        · exact hcol y
    _ = _ := by rw [← sum_mul,← sum_div]; ring

/-- The squared norm of a packet on the ring. The bound does not depend on the size of the ring. -/
theorem ringPacket_norm {h : Two d} (hh : hᴴ = h) (G : GibbsLimit (openBond hh) β) {W : Two d}
    (hW : Wᴴ = W) : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), 64 ≤ n →
      gibbs (hamiltonian hL h) β (hamiltonian hL W) = 0 →
      ∀ φ : Fin n → ℝ, (∀ x, φ x ≠ 0 → 2*x.val < n) →
        ‖perSite (hamiltonian hL h) β 1 (ringPacket hL W φ)‖^2 ≤ C*∑ x, φ x^2 := by
  obtain ⟨D⟩ := Comparison.exists_comparison hh β
  obtain ⟨F,hF⟩ : ∃ F, F = 2*((4+3*D.C)*‖toCfg W‖*‖toCfg W‖) := ⟨_,rfl⟩
  have hC := D.nonneg
  have hF₀ : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨σ,hσ,hσ',hroot⟩ := root_rate D.rate_pos D.upper
  have hρ := D.rate_pos
  obtain ⟨S,hS⟩ := (tendsto_self_mul_const_pow_of_lt_one hσ.le hσ').bddAbove_range
  have hS' (n : ℕ) : (n:ℝ)*σ^n ≤ S := hS ⟨n,rfl⟩
  have hS₀ : 0 ≤ S := by simpa using hS' 0
  let c (m : ℤ) : ℝ := ‖G.bondPair W W 0 m‖
  have hc : Summable c := G.equilibrium.summable_corr (G.embed_local _) (G.embed_local _) 0
  have hc₀ : 0 ≤ ∑' m, c m := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨(∑' m, c m) + F*D.ρ⁻¹*S + 1,by positivity,?_⟩
  intro n _ hL hn hz φ hφ
  have hs₀ : 0 ≤ ∑ x, φ x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := ringPacket_pair hL hh hW hz φ 0
  have h₂ : ((‖perSite (hamiltonian hL h) β 1 (ringPacket hL W φ)‖^2:ℝ):ℂ) =
      ∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*ringPair hL h W W β 0 x y := by
    rw [← h₁,motion_perSite,evo_zero_time,inner_self_eq_norm_sq_to_K]
    norm_cast
  have h₃ : ‖perSite (hamiltonian hL h) β 1 (ringPacket hL W φ)‖^2 =
      ‖∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*ringPair hL h W W β 0 x y‖ := by
    rw [← h₂,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [h₃]
  have h₄ (x y : Fin n) : ‖((φ x*φ y:ℝ):ℂ)*ringPair hL h W W β 0 x y‖ ≤
      |φ x| *|φ y| *c ((y.val:ℤ)-x.val) + |φ x| *|φ y| *(F*D.ρ⁻¹*σ^n) := by
    by_cases hx : φ x = 0
    · simp [hx]
    by_cases hy : φ y = 0
    · simp [hy]
    have h₅ := pair_error D G hW hn hL (hφ x hx) (hφ y hy) le_rfl (by simp)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_le_norm_add_norm_sub' _ (G.bondPair W W 0 ((y.val:ℤ)-x.val))).trans
      (add_le_add le_rfl (h₅.trans ?_))
    rw [← hF,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hroot n) hF₀
  refine (norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun y _ => h₄ x y).trans ?_
  simp only [sum_add_distrib]
  have h₅ : ∑ x, ∑ y, |φ x| *|φ y| *(F*D.ρ⁻¹*σ^n) = (∑ x, |φ x|)^2*(F*D.ρ⁻¹*σ^n) := by
    rw [sq,Finset.sum_mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  rw [h₅]
  have h₆ : (∑ x, |φ x|)^2*(F*D.ρ⁻¹*σ^n) ≤ F*D.ρ⁻¹*S*∑ x, φ x^2 := by
    calc _ ≤ (n*∑ x, φ x^2)*(F*D.ρ⁻¹*σ^n) :=
          mul_le_mul_of_nonneg_right (sum_abs_sq φ) (by positivity)
      _ = F*D.ρ⁻¹*(n*σ^n)*∑ x, φ x^2 := by ring
      _ ≤ _ := by gcongr; exact hS' n
  linarith [kernel_form (fun m => norm_nonneg _) hc φ]

lemma density_right {h : Two d} (hh : hᴴ = h) (q : One d) :
    FiniteRow.density (openBond hh) q = Complex.I • adM h ((1 : One d) ⊗ₖ q) := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
  change toCfg (FiniteRow.density (openBond hh) q) = _
  rw [FiniteRow.density_eq]
  change Complex.I • (toCfg h * loc 1 q - loc 1 q * toCfg h) =
    toCfg (Complex.I • (h * ((1 : One d) ⊗ₖ q) - ((1 : One d) ⊗ₖ q) * h))
  rw [toCfg_smul,toCfg_sub,toCfg_mul,toCfg_mul,toCfg_one_kron]

/-- For a conserved charge the current is minus the derivative of the left spin. -/
lemma density_left {h : Two d} (hh : hᴴ = h) {q : One d} (hq : Commute h (total q)) :
    Complex.I • adM h (q ⊗ₖ (1 : One d)) = -FiniteRow.density (openBond hh) q := by
  have h₁ := ad_eq_zero hq.eq
  rw [total_apply,map_add] at h₁
  rw [density_right,← smul_neg,eq_neg_of_add_eq_zero_left h₁]

/-- The current of a one-site charge, as a two-site observable placed on the ring. -/
lemma link_density [NeZero n] (hL : 4 ≤ n) {h : Two d} (hh : hᴴ = h) {q : One d}
    (hq : Commute h (total q)) (x : Fin n) :
    link hL (FiniteRow.density (openBond hh) q) x = outgoing hL h q x := by
  rw [density_right,outgoing_right hL hq,link,map_smul,ad_apply,ad_apply,map_sub,map_mul,map_mul,
    pair_kron,loc_one,one_mul]
  rfl

/-- **The change of a packet of spins on the ring.** -/
theorem ringPacket_change [NeZero n] (hL : 4 ≤ n) {h : Two d} (hh : hᴴ = h) {q : One d}
    (hq : Commute h (total q)) (φ : Fin n → ℝ) (u : ℝ) :
    motion (hamiltonian hL h) u (perSite (hamiltonian hL h) β 1 (ringPacket hL (q ⊗ₖ 1) φ)) -
      perSite (hamiltonian hL h) β 1 (ringPacket hL (q ⊗ₖ 1) φ) =
      Scale.orbit (motion (hamiltonian hL h)) u (perSite (hamiltonian hL h) β 1
        (ringPacket hL (FiniteRow.density (openBond hh) q) fun x => φ (x+1) - φ x)) := by
  rw [motion_change (hamiltonian_star hL hh)]
  congr 2
  have h₁ (x : Fin n) : link hL (q ⊗ₖ (1 : One d)) x = loc x q := by
    rw [link,pair_kron,loc_one,mul_one]
  have h₂ : Complex.I • (hamiltonian hL h*ringPacket hL (q ⊗ₖ 1) φ -
      ringPacket hL (q ⊗ₖ 1) φ*hamiltonian hL h) =
      ∑ x, ((φ x:ℝ):ℂ) • (outgoing hL h q (x-1) - outgoing hL h q x) := by
    unfold ringPacket
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← spin_continuity hL hq x,h₁,mul_smul_comm,smul_mul_assoc,← smul_sub,smul_comm,ad_apply]
  rw [h₂]
  unfold ringPacket
  simp only [link_density hL hh hq,smul_sub,sum_sub_distrib]
  have h₃ : ∑ x, ((φ x:ℝ):ℂ) • outgoing hL h q (x-1) =
      ∑ x, ((φ (x+1):ℝ):ℂ) • outgoing hL h q x := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n))]
    refine sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight,add_sub_cancel_right]
  rw [h₃,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_smul,Complex.ofReal_sub]

end Kpz.Yangian.Periodic
