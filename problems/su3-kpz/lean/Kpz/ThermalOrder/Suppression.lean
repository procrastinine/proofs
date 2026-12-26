import Kpz.ThermalOrder.PowerMass

/-!
# The power bound for charges with conserved ordered pairs

The bound is linear in the charge on the level of the plane waves. The spectral projection then turns an approximate primitive of the plane wave into a bound for the weight at low frequencies.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.CurrentBound Kpz.ThermalCurrent Kpz.ThermalTransport.FiniteRow Kpz.Singlet
open Kpz.ThermalTransport.timeSum Kpz.ThermalTransport.Weighted Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β δ : ℝ} {q : One d}

/-- Every plane wave of the current of `q` on `s^8` sites is a time derivative up to a power of `s` and the change of the phase over `s` sites. -/
def Waved (η : Bond d) (β : ℝ) (ψ : One d) (δ : ℝ) (q : One d) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ n o : ℕ, n ≤ s^10 → s+1 ≤ o → o+s^7*s+s ≤ n → ∀ k : ℝ, ∃ W : Obs d (n+1),
  deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, waveWeight k o (s^7*s) x•placeAt (η.jcur2 q) n x) ≤ C*((s:ℝ)^(-(δ/2))+|k| * s)*√(s^7*s:ℕ) ∧ deviation (fieldEnergy η β ψ n) 1 W ≤ C*s*√(s^7*s:ℕ)

theorem Waved.zero (hψ : Admissible η ψ) : Waved η β ψ δ 0 := by
  refine ⟨0,le_rfl,Eventually.of_forall fun s n o _ _ _ k => ⟨0,?_,?_⟩⟩
  · have h : η.jcur2 0 = 0 := by simpa using jcur2_smul η 0 (0:One d)
    have h' (x : ℤ) : placeAt (0 : Obs d 2) n x = 0 := by simpa using placeAt_smul (0:ℂ) (0 : Obs d 2) n x
    simp only [h,h',smul_zero,sum_const_zero,map_zero,sub_zero]
    rw [dev_zero (hψ.exponent β n)]
    simp
  · rw [dev_zero (hψ.exponent β n)]
    simp

theorem Waved.add (hψ : Admissible η ψ) {q' : One d} (h : Waved η β ψ δ q) (h' : Waved η β ψ δ q') : Waved η β ψ δ (q+q') := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨C',hC',h'⟩ := h'
  refine ⟨C+C',by positivity,?_⟩
  filter_upwards [h,h'] with s h h' n o h₁ h₂ h₃ k
  have hH := hψ.exponent β n
  obtain ⟨W,a₁,a₂⟩ := h n o h₁ h₂ h₃ k
  obtain ⟨V,b₁,b₂⟩ := h' n o h₁ h₂ h₃ k
  refine ⟨W+V,?_,?_⟩
  · simp only [jcur2_add,placeAt_add,smul_add,sum_add_distrib,map_add]
    rw [add_sub_add_comm]
    exact (deviation_sum _ _ _ _ hH).trans ((add_le_add a₁ b₁).trans_eq (by ring))
  · exact (deviation_sum _ _ _ _ hH).trans ((add_le_add a₂ b₂).trans_eq (by ring))

theorem Waved.smul (hψ : Admissible η ψ) (h : Waved η β ψ δ q) (z : ℂ) : Waved η β ψ δ (z•q) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖z‖*C,by positivity,?_⟩
  filter_upwards [h] with s h n o h₁ h₂ h₃ k
  have hH := hψ.exponent β n
  obtain ⟨W,a₁,a₂⟩ := h n o h₁ h₂ h₃ k
  refine ⟨z•W,?_,?_⟩
  · have e : ∑ x ∈ box n, waveWeight k o (s^7*s) x•placeAt (η.jcur2 (z•q)) n x = z•∑ x ∈ box n, waveWeight k o (s^7*s) x•placeAt (η.jcur2 q) n x := by
      rw [smul_sum]
      exact sum_congr rfl fun x _ => by rw [jcur2_smul,placeAt_smul,smul_comm]
    rw [e,map_smul,← smul_sub,dev_smul hH]
    exact (mul_le_mul_of_nonneg_left a₁ (norm_nonneg z)).trans_eq (by ring)
  · rw [dev_smul hH]
    exact (mul_le_mul_of_nonneg_left a₂ (norm_nonneg z)).trans_eq (by ring)

/-- The power saving in blocks gives the approximate primitives of the plane waves. -/
theorem Saved.waved {ι : Type} [Fintype ι] {D : ι → One d} (hs : Saved η β ψ D δ) (h : Charges η β ψ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/160) (v : ι → ℝ) : Waved η β ψ δ (chargeOf D v) := by
  classical
  obtain ⟨Λ,K₀,H₁,hΛ,hK₀,hH₁,hS⟩ := hs
  have key (i : ι) : Waved η β ψ δ (D i) := by
    obtain ⟨C,κ,hC,hκ,hR⟩ := rates_exist η β h.field
    let b := 1+∑ i, ‖η.jcur2 (D i)‖
    have hb₀ : 0 ≤ ∑ i, ‖η.jcur2 (D i)‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hb : 0 < b := by simp only [b]; linarith
    have hbi (i : ι) : ‖η.jcur2 (D i)‖ ≤ b := by
      have := single_le_sum (f:=fun i => ‖η.jcur2 (D i)‖) (fun _ _ => norm_nonneg _) (mem_univ i)
      simp only [b]
      linarith
    let C₁ := K₀*(H₁*(128*((10:ℕ)+2)+1)^32)
    have hC₁ : 0 ≤ C₁ := by positivity
    refine ⟨3*C₁+16*C*b+3*Λ,by positivity,?_⟩
    filter_upwards [norms_small η (C:=C) hb.le (by linarith) hκ 10,eventually_ge_atTop 8,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C₁)] with s h₁ h₂ h₃ n o hn ho₁ ho₂ k
    have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hs₀ : (0:ℝ) < s := by linarith
    have hon := onset_ge hH₁ n
    have hl : loss K₀ (onset H₁ n) δ s ≤ C₁*(s:ℝ)^(-(δ/2)) := loss_power (δ:=δ) (by linarith : 0 ≤ K₀) hδ.le (by linarith) hH₁ (by omega : 2 ≤ s) hn
    have hl₀ := loss_nonneg (δ:=δ) (by linarith : 0 ≤ K₀) (by linarith : 0 ≤ onset H₁ n) s
    have hp : (s:ℝ)^(-(δ/2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs₁ (by linarith)
    have hp₀ : 0 ≤ (s:ℝ)^(-(δ/2)) := Real.rpow_nonneg hs₀.le _
    have hl₁ : loss K₀ (onset H₁ n) δ s ≤ Λ*s := by
      calc _ ≤ C₁*1 := hl.trans (mul_le_mul_of_nonneg_left hp hC₁)
        _ ≤ s := by rw [mul_one]; exact h₃
        _ ≤ _ := le_mul_of_one_le_left hs₀.le hΛ
    have hl₂ : 1 ≤ (loss K₀ (onset H₁ n) δ s*√s)^2 := by
      refine one_le_pow₀ ?_
      have a₁ : (s:ℝ)^(-(1/2):ℝ) ≤ loss K₀ (onset H₁ n) δ s := by
        calc _ ≤ (s:ℝ)^(-δ) := Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith)
          _ = (1/s)^δ := by rw [one_div,Real.inv_rpow hs₀.le,Real.rpow_neg hs₀.le]
          _ ≤ (onset H₁ n/s)^δ := Real.rpow_le_rpow (by positivity) (by gcongr) hδ.le
          _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) hK₀
      calc (1:ℝ) = (s:ℝ)^(-(1/2):ℝ)*√s := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hs₀]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right a₁ (Real.sqrt_nonneg _)
    have hs₇ : ((s^7:ℕ):ℝ)+8 ≤ (s:ℝ)^10 := by
      have : s^7+8 ≤ s^10 := by
        have e₁ : s ≤ s^7 := Nat.le_self_pow (by norm_num) s
        calc _ ≤ 2*s^7 := by omega
          _ ≤ s*s^7 := Nat.mul_le_mul_right _ (by omega)
          _ = s^8 := by ring
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast this
    obtain ⟨W,a₁,a₂⟩ := (hS n (s+1)).wave h.field (Nat.lt_succ_self s) (hR n) h.conserved hb hbi (fun i => current_field h le_rfl n i (hbi i) 0 (by norm_num)) i h₂ ho₁ ho₂ hl₀ hl₁ (le_trans (mul_le_mul_of_nonneg_right hs₇ (by positivity)) ((h₁ n hn).trans hl₂)) k
    have hks : 0 ≤ |k| * (s:ℝ) := by positivity
    refine ⟨W,a₁.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)),a₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hs₀.le) (Real.sqrt_nonneg _))⟩
    · have c₀ : 0 ≤ 16*C*b := by positivity
      have c₁ : 3*loss K₀ (onset H₁ n) δ s ≤ 3*C₁*(s:ℝ)^(-(δ/2)) := by linarith
      have c₂ : 0 ≤ (16*C*b+3*Λ)*(s:ℝ)^(-(δ/2)) := by positivity
      have c₃ : 0 ≤ (3*C₁+3*Λ)*(|k| * s) := by positivity
      linarith
    · have c₀ : 0 ≤ 16*C*b := by positivity
      linarith
  unfold chargeOf
  exact Finset.sum_induction _ (Waved η β ψ δ) (fun _ _ h₁ h₂ => Waved.add h.field h₁ h₂) (Waved.zero h.field) fun a _ => Waved.smul h.field (key a) _

theorem ph_neg (k : ℝ) (x : ℤ) : ph (-k) x = ph k (-x) := by
  unfold ph
  congr 1
  push_cast
  ring

/-- The errors in the spectral projection in terms of the frequency. -/
theorem wave_errors {S C E X v δ k' : ℝ} {s : ℕ} (hS : 1 ≤ S) (hC : 0 ≤ C) (hE : 0 < E) (hX : 0 < X) (hv : 0 < v) (hv₁ : v ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hk : |k'| ≤ v^(3/4:ℝ)) (hs₄ : (0:ℝ) < s)
    (hs₁ : √(S*(2*v)⁻¹) ≤ s) (hs₂ : (s:ℝ) ≤ 2*√(S*(2*v)⁻¹)) :
    2*(C*((s:ℝ)^(-(δ/2))+|k'| * s)/X+(2*(C*s/X)+2*E)/(2*v)⁻¹) ≤ 2*(C*(2+2*√S)/X+8*C*√S/X+4*E)*v^(δ/4) := by
  let T := (2*v)⁻¹
  have hT : 0 < T := by positivity
  have hST : T ≤ S*T := le_mul_of_one_le_left hT.le hS
  change √(S*T) ≤ s at hs₁
  change (s:ℝ) ≤ 2*√(S*T) at hs₂
  change 2*(C*((s:ℝ)^(-(δ/2))+|k'| * s)/X+(2*(C*s/X)+2*E)/T) ≤ _
  have hy : 0 < v^(δ/4) := Real.rpow_pos_of_pos hv _
  have hv' : 0 < v^(1/2:ℝ) := Real.rpow_pos_of_pos hv _
  have hTv : √(S*T) ≤ √S/v^(1/2:ℝ) := by
    rw [Real.sqrt_mul (by linarith),div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (inv_anti₀ hv (by linarith))
  have hs₆ : (s:ℝ)*v^(1/2:ℝ) ≤ 2*√S := by
    calc _ ≤ 2*(√S/v^(1/2:ℝ))*v^(1/2:ℝ) := by gcongr; exact hs₂.trans (by gcongr)
      _ = _ := by field_simp
  have e₁ : (s:ℝ)^(-(δ/2)) ≤ 2*v^(δ/4) := by
    have a₁ : ((s:ℝ))⁻¹ ≤ (2*v)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow,show 2*v = T⁻¹ by simp only [T,inv_inv],Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.mpr hT) ((Real.sqrt_le_sqrt hST).trans hs₁)
    calc _ = (((s:ℝ))⁻¹)^(δ/2) := by rw [Real.inv_rpow hs₄.le,Real.rpow_neg hs₄.le]
      _ ≤ ((2*v)^(1/2:ℝ))^(δ/2) := Real.rpow_le_rpow (by positivity) a₁ (by linarith)
      _ = 2^(δ/4)*v^(δ/4) := by
        rw [← Real.rpow_mul (by positivity),← Real.mul_rpow (by norm_num) hv.le]
        congr 1
        ring
      _ ≤ 2^(1:ℝ)*v^(δ/4) := by gcongr <;> linarith
      _ = _ := by rw [Real.rpow_one]
  have e₂ : |k'| * s ≤ 2*√S*v^(δ/4) := by
    have a₁ : v^(3/4:ℝ) = v^(1/4:ℝ)*v^(1/2:ℝ) := by rw [← Real.rpow_add hv]; norm_num
    calc _ ≤ v^(3/4:ℝ)*s := by gcongr
      _ = v^(1/4:ℝ)*(s*v^(1/2:ℝ)) := by rw [a₁]; ring
      _ ≤ v^(δ/4)*(2*√S) := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hv hv₁ (by linarith)) hs₆ (by positivity) hy.le
      _ = _ := by ring
  have e₃ : s/T ≤ 4*√S*v^(δ/4) := by
    have a₁ : v = v^(1/2:ℝ)*v^(1/2:ℝ) := by rw [← Real.rpow_add hv]; norm_num
    calc _ = 2*(v*s) := by simp only [T]; field_simp
      _ = 2*(v^(1/2:ℝ)*(s*v^(1/2:ℝ))) := by congr 1; nth_rewrite 1 [a₁]; ring
      _ ≤ 2*(v^(δ/4)*(2*√S)) := by gcongr ?_*(?_*?_); exact Real.rpow_le_rpow_of_exponent_ge hv hv₁ (by linarith)
      _ = _ := by ring
  have e₄ : 1/T ≤ 2*v^(δ/4) := by
    have a₁ : v ≤ v^(δ/4) := by
      calc _ = v^(1:ℝ) := (Real.rpow_one v).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hv hv₁ (by linarith)
    calc _ = 2*v := by simp only [T]; field_simp
      _ ≤ _ := by linarith
  calc _ = 2*(C/X*((s:ℝ)^(-(δ/2))+|k'| * s)+2*(C/X)*(s/T)+2*E*(1/T)) := by field_simp; ring
    _ ≤ 2*(C/X*(2*v^(δ/4)+2*√S*v^(δ/4))+2*(C/X)*(4*√S*v^(δ/4))+2*E*(2*v^(δ/4))) := by gcongr
    _ = _ := by field_simp; ring

/-- The projection for one open chain. The plane waves of the current on the central block are time derivatives up to an error `ζ` per site, and the primitives have the size `ξ`. -/
theorem block_mass (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) {r n : ℕ} (hr : 0 < r) (hn : r^4 ≤ n) {E k k' v ζ ξ : ℝ} (hζ : 0 ≤ ζ) (hξ : 0 ≤ ξ) (hE : 0 ≤ E) (hv : 0 < v)
    (hph : ∀ x : ℤ, ph k x = ph k' x)
    (hsignal : Signal ((G.charge q hc hp).spectrum.symm.I k) (2*v)⁻¹ E ((r^4:ℕ)*G.susceptibility q) 1 (η.HZ 0 (edges n+1)) (fieldEnergy η β ψ (edges n))
      (plane k (r^4) fun a => Kpz.Yangian.place (centralIndex n (r^4) hn a) (density η q)))
    (hw : ∀ κ : ℝ, |κ| = |k'| → ∃ W : Obs d (edges n+1),
      deviation (fieldEnergy η β ψ (edges n)) 1 (dot (η.HZ 0 (edges n+1)) W-∑ x ∈ box (edges n), waveWeight κ (n+1) (r^4) x•placeAt (η.jcur2 q) (edges n) x) ≤ ζ*√(r^4:ℕ) ∧
        deviation (fieldEnergy η β ψ (edges n)) 1 W ≤ ξ*√(r^4:ℕ)) :
    (G.charge q hc hp).spectrum.symm.currentMass k v ≤ (2*(ζ/√(G.susceptibility q)+(2*(ξ/√(G.susceptibility q))+2*E)/(2*v)⁻¹))^2 := by
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  have hχ' : 0 < √χ := Real.sqrt_pos.mpr hχ
  have hsq : √χ^2 = χ := Real.sq_sqrt hχ.le
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  have hS₀ := hψ.stationary β (edges n)
  have hH := hS₀.state
  let P (k : ℝ) := plane k (r^4) fun a => Kpz.Yangian.place (centralIndex n (r^4) hn a) (density η q)
  have hside (b : Bool) : side (P k) b = P (if b then -k else k) := by
    cases b
    · rfl
    · exact plane_adjoint _ (fun a => by rw [Kpz.Yangian.place_star,density_star η hq]) k (r^4)
  have hwave (b : Bool) : P (if b then -k else k) = ∑ x ∈ box (edges n), waveWeight (if b then -k' else k') (n+1) (r^4) x•placeAt (η.jcur2 q) (edges n) x := by
    rw [show P (if b then -k else k) = _ from plane_weight η q _ hn]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold waveWeight
    have : ph (if b then -k else k) (x-(n+1:ℕ)) = ph (if b then -k' else k') (x-(n+1:ℕ)) := by
      cases b
      · exact hph _
      · change ph (-k) _ = ph (-k') _
        rw [ph_neg,ph_neg,hph]
    rw [this]
  have key (b : Bool) := hw (if b then -k' else k') (by cases b <;> simp)
  choose W hW hW' using key
  have hmean (b : Bool) : gibbs (fieldEnergy η β ψ (edges n)) 1 (side (P k) b) = 0 := by
    rw [hside,hwave,gibbs_sum]
    exact sum_eq_zero fun x _ => by rw [gibbs_smul,current_mean hψ hc,mul_zero]
  have hL : (0:ℝ) < ((r^4:ℕ):ℝ)*χ := by positivity
  have hdiv (y z : ℝ) (hy : 0 ≤ y) (hyz : y ≤ z*√(r^4:ℕ)) : y^2/(((r^4:ℕ):ℝ)*χ) ≤ (z/√χ)^2 := by
    rw [div_le_iff₀ hL]
    calc _ ≤ (z*√(r^4:ℕ))^2 := pow_le_pow_left₀ hy hyz 2
      _ = z^2*((r^4:ℕ):ℝ) := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = _ := by rw [div_pow,hsq]; field_simp
  refine derivative_mass (realized G hc hp k) hE hS₀ hL hsignal (fun b => centered (fieldEnergy η β ψ (edges n)) 1 (W b)) (ζ:=ζ/√χ) (ξ:=ξ/√χ) (by positivity) (by positivity) (fun b => ?_) (fun b => ?_)
    (by positivity) hv.le (by field_simp; exact le_rfl)
  · have e : spinDeriv (η.HZ 0 (edges n+1)) (centered (fieldEnergy η β ψ (edges n)) 1 (W b)) = dot (η.HZ 0 (edges n+1)) (W b) := dot_centered _ _ _ _
    rw [e,dev_sq hH (by rw [gibbs_sub,dot_mean hS₀.commute,hmean b,sub_zero])]
    refine hdiv _ _ (dev_nonneg _ _ _) ?_
    rw [hside,hwave]
    exact hW b
  · rw [dev_sq hH (centered_mean hH _),dev_centered hH]
    exact hdiv _ _ (dev_nonneg _ _ _) (hW' b)

/-- The projection on a block of `s^8` sites. -/
theorem chain_mass (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) {C E k k' v : ℝ} {s : ℕ} (hs : 5 ≤ s) (hC : 0 ≤ C) (hE : 0 ≤ E) (hv : 0 < v) (hph : ∀ x : ℤ, ph k x = ph k' x)
    (hsignal : Signal ((G.charge q hc hp).spectrum.symm.I k) (2*v)⁻¹ E (((s^2)^4:ℕ)*G.susceptibility q) 1 (η.HZ 0 (edges ((s^2)^4+4*s^2+4)+1)) (fieldEnergy η β ψ (edges ((s^2)^4+4*s^2+4)))
      (plane k ((s^2)^4) fun a => Kpz.Yangian.place (centralIndex ((s^2)^4+4*s^2+4) ((s^2)^4) (by omega) a) (density η q)))
    (hw : ∀ n o : ℕ, n ≤ s^10 → s+1 ≤ o → o+s^7*s+s ≤ n → ∀ k : ℝ, ∃ W : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, waveWeight k o (s^7*s) x•placeAt (η.jcur2 q) n x) ≤ C*((s:ℝ)^(-(δ/2))+|k| * s)*√(s^7*s:ℕ) ∧ deviation (fieldEnergy η β ψ n) 1 W ≤ C*s*√(s^7*s:ℕ)) :
    (G.charge q hc hp).spectrum.symm.currentMass k v ≤ (2*(C*((s:ℝ)^(-(δ/2))+|k'| * s)/√(G.susceptibility q)+(2*(C*s/√(G.susceptibility q))+2*E)/(2*v)⁻¹))^2 := by
  have hs₄ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs₅ : 0 ≤ (s:ℝ)^(-(δ/2)) := Real.rpow_nonneg hs₄.le _
  have hr₂ : 20 ≤ s^2 := by
    calc 20 ≤ 5^2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hs 2
  have hrs : (s^2)^4 = s^7*s := by ring
  have hchain : edges ((s^2)^4+4*s^2+4) ≤ s^10 := by
    have h₁ : s^2 ≤ (s^2)^4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 20*(s^2)^4 ≤ s^10 := by
      calc _ ≤ s^2*(s^2)^4 := Nat.mul_le_mul_right _ hr₂
        _ = _ := by ring
    unfold edges
    omega
  have hsr : s ≤ s^2 := Nat.le_self_pow (by norm_num) s
  refine block_mass G hc hp hq (by positivity) (by omega) (by positivity) (by positivity) hE hv hph hsignal fun κ hκ => ?_
  have key := hw _ ((s^2)^4+4*s^2+4+1) hchain (by omega) (by
    rw [← hrs]
    unfold edges
    omega) κ
  rwa [hκ,← hrs] at key

/-- **A power bound at low frequencies.** -/
theorem Waved.suppressed (h : Waved η β ψ δ q) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) : Suppressed (G.charge q hc hp).spectrum.symm (δ/2) := by
  obtain ⟨S,E,hS,hE,hsig⟩ := chain_signal G hc hp hq
  obtain ⟨C,hC,hw⟩ := h
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  have hχ' : 0 < √χ := Real.sqrt_pos.mpr hχ
  have hsq : √χ^2 = χ := Real.sq_sqrt hχ.le
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (((tendsto_pow_atTop (two_ne_zero)).eventually (hsig 4 le_rfl)).and hw)
  let C₅ := 2*(C*(2+2*√S)/√χ+8*C*√S/√χ+4*E)
  have hC₅ : 0 ≤ C₅ := by positivity
  refine suppressed_of_small (v₀:=(2*((s₀:ℝ)+5)^2)⁻¹) (C:=C₅^2) (by linarith) (by linarith) (by positivity) (by positivity) fun k k' v hph hv hv₀ hv₁ hk => ?_
  let T := (2*v)⁻¹
  have hT : 0 < T := by positivity
  have hTT : ((s₀:ℝ)+5)^2 ≤ T := by
    refine le_inv_of_le_inv₀ (by positivity) ?_
    calc _ ≤ 2*(2*((s₀:ℝ)+5)^2)⁻¹ := mul_le_mul_of_nonneg_left hv₀ (by norm_num)
      _ = _ := by field_simp
  have hST : T ≤ S*T := le_mul_of_one_le_left hT.le hS
  have hroot₁ : (s₀:ℝ)+5 ≤ √(S*T) := Real.le_sqrt_of_sq_le (hTT.trans hST)
  let s := ⌈√(S*T)⌉₊
  have hs₁ : √(S*T) ≤ s := Nat.le_ceil _
  have hs₂ : (s:ℝ) ≤ 2*√(S*T) := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (S*T))
    have h₀ : (0:ℝ) ≤ s₀ := Nat.cast_nonneg _
    linarith
  have hs₃ : s₀+5 ≤ s := by
    have : ((s₀+5:ℕ):ℝ) ≤ s := by push_cast; linarith
    exact_mod_cast this
  have hs₄ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  obtain ⟨t₁,t₂⟩ := hs₀ s (by omega)
  have hr₁ : S*T ≤ (s^2:ℕ) := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs₁ 2
    rw [Real.sq_sqrt (by positivity)] at this
    push_cast
    exact this
  have hm := chain_mass G hc hp hq (by omega : 5 ≤ s) hC hE.le hv hph (t₁ ((s^2)^4+4*s^2+4) le_rfl k T hT hr₁) t₂
  have e₅ := wave_errors hS hC hE hχ' hv hv₁ hδ hδ' hk hs₄ hs₁ hs₂
  have e₆ : 0 ≤ 2*(C*((s:ℝ)^(-(δ/2))+|k'| * s)/√χ+(2*(C*s/√χ)+2*E)/(2*v)⁻¹) := by positivity
  refine (hm.trans (pow_le_pow_left₀ e₆ e₅ 2)).trans_eq ?_
  rw [mul_pow,← Real.rpow_natCast (v^(δ/4)),← Real.rpow_mul hv.le]
  congr 2
  push_cast
  ring

end Kpz.ThermalOrder
