import Kpz.ThermalOrder.ChainSignal
import Kpz.ThermalOrder.Reach
import Kpz.ThermalOrder.Products
import Kpz.ThermalCorrected.PairErasure
import Kpz.ThermalTransport.CurrentVariance
import Kpz.ThermalTransport.TestPacket

/-!
# The low-frequency weight of a current

A current that is nearly a time derivative has little spectral weight near frequency zero. The bound is uniform in small wave numbers.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.CurrentBound Kpz.ThermalCurrent
open Kpz.ThermalTransport.timeSum Kpz.ThermalTransport.Weighted Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology Kronecker

/-- A bound on the low-frequency weight from an approximate primitive of the current. -/
theorem derivative_mass {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H₀ H J : M ι} {β L T D k ζ ξ w : ℝ} {X : Spectrum} (F : Realization (X.I k)) (hD : 0 ≤ D) (hS : Stationary H₀ H) (hL : 0 < L)
    (hi : Signal (X.I k) T D L β H₀ H J) (B : Bool → M ι) (hζ : 0 ≤ ζ) (hξ : 0 ≤ ξ)
    (hz : ∀ b, (gibbs H β ((spinDeriv H₀ (B b)-side J b)ᴴ*(spinDeriv H₀ (B b)-side J b))).re/L ≤ ζ^2) (hb : ∀ b, (gibbs H β ((B b)ᴴ*B b)).re/L ≤ ξ^2)
    (hT : 0 < T) (hw : 0 ≤ w) (htw : T*w ≤ 1/2) : X.currentMass k w ≤ (2*(ζ+(2*ξ+2*D)/T))^2 := by
  have hH := hS.state
  let P := dualWave H β L
  let R := hi.probe F hS.energy hH hS.commute.symm hL
  have hneg (X : M ι) : spinDeriv H₀ (-X) = -spinDeriv H₀ X := by
    rw [spinDeriv,spinDeriv,Matrix.mul_neg,Matrix.neg_mul,← smul_neg]
    congr 1
    abel
  let W : Transported R :=
    { b := P (-B false,-B true)
      z := P (J+spinDeriv H₀ (-B false),Jᴴ+spinDeriv H₀ (-B true))
      y := P (spinDeriv H₀ (-B false),spinDeriv H₀ (-B true))
      derivative := dual_derivative hS.commute.symm β L _ _
      error := by
        change ‖P (spinDeriv H₀ (-B false),spinDeriv H₀ (-B true))-(P (J+spinDeriv H₀ (-B false),Jᴴ+spinDeriv H₀ (-B true))-P (J,Jᴴ))‖ ≤ _
        have e : P (J+spinDeriv H₀ (-B false),Jᴴ+spinDeriv H₀ (-B true)) = P (J,Jᴴ)+P (spinDeriv H₀ (-B false),spinDeriv H₀ (-B true)) := by
          rw [← map_add]
          rfl
        rw [e,add_sub_cancel_left,sub_self,norm_zero]
        positivity }
  have hsq (X Y : M ι) : gibbs H β ((X+spinDeriv H₀ (-Y))ᴴ*(X+spinDeriv H₀ (-Y))) = gibbs H β ((spinDeriv H₀ Y-X)ᴴ*(spinDeriv H₀ Y-X)) := by
    rw [hneg,show X+-spinDeriv H₀ Y = -(spinDeriv H₀ Y-X) by abel,conjTranspose_neg,neg_mul_neg]
  have hsb (Y : M ι) : gibbs H β ((-Y)ᴴ*(-Y)) = gibbs H β (Yᴴ*Y) := by rw [conjTranspose_neg,neg_mul_neg]
  have h₁ := W.projection hD hT hw htw
  have h₂ : ‖W.z‖ ≤ ζ := dual_bound hH β hL _ _ hζ (by rw [hsq]; exact hz false) (by rw [hsq]; exact hz true)
  have h₃ : ‖W.b‖ ≤ ξ := dual_bound hH β hL _ _ hξ (by rw [hsb]; exact hb false) (by rw [hsb]; exact hb true)
  have h₄ := (timeSum.norm_le R.group hT.le W.z).trans (mul_le_mul_of_nonneg_left h₂ hT.le)
  rw [mass_of_projection F]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h₅ : T*‖F.P (Set.Icc (-w) w) F.x‖ ≤ T*(2*(ζ+(2*ξ+2*D)/T)) := by
    have e : T*(2*(ζ+(2*ξ+2*D)/T)) = 2*(T*ζ+2*ξ+2*D) := by field_simp; ring
    rw [e]
    exact h₁.trans (by linarith)
  exact le_of_mul_le_mul_left h₅ hT

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {q : One d}

/-- The weights of a plane wave on a block of `N` sites. -/
def waveWeight (k : ℝ) (o N : ℕ) (x : ℤ) : ℂ := if (o:ℤ) ≤ x ∧ x < o+N then ph k (x-o) else 0

theorem waveWeight_norm (k : ℝ) (o N : ℕ) (x : ℤ) : ‖waveWeight k o N x‖ ≤ 1 := by
  unfold waveWeight
  split
  · rw [norm_ph]
  · rw [norm_zero]
    exact zero_le_one

theorem waveWeight_support {k : ℝ} {o N : ℕ} {x : ℤ} (h : waveWeight k o N x ≠ 0) : (o:ℤ) ≤ x ∧ x < o+N := by
  by_contra hc
  exact h (ite_eq_right hc)

theorem waveWeight_total (k : ℝ) (o N : ℕ) (s : Finset ℤ) : ∑ x ∈ s, ‖waveWeight k o N x‖^2 ≤ N := by
  calc _ ≤ ∑ x ∈ s, if x ∈ Ico (o:ℤ) (o+N) then (1:ℝ) else 0 := by
        refine sum_le_sum fun x _ => ?_
        split
        · exact pow_le_one₀ (norm_nonneg _) (waveWeight_norm k o N x)
        · rename_i h
          rw [waveWeight,ite_eq_right (by simpa [mem_Ico] using h),norm_zero]
          norm_num
    _ = ((s ∩ Ico (o:ℤ) (o+N)).card:ℝ) := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
    _ ≤ ((Ico (o:ℤ) (o+N)).card:ℝ) := by exact_mod_cast card_le_card inter_subset_right
    _ = N := by simp

theorem waveWeight_change (k : ℝ) (o N : ℕ) (s : Finset ℤ) : ∑ x ∈ s, ‖waveWeight k o N x-waveWeight k o N (x-1)‖^2 ≤ N*k^2+2 := by
  have hone : ‖ph k 1-1‖ ≤ |k| := by
    have h := ph_sub_le k 0 1
    have h₀ : ph 0 1 = 1 := by simp [ph]
    rwa [h₀,sub_zero,Int.cast_one,abs_one,mul_one] at h
  have hpoint (x : ℤ) : ‖waveWeight k o N x-waveWeight k o N (x-1)‖^2 ≤ (if x ∈ Ico (o:ℤ) (o+N) then k^2 else 0)+((if x = o then 1 else 0)+if x = o+N then 1 else 0) := by
    by_cases h₁ : x = o
    · have : waveWeight k o N (x-1) = 0 := ite_eq_right (by omega)
      rw [this,sub_zero,ite_eq_left h₁]
      have e₁ := pow_le_one₀ (n:=2) (norm_nonneg _) (waveWeight_norm k o N x)
      have e₂ : (0:ℝ) ≤ if x ∈ Ico (o:ℤ) (o+N) then k^2 else 0 := by split <;> positivity
      have e₃ : (0:ℝ) ≤ if x = o+N then 1 else 0 := by split <;> norm_num
      linarith
    by_cases h₂ : x = o+N
    · have : waveWeight k o N x = 0 := ite_eq_right (by omega)
      rw [this,zero_sub,norm_neg,ite_eq_right h₁,ite_eq_left h₂]
      have e₁ := pow_le_one₀ (n:=2) (norm_nonneg _) (waveWeight_norm k o N (x-1))
      have e₂ : (0:ℝ) ≤ if x ∈ Ico (o:ℤ) (o+N) then k^2 else 0 := by split <;> positivity
      linarith
    rw [ite_eq_right h₁,ite_eq_right h₂,add_zero,add_zero]
    by_cases h₃ : (o:ℤ) ≤ x ∧ x < o+N
    · rw [ite_eq_left (mem_Ico.mpr h₃),waveWeight,waveWeight,ite_eq_left h₃,ite_eq_left (by omega),show x-(o:ℤ) = (x-1-o)+1 by ring,Kpz.ThermalTransport.Test.ph_add',← mul_sub_one,norm_mul,norm_ph,one_mul,← sq_abs k]
      exact pow_le_pow_left₀ (norm_nonneg _) hone 2
    · rw [ite_eq_right (by simpa [mem_Ico] using h₃),waveWeight,waveWeight,ite_eq_right h₃,ite_eq_right (by omega),sub_zero,norm_zero]
      norm_num
  refine (sum_le_sum fun x _ => hpoint x).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_ite_eq',sum_ite_eq']
  have h₁ : (((s.filter fun x => x ∈ Ico (o:ℤ) (o+N)).card:ℕ):ℝ) ≤ N := by
    have := card_le_card (show s.filter (fun x => x ∈ Ico (o:ℤ) (o+N)) ⊆ Ico (o:ℤ) (o+N) from fun x hx => (mem_filter.mp hx).2)
    rw [Int.card_Ico] at this
    have : (s.filter fun x => x ∈ Ico (o:ℤ) (o+N)).card ≤ N := by omega
    exact_mod_cast this
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg k)
  have h₃ : (if (o:ℤ) ∈ s then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  have h₄ : (if (o:ℤ)+N ∈ s then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  linarith

theorem place_current (η : Bond d) (q : One d) {n : ℕ} (i : Fin n) : Kpz.Yangian.place i (density η q) = placeAt (η.jcur2 q) n i.val := by
  rw [Kpz.Yangian.place_apply,density_eq,placeAt,ite_eq_left (by omega)]
  rfl

/-- The plane wave of the current as a weighted sum over the chain. -/
theorem plane_weight (η : Bond d) (q : One d) (k : ℝ) {N n : ℕ} (hn : N ≤ n) :
    plane k N (fun a => Kpz.Yangian.place (centralIndex n N hn a) (density η q)) = ∑ x ∈ box (edges n), waveWeight k (n+1) N x•placeAt (η.jcur2 q) (edges n) x := by
  have hv (a : ℕ) (ha : a < N) : ((centralIndex n N hn a).val:ℤ) = ((n+1:ℕ):ℤ)+a := by
    simp only [centralIndex]
    omega
  have h (a : ℕ) (ha : a < N) : ph k a•Kpz.Yangian.place (centralIndex n N hn a) (density η q) = waveWeight k (n+1) N (((n+1:ℕ):ℤ)+a)•placeAt (η.jcur2 q) (edges n) (((n+1:ℕ):ℤ)+a) := by
    rw [place_current,hv a ha,waveWeight,ite_eq_left (by omega),add_sub_cancel_left]
  rw [plane,sum_congr rfl fun a ha => h a (mem_range.mp ha)]
  refine sum_bij_ne_zero (fun a _ _ => ((n+1:ℕ):ℤ)+a) (fun a ha _ => ?_) (fun a _ _ b _ _ h => by omega) (fun x _ hx => ?_) (fun a ha _ => rfl)
  · have := mem_range.mp ha
    refine mem_Icc.mpr ⟨by omega,?_⟩
    unfold edges
    push_cast
    omega
  · have hs := waveWeight_support (left_ne_zero_of_smul hx)
    have e : ((n+1:ℕ):ℤ)+((x-(n+1:ℕ)).toNat:ℕ) = x := by omega
    exact ⟨(x-(n+1:ℕ)).toNat,mem_range.mpr (by omega),by rw [e]; exact hx,e⟩

/-- The weight of the current at small frequencies vanishes uniformly at small wave numbers. -/
theorem Smooth.mass (h : Smooth η β ψ q) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w k : ℝ, 0 < w → w ≤ w₀ → |k| ≤ A*w → (G.charge q hc hp).spectrum.symm.currentMass k w ≤ ε := by
  obtain ⟨S,D,hS,hD,hsig⟩ := chain_signal G hc hp hq
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  have hχ' : 0 < √χ := Real.sqrt_pos.mpr hχ
  have hε' : 0 < √ε := Real.sqrt_pos.mpr hε
  let ε₁ := √ε*√χ/(4*(1+4*S))
  have hε₁ : 0 < ε₁ := by positivity
  have hAS : 0 < A*S := by positivity
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp ((hsig 4 le_rfl).and (h 5 3 ε₁ (2*(A*S)+2) hε₁ (by positivity)))
  let T₀ := (r₀:ℝ)+20+8*D/√ε
  have hT₀ : 0 < T₀ := by positivity
  refine ⟨(2*T₀)⁻¹,by positivity,fun w k hw hw₀ hk => ?_⟩
  let T := (2*w)⁻¹
  have hT : 0 < T := by positivity
  have hTT : T₀ ≤ T := by
    refine le_inv_of_le_inv₀ (by positivity) ?_
    calc _ ≤ 2*(2*T₀)⁻¹ := mul_le_mul_of_nonneg_left hw₀ (by norm_num)
      _ = _ := by field_simp
  let r := ⌈S*T⌉₊
  have hr₁ : S*T ≤ r := Nat.le_ceil _
  have hST : T ≤ S*T := le_mul_of_one_le_left hT.le hS
  have hD' : 0 ≤ 8*D/√ε := by positivity
  have hr₀' : (0:ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hT₁ : (r₀:ℝ)+20+8*D/√ε ≤ T := hTT
  have hr₂ : (r:ℝ) ≤ 2*(S*T) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ S*T by positivity)
    have h₂ : (1:ℝ) ≤ S*T := by linarith
    linarith
  have hr₃ : r₀ ≤ r := by
    have : (r₀:ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hr₄ : 20 ≤ r := by
    have : ((20:ℕ):ℝ) ≤ r := by push_cast; linarith
    exact_mod_cast this
  have hr₅ : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨s₁,s₂⟩ := hr₀ r hr₃
  let n := r^4+4*r+4
  have hn : r^4 ≤ n := by omega
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  have hS₀ := hψ.stationary β (edges n)
  have hH := hS₀.state
  have hsignal := s₁ n le_rfl k T hT hr₁
  let P (k : ℝ) := plane k (r^4) fun a => Kpz.Yangian.place (centralIndex n (r^4) hn a) (density η q)
  have hside (b : Bool) : side (P k) b = P (if b then -k else k) := by
    cases b
    · rfl
    · exact plane_adjoint _ (fun a => by rw [Kpz.Yangian.place_star,density_star η hq]) k (r^4)
  have hchain : edges n ≤ r^5 := by
    have h₁ : r ≤ r^4 := Nat.le_self_pow (by norm_num) r
    have h₂ : 20*r^4 ≤ r^5 := by
      calc _ ≤ r*r^4 := Nat.mul_le_mul_right _ hr₄
        _ = _ := by ring
    unfold edges
    omega
  have hk' (b : Bool) : (if b then -k else k)^2 = k^2 := by cases b <;> simp
  have hbound : ((r^4:ℕ):ℝ)*k^2+2 ≤ (2*(A*S)+2)^2*(r:ℝ)^3 := by
    have h₁ : |k| * r ≤ A*S := by
      calc _ ≤ A*w*(2*(S*T)) := mul_le_mul hk hr₂ hr₅.le (by positivity)
        _ = _ := by simp only [T]; field_simp
    have h₂ : k^2*(r:ℝ)^2 ≤ (A*S)^2 := by
      rw [← sq_abs k,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h₁ 2
    have h₃ : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
    push_cast
    calc _ = (r:ℝ)^2*(k^2*(r:ℝ)^2)+2 := by ring
      _ ≤ (r:ℝ)^2*(A*S)^2+2*(r:ℝ)^2 := add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by linarith)
      _ ≤ (2*(A*S)+2)^2*(r:ℝ)^2 := by nlinarith [mul_pos hAS (pow_pos hr₅ 2),sq_nonneg (A*S),mul_nonneg (sq_nonneg (A*S)) (sq_nonneg (r:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)) (sq_nonneg _)
  have key (b : Bool) := s₂ (edges n) (waveWeight (if b then -k else k) (n+1) (r^4)) hchain (waveWeight_norm _ _ _) (fun x hx => by
      have := waveWeight_support hx
      unfold edges
      push_cast at this ⊢
      have h₁ : (r:ℤ) ≤ (r:ℤ)^4 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
      constructor <;> simp only [n] at * <;> push_cast at * <;> omega) ((waveWeight_total _ _ _ _).trans_eq (by push_cast; rfl))
    (fun s => (waveWeight_change _ _ _ s).trans (by rw [hk' b]; exact hbound))
  choose W hW hW' _ _ using key
  have hroot : √((r:ℝ)^(3+1)) = r^2 := by rw [show (r:ℝ)^(3+1) = (r^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hroot' : √((r:ℝ)^(3+2)) ≤ r^3 := Real.sqrt_le_iff.mpr ⟨by positivity,by rw [← pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)⟩
  have hmean (b : Bool) : gibbs (fieldEnergy η β ψ (edges n)) 1 (side (P k) b) = 0 := by
    rw [hside,show P (if b then -k else k) = _ from plane_weight η q _ hn,gibbs_sum]
    exact sum_eq_zero fun x _ => by rw [gibbs_smul,current_mean hψ hc,mul_zero]
  have hL : (0:ℝ) < ((r^4:ℕ):ℝ)*χ := by positivity
  have hsq : √χ^2 = χ := Real.sq_sqrt hχ.le
  have hm := derivative_mass (realized G hc hp k) hD.le hS₀ hL hsignal (fun b => centered (fieldEnergy η β ψ (edges n)) 1 (W b)) (ζ:=ε₁/√χ) (ξ:=ε₁*r/√χ) (by positivity) (by positivity) (fun b => ?_) (fun b => ?_)
    hT hw.le (by simp only [T]; field_simp; exact le_rfl)
  · refine hm.trans ?_
    have h₁ : (2*(ε₁*r/√χ)+2*D)/T ≤ 4*S*(ε₁/√χ)+√ε/4 := by
      rw [div_le_iff₀ hT]
      have e₁ : 2*(ε₁*r/√χ) ≤ 4*S*(ε₁/√χ)*T := by
        calc _ = 2*(ε₁/√χ)*r := by ring
          _ ≤ 2*(ε₁/√χ)*(2*(S*T)) := mul_le_mul_of_nonneg_left hr₂ (by positivity)
          _ = _ := by ring
      have e₂ : 2*D ≤ √ε/4*T := by
        have : 8*D/√ε ≤ T := by linarith
        rw [div_le_iff₀ hε'] at this
        linarith
      linarith
    have h₂ : ε₁/√χ*(1+4*S) = √ε/4 := by simp only [ε₁]; field_simp
    have h₃ : 2*(ε₁/√χ+(2*(ε₁*r/√χ)+2*D)/T) ≤ √ε := by linarith
    calc _ ≤ √ε^2 := pow_le_pow_left₀ (by positivity) h₃ 2
      _ = ε := Real.sq_sqrt hε.le
  · have e : spinDeriv (η.HZ 0 (edges n+1)) (centered (fieldEnergy η β ψ (edges n)) 1 (W b)) = dot (η.HZ 0 (edges n+1)) (W b) := dot_centered _ _ _ _
    rw [e,dev_sq hH (by rw [gibbs_sub,dot_mean hS₀.commute,hmean b,sub_zero]),div_le_iff₀ hL]
    have h₁ : deviation (fieldEnergy η β ψ (edges n)) 1 (dot (η.HZ 0 (edges n+1)) (W b)-side (P k) b) ≤ ε₁*r^2 := by
      rw [hside,show P (if b then -k else k) = _ from plane_weight η q _ hn]
      exact (hW b).trans_eq (by rw [hroot])
    calc _ ≤ (ε₁*r^2)^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) h₁ 2
      _ = _ := by
        rw [div_pow,hsq]
        push_cast
        field_simp
  · rw [dev_sq hH (centered_mean hH _),dev_centered hH,div_le_iff₀ hL]
    calc _ ≤ (ε₁*r^3)^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) ((hW' b).trans (mul_le_mul_of_nonneg_left hroot' hε₁.le)) 2
      _ = _ := by
        rw [div_pow,hsq]
        push_cast
        field_simp

end Kpz.ThermalOrder
