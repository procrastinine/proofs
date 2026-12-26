import Kpz.ThermalCorrected.PlaneView
import Kpz.ThermalOrder.Fields

/-!
# The current of an open chain in a state with a field

The correlation of a plane wave of the current in the middle of a long open chain is compared with the spectral measure of the infinite chain. The state can contain a conserved field, although the
interaction alone generates the time evolution. The comparison uses that an evolved bond acts, up to a small error, only on the sites that the propagation has reached, and that the expectations of
operators far from the ends hardly depend on the length of the chain.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.CurrentBound
open Kpz.Yangian (One Two)
open Kpz.Yangian.Periodic (separation outside)
open scoped Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {J : Two d}

/-- The evolved bond can be replaced by its evolution with the interaction near the bond. -/
theorem probe_error (hψ : Admissible η ψ) {n r : ℕ} (j : Fin n) (hr : 1+r ≤ n) {K t : ℝ} (hk : 0 < K) (hK : 4*‖η.h‖ ≤ K) (ht : 0 ≤ t) (hv : speedFor K*t ≤ r) (A : Obs d (n+1)) :
    ‖gibbs (fieldEnergy η β ψ n) 1 (A*evo (η.HZ 0 (n+1)) t (Kpz.Yangian.place j J))-gibbs (fieldEnergy η β ψ n) 1 (A*probeAt η J j r t)‖ ≤ ‖A‖*(‖toCfg J‖*(3/4)^r) := by
  rw [← gibbs_sub,← mul_sub]
  refine (norm_gibbs_le _ _ _ (hψ.exponent β n)).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  rw [HZ_all]
  refine ((supported_place J j).truncate hk hK hr ht).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (norm_place J j) (cone_decay hv) (by positivity) (norm_nonneg _)

theorem Supported.after {n w p : ℕ} {i : Fin (n+1)} {A : Obs d (n+1)} (h : SupportedAt i w A) (hp : p+w ≤ i.val) : After p A :=
  h.mono fun k hk => by simp only [offset]; omega

theorem Supported.before {n w p : ℕ} {i : Fin (n+1)} {A : Obs d (n+1)} (h : SupportedAt i w A) (hp : i.val+w < p) : Before p A :=
  h.mono fun k hk => by simp only [offset]; omega

/-- The correlations of two bonds far from the ends of an open chain are close to those of the infinite chain. -/
theorem pair_bulk (G : GibbsLimit η β ψ) (hJ : Jᴴ = J) (hz : ∀ n, ∀ i : Fin n, gibbs (fieldEnergy η β ψ n) 1 (Kpz.Yangian.place i J) = 0) :
    ∃ S C ρ : ℝ, 0 < S ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (r n : ℕ) (i j : Fin n), 4*r+4 ≤ i.val → i.val+(4*r+4) ≤ n → 4*r+4 ≤ j.val → j.val+(4*r+4) ≤ n → ∀ t : ℝ, 0 ≤ t → S*t ≤ r →
      ‖gibbs (fieldEnergy η β ψ n) 1 (Kpz.Yangian.place i J*evo (η.HZ 0 (n+1)) t (Kpz.Yangian.place j J))-G.bondPair J J t ((j.val:ℤ)-i.val)‖ ≤ C*ρ^r := by
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hB := B.change_pos
  have hq := B.qpos
  let K := max 1 (4*‖η.h‖)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  let ρ := max (3/4) B.q⁻¹
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨speedFor K,(2+2*B.change)*‖toCfg J‖^2+1,ρ,speedFor_pos hK,by positivity,hρ,max_lt (by norm_num) (inv_lt_one_of_one_lt₀ B.rate),fun r n i j hi hi' hj hj' t ht hv => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub (G.tendsto_fieldPair J J t ((j.val:ℤ)-i.val))).norm ?_
  filter_upwards [eventually_ge_atTop (2*n)] with N hN
  let a : Fin (edges N) := middle N
  let b : Fin (edges N) := ⟨N+1-i.val+j.val,by unfold edges; omega⟩
  have ha : a.val = N+1-i.val+i.val := by simp only [a,middle]; omega
  have hb : (b.val:ℤ) = (N:ℤ)+1+((j.val:ℤ)-i.val) := by simp only [b]; omega
  have ho : N+1-i.val+(n+1) ≤ edges N+1 := by unfold edges; omega
  rw [fieldPair_eq η β t ψ J J hJ _ b hb,connected,hz,zero_mul,sub_zero]
  let P := Kpz.Yangian.place i J*probeAt η J j r t
  let Q := Kpz.Yangian.place a J*probeAt η J b r t
  have hPQ : Kpz.Rows.padL d 0 (edges N+1) (N+1-i.val) (n+1) P = Q := by
    rw [Kpz.Rows.padL_mul ho,Kpz.Yangian.pad_place ho i a ha,pad_probeAt η J t ho j b rfl (by omega) (by omega)]
  have hs₁ := supported_place J a
  have hs₂ := probeAt_support η J b r t
  have h₁ : After (N+1-i.val+3*r+2) Q := (Supported.after hs₁ (by simp only [Fin.val_castSucc]; omega)).mul (Supported.after hs₂ (by simp only [Fin.val_castSucc,b]; omega))
  have h₂ : Before (N+1-i.val+n-3*r) Q := (Supported.before hs₁ (by simp only [Fin.val_castSucc]; omega)).mul (Supported.before hs₂ (by simp only [Fin.val_castSucc,b]; omega))
  have hQ : ‖Q‖ ≤ ‖toCfg J‖^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_place J a) (probeAt_norm η J b r t) (norm_nonneg _) (norm_nonneg _))
  have h₃ := compare_fields η G.conserved G.real B le_rfl ho P Q hPQ h₁ h₂ (by unfold edges; omega) (t:=r) (by omega) (by omega)
  have h₄ : ‖gibbs (fieldEnergy η β ψ n) 1 P-gibbs (fieldEnergy η β ψ (edges N)) 1 Q‖ ≤ 2*B.change*‖toCfg J‖^2*ρ^r := by
    have e : (B.q⁻¹)^r*B.q^r = 1 := by rw [← mul_pow,inv_mul_cancel₀ hq.ne',one_pow]
    calc _ = ‖gibbs (fieldEnergy η β ψ n) 1 P-gibbs (fieldEnergy η β ψ (edges N)) 1 Q‖*B.q^r*(B.q⁻¹)^r := by rw [mul_assoc,mul_comm (B.q^r),e,mul_one]
      _ ≤ 2*B.change*‖Q‖*(B.q⁻¹)^r := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ ≤ _ := by
        have := pow_le_pow_left₀ (by positivity) (le_max_right (3/4:ℝ) B.q⁻¹) r
        gcongr
  have h₅ {m : ℕ} (x y : Fin m) (hm : 1+r ≤ m) := (probe_error (β:=β) (J:=J) hψ y hm hK (le_max_right _ _) ht hv (Kpz.Yangian.place x J)).trans
    (show _ ≤ ‖toCfg J‖^2*ρ^r by
      have k₁ := norm_place J x
      have k₂ := pow_le_pow_left₀ (by norm_num) (le_max_left (3/4:ℝ) B.q⁻¹) r
      calc _ ≤ ‖toCfg J‖*(‖toCfg J‖*ρ^r) := by gcongr
        _ = _ := by ring)
  have h₆ := h₅ i j (by omega)
  have h₇ := h₅ a b (by unfold edges; omega)
  have h₈ := norm_sub_le_norm_sub_add_norm_sub (gibbs (fieldEnergy η β ψ n) 1 (Kpz.Yangian.place i J*evo (η.HZ 0 (n+1)) t (Kpz.Yangian.place j J))) (gibbs (fieldEnergy η β ψ n) 1 P)
    (gibbs (fieldEnergy η β ψ (edges N)) 1 (Kpz.Yangian.place a J*evo (η.HZ 0 (edges N+1)) t (Kpz.Yangian.place b J)))
  have h₉ := norm_sub_le_norm_sub_add_norm_sub (gibbs (fieldEnergy η β ψ n) 1 P) (gibbs (fieldEnergy η β ψ (edges N)) 1 Q)
    (gibbs (fieldEnergy η β ψ (edges N)) 1 (Kpz.Yangian.place a J*evo (η.HZ 0 (edges N+1)) t (Kpz.Yangian.place b J)))
  rw [norm_sub_rev] at h₇
  have h₁₀ : 0 ≤ ρ^r := by positivity
  refine h₈.trans ((add_le_add h₆ (h₉.trans (add_le_add h₄ h₇))).trans ?_)
  linarith

/-- The correlation of two bonds of the infinite chain decreases exponentially with their distance as long as the distance is much larger than the time. -/
theorem pair_decay (G : GibbsLimit η β ψ) (hJ : Jᴴ = J) (hz : ∀ n, ∀ i : Fin n, gibbs (fieldEnergy η β ψ n) 1 (Kpz.Yangian.place i J) = 0) :
    ∃ S C θ : ℝ, 0 < S ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ (r : ℕ) (t : ℝ), 1 ≤ r → 0 ≤ t → S*t ≤ r → ∀ x : ℤ, 32*r ≤ x.natAbs → ‖G.bondPair J J t x‖ ≤ C*θ^r*θ^x.natAbs := by
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  obtain ⟨A,κ,hA,hκ,hd⟩ := decorrelation η β hψ
  let K := max 1 (4*‖η.h‖)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  let l := Real.log (4/3)
  have hl : 0 < l := Real.log_pos (by norm_num)
  let c := min (κ/2) (l/4)
  have hc : 0 < c := by positivity
  refine ⟨speedFor K,(4/3+A)*‖toCfg J‖^2,Real.exp (-(c/2)),speedFor_pos hK,by positivity,Real.exp_pos _,(Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero,fun r t hr ht hv x hx => ?_⟩
  let m := x.natAbs/4
  have hm : 4*m ≤ x.natAbs := Nat.mul_div_le _ _
  have hm' : x.natAbs ≤ 4*m+3 := by simp only [m]; omega
  have hrm : r ≤ m := by omega
  have hvm : speedFor K*t ≤ m := hv.trans (by exact_mod_cast hrm)
  let y : ℝ := x.natAbs
  have hy₃₂ : 32 ≤ y := by
    have : 32 ≤ x.natAbs := by omega
    simp only [y]
    exact_mod_cast this
  have hmy : 4*(m:ℝ) ≤ y := by simp only [y]; exact_mod_cast hm
  have hmy' : y ≤ 4*(m:ℝ)+3 := by simp only [y]; exact_mod_cast hm'
  have hfar : (3/4:ℝ)^m ≤ 4/3*Real.exp (-(c*y)) := by
    have e₁ : (3/4:ℝ)^m = Real.exp (-(l*m)) := by
      rw [show -(l*m) = m*(-l) by ring,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]
      norm_num
    have e₂ : (4/3:ℝ) = Real.exp l := (Real.exp_log (by norm_num)).symm
    rw [e₁,e₂,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have k₁ : c*y ≤ l/4*y := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    nlinarith
  have hstate {b : ℝ} (hb : y/2 ≤ b) : Real.exp (-(κ*b)) ≤ Real.exp (-(c*y)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc _ ≤ κ/2*y := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ = κ*(y/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hκ.le
  have hpow : Real.exp (-(c*y)) ≤ Real.exp (-(c/2))^r*Real.exp (-(c/2))^x.natAbs := by
    rw [← pow_add,← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h₁ : ((r+x.natAbs:ℕ):ℝ) ≤ 2*y := by
      have : r+x.natAbs ≤ 2*x.natAbs := by omega
      simp only [y]
      exact_mod_cast this
    nlinarith
  refine le_trans (le_of_tendsto (G.tendsto_fieldPair J J t x).norm ?_) ((mul_le_mul_of_nonneg_left hpow (show 0 ≤ (4/3+A)*‖toCfg J‖^2 by positivity)).trans_eq (by ring))
  filter_upwards [eventually_ge_atTop (4*x.natAbs)] with N hN
  let a : Fin (edges N) := middle N
  let b : Fin (edges N) := ⟨((N:ℤ)+1+x).toNat,by unfold edges; omega⟩
  have hb : (b.val:ℤ) = (N:ℤ)+1+x := by simp only [b]; omega
  have ha : a.val = N+1 := rfl
  rw [fieldPair_eq η β t ψ J J hJ x b hb,connected,hz,zero_mul,sub_zero]
  have h₁ := probe_error (β:=β) (J:=J) hψ b (r:=m) (by unfold edges; omega) hK (le_max_right _ _) ht hvm (Kpz.Yangian.place a J)
  have hs₁ := supported_place J a
  have hs₂ := probeAt_support η J b m t
  have n₁ := norm_place J a
  have n₂ := probeAt_norm η J b m t
  have h₂ : ‖gibbs (fieldEnergy η β ψ (edges N)) 1 (Kpz.Yangian.place a J*probeAt η J b m t)‖ ≤ A*Real.exp (-(c*y))*‖toCfg J‖^2 := by
    have fin {b' : ℝ} (hb' : y/2 ≤ b') : A*Real.exp (-(κ*b'))*‖toCfg J‖*‖toCfg J‖ ≤ A*Real.exp (-(c*y))*‖toCfg J‖^2 := by
      calc _ = A*Real.exp (-(κ*b'))*‖toCfg J‖^2 := by ring
        _ ≤ _ := by
          have := hstate hb'
          gcongr
    rcases le_total 0 x with hx₀ | hx₀
    · have hxy : y = x := by simp only [y]; rw [← Int.cast_natCast,Int.natAbs_of_nonneg hx₀]
      have hba : (b.val:ℝ) = N+1+x := by exact_mod_cast hb
      have k₁ : Avoid (fun k => (N:ℝ)+2 < (k.val:ℝ)) (Kpz.Yangian.place a J) := hs₁.mono fun k hk => by
        have : N+2 < k.val := by exact_mod_cast hk
        simp only [offset,Fin.val_castSucc]
        omega
      have k₂ : Avoid (fun k => (k.val:ℝ) < (b.val:ℝ)-1-m) (probeAt η J b m t) := hs₂.mono fun k hk => by
        have : k.val+1+m < b.val := by
          have : (k.val:ℝ)+1+m < b.val := by linarith
          exact_mod_cast this
        simp only [offset,Fin.val_castSucc]
        omega
      have h₃ := hd _ _ _ _ _ (by rw [hba,← hxy]; linarith) k₁ k₂
      rw [connected,hz,zero_mul,sub_zero] at h₃
      refine h₃.trans (le_trans (by gcongr) (fin (b':=(b.val:ℝ)-1-m-(N+2)) (by rw [hba,← hxy]; linarith)))
    · have hxy : y = -x := by simp only [y]; rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos hx₀]; push_cast; rfl
      have hba : (b.val:ℝ) = N+1+x := by exact_mod_cast hb
      have k₁ : Avoid (fun k => (k.val:ℝ) < (N:ℝ)) (Kpz.Yangian.place a J) := hs₁.mono fun k hk => by
        have : k.val < N := by exact_mod_cast hk
        simp only [offset,Fin.val_castSucc]
        omega
      have k₂ : Avoid (fun k => (b.val:ℝ)+1+m < (k.val:ℝ)) (probeAt η J b m t) := hs₂.mono fun k hk => by
        have : b.val+1+m < k.val := by exact_mod_cast hk
        simp only [offset,Fin.val_castSucc]
        omega
      have hlt : (b.val:ℝ)+1+m < (N:ℝ) := by rw [hba]; linarith
      have h₃ := hd _ _ _ _ _ hlt k₂ k₁
      rw [connected,hz,mul_zero,sub_zero,(commute_real hlt k₂ k₁).eq] at h₃
      refine h₃.trans (le_trans (by gcongr) (fin (b':=(N:ℝ)-((b.val:ℝ)+1+m)) (by rw [hba]; linarith)))
  have h₃ : ‖Kpz.Yangian.place a J‖*(‖toCfg J‖*(3/4)^m) ≤ 4/3*Real.exp (-(c*y))*‖toCfg J‖^2 := by
    calc _ ≤ ‖toCfg J‖*(‖toCfg J‖*(4/3*Real.exp (-(c*y)))) := by gcongr
      _ = _ := by ring
  have h₄ := norm_le_norm_sub_add (gibbs (fieldEnergy η β ψ (edges N)) 1 (Kpz.Yangian.place a J*evo (η.HZ 0 (edges N+1)) t (Kpz.Yangian.place b J))) (gibbs (fieldEnergy η β ψ (edges N)) 1 (Kpz.Yangian.place a J*probeAt η J b m t))
  refine h₄.trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (by ring))

/-- A finite matrix model gives the same current signal if its
two-bond measurements in the interior agree with the free chain up
to an exponentially small error. -/
theorem chain_signal_close {q : One d} (G : GibbsLimit η β ψ) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) (V : ℝ) :
    ∃ S D : ℝ, 1 ≤ S ∧ 0 < D ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {n : ℕ} {i : ℕ → Fin (edges n)} {H K : Matrix ι ι ℂ} {P : ℕ → Matrix ι ι ℂ},
        CentralBlock i (r^a) r → Hᴴ = H → Kᴴ = K → Commute H K → (∀ j, (P j)ᴴ = P j) →
        (∀ l < r^a, ∀ m < r^a, ∀ t : ℝ, 0 ≤ t → V*t ≤ r →
          ‖gibbs K 1 (P l * evo H t (P m)) - gibbs (fieldEnergy η β ψ (edges n)) 1
            (Kpz.Yangian.place (i l) (density η q) * evo (η.HZ 0 (edges n+1)) t
              (Kpz.Yangian.place (i m) (density η q)))‖ ≤ ‖η.jcur2 q‖^2*(3/4)^r) →
        ∀ k T : ℝ, 0 < T → S*T ≤ r →
          Signal ((G.charge q hc hp).spectrum.symm.I k) T D (↑(r^a)*G.susceptibility q) 1 H K
            (plane k (r^a) P) := by
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  have hJ := density_star η hq
  have hz (n : ℕ) (i : Fin n) : gibbs (fieldEnergy η β ψ n) 1 (Kpz.Yangian.place i (density η q)) = 0 := by
    rw [Kpz.Yangian.place_apply,density_eq]
    have h := current_mean (β:=β) hψ hc n i.val
    rwa [placeAt,ite_eq_left (by omega)] at h
  obtain ⟨S₁,C₁,ρ₁,hS₁,hC₁,hρ₁,hρ₁',h₁⟩ := pair_bulk G hJ hz
  obtain ⟨S₂,C₂,θ,hS₂,hC₂,hθ,hθ',h₂⟩ := pair_decay G hJ hz
  obtain ⟨C₃,hC₃,h₃⟩ := lag_sum G (density η q) (S:=S₂) hC₂ hθ hθ.le hθ' fun r hr t ht hv x hx => h₂ r t hr ht hv x (by have := outside hx; omega)
  let u := ‖η.jcur2 q‖^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hρ : 0 < max (3/4) ρ₁ := hρ₁.trans_le (le_max_right ..)
  obtain ⟨S,D,hS,hD,h₄⟩ := signal_of_control G hc hp (density_eq η q)
    (S:=max (max S₁ S₂) V) ((hS₁.trans_le (le_max_left _ _)).trans_le (le_max_left _ _))
    (add_pos (add_pos_of_nonneg_of_pos hu hC₁) hC₃) (hρ.trans_le (le_max_left _ _))
    (max_lt (max_lt (by norm_num) hρ₁') hθ')
  refine ⟨S,D,hS,hD,fun a ha => ?_⟩
  filter_upwards [h₄ a ha] with r ⟨hr,h₅⟩
  intro ι _ _ _ n i H K P hin hH hK hHK hP hcmp k T hT hTr
  have hN : 0 < r^a := pow_pos hr a
  refine h₅ hH hK hHK hP (fun k t ht hv => ?_) k T hT hTr
  have v₀ := (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hv
  have v₁ := (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans v₀
  have v₂ := (mul_le_mul_of_nonneg_right (le_max_right _ _) ht).trans v₀
  have v₃ := (mul_le_mul_of_nonneg_right (le_max_right _ _) ht).trans hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (plane_lags H K hP hN k t 1 (fun x => G.bondPair (density η q) (density η q) t x)
      fun l hl m hm => ?_) (h₃ r (r^a) hr hN k t ht v₂)).trans
        (control_sum hN (add_nonneg hu hC₁.le) hC₃.le hρ.le hθ.le))
  have e : (m:ℤ)-l = ((i m).val:ℤ)-(i l).val := by
    rw [hin.step m hm,hin.step l hl]
    omega
  simp only [e]
  have i₁ := hin.inside l hl
  have i₂ := hin.inside m hm
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hcmp l hl m hm t ht v₃)
      (h₁ r (edges n) _ _ i₁.1 i₁.2 i₂.1 i₂.2 t ht v₁)).trans ?_)
  rw [add_mul]
  change u*(3/4)^r + _ ≤ _
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

/-- **The current on a central block and the spectral measure.** The comparison is valid up to a time proportional to the distance `r` from the ends of the chain, for all lengths of the chain. -/
theorem chain_signal {q : One d} (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    ∃ S D : ℝ, 1 ≤ S ∧ 0 < D ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ) (hn : r^a+4*r+4 ≤ n) (k T : ℝ), 0 < T → S*T ≤ r →
      Signal ((G.charge q hc hp).spectrum.symm.I k) T D (↑(r^a)*G.susceptibility q) 1 (η.HZ 0 (edges n+1)) (fieldEnergy η β ψ (edges n))
        (plane k (r^a) fun a' => Kpz.Yangian.place (centralIndex n (r^a) (by omega) a') (density η q)) := by
  obtain ⟨S,D,hS,hD,ht⟩ := chain_signal_close G hc hp hq 0
  refine ⟨S,D,hS,hD,fun a ha => ?_⟩
  filter_upwards [ht a ha] with r hr n hn k T hT hTr
  have h := (show Admissible η ψ from ⟨G.real,G.conserved⟩).stationary β (edges n)
  exact hr (central_block hn) h.energy h.state h.commute.symm
    (fun j => by rw [Kpz.Yangian.place_star,density_star η hq])
    (fun _ _ _ _ _ _ _ => by rw [sub_self,norm_zero]; positivity) k T hT hTr

end Kpz.ThermalOrder
