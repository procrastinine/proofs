import Kpz.ThermalOrder.Drift
import Kpz.ThermalOrder.Separated
import Kpz.ThermalOrder.Overlap

/-!
# Products of a time integral with an evolved operator

The time integral of a weighted current is multiplied by an evolved operator at a large distance from the weight, and the products are summed over the position of the second operator. For times that are
short compared with the distance, both factors are local up to an exponentially small error, and the sum is bounded by the sizes of the time integrals.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Setting Kpz.Singlet Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d]

theorem mean_square {H : Obs d n} {β : ℝ} (hH : Hᴴ = H) (X : Obs d n) : (gibbs H β (Xᴴ*X)).re = deviation H β X^2+‖gibbs H β X‖^2 := by
  have e : covariance H X X β = gibbs H β (Xᴴ*X)-(starRingEnd ℂ) (gibbs H β X)*gibbs H β X := by rw [covariance,connected,gibbs_star _ _ _ hH]
  rw [deviation,Real.sq_sqrt (covariance_nonneg _ _ _ hH),e,mul_comm ((starRingEnd ℂ) _),Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

/-- An operator with mean zero that is close to a given one. -/
theorem deviation_close {H : Obs d n} {β e : ℝ} (hH : Hᴴ = H) {X Y : Obs d n} (h : ‖X-Y‖ ≤ e) (hX : gibbs H β X = 0) : (gibbs H β (Yᴴ*Y)).re ≤ 2*deviation H β X^2+3*e^2 := by
  have he : 0 ≤ e := (norm_nonneg _).trans h
  have h₁ : ‖gibbs H β Y‖ ≤ e := by
    have : gibbs H β Y = -gibbs H β (X-Y) := by rw [gibbs_sub,hX,zero_sub,neg_neg]
    rw [this,norm_neg]
    exact (norm_gibbs_le _ _ _ hH).trans h
  have h₂ : deviation H β Y ≤ deviation H β X+e := by
    have := dev_sub (β:=β) hH X (X-Y)
    rw [sub_sub_cancel] at this
    exact this.trans (add_le_add le_rfl ((dev_norm hH _).trans h))
  rw [mean_square hH]
  have h₃ := pow_le_pow_left₀ (dev_nonneg H β Y) h₂ 2
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  linarith [sq_nonneg (deviation H β X-e)]

/-- Exponential decay of the correlations of two local operators with mean zero. -/
theorem field_decay {H : Obs d (n+1)} {β C κ b : ℝ} {l : ℕ} {V : ℤ → Obs d (n+1)} (hr : Rates H β C κ) (hV : Field H β l b V) (y y' : ℤ) : ‖gibbs H β ((V y)ᴴ*V y')‖ ≤ C*b^2*Real.exp κ*decay κ l (y'-y) := by
  have hC := hr.one_le
  have hκ := hr.pos
  have hb : 0 ≤ b := (norm_nonneg _).trans (hV.norm 0)
  have hn : ‖(V y)ᴴ‖*‖V y'‖ ≤ b^2 := by
    rw [l2_opNorm_conjTranspose,sq]
    exact mul_le_mul (hV.norm y) (hV.norm y') (norm_nonneg _) hb
  by_cases h : 2*(l:ℤ) < |y'-y|
  · let g := (y'-y).natAbs
    have hg : ((g:ℕ):ℤ) = |y'-y| := Int.natCast_natAbs _
    have hz : gibbs H β (V y)ᴴ = 0 := by rw [← gibbs_star H (V y) β hr.herm,hV.mean,map_zero]
    refine (pair_far (g:=g) hr (hV.near y).adjoint (hV.near y') hz (by omega) (by rw [hg,abs_sub_comm])).trans ?_
    have e : decay κ l (y'-y) = Real.exp (-(κ*((g:ℝ)-2*l))) := by
      have hg' : ((g:ℕ):ℝ) = |((y'-y:ℤ):ℝ)| := by rw [← Int.cast_abs,← hg]; rfl
      have : 2*(l:ℝ) < g := by exact_mod_cast (by omega : 2*l < g)
      rw [decay,← hg',max_eq_left (by linarith)]
    rw [e]
    have h₁ : 1 ≤ Real.exp κ := Real.one_le_exp hκ.le
    calc _ ≤ C*Real.exp (-(κ*((g:ℝ)-2*l)))*b^2 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = C*b^2*1*Real.exp (-(κ*((g:ℝ)-2*l))) := by ring
      _ ≤ _ := by gcongr
  · have e : decay κ l (y'-y) = 1 := by
      have : |((y'-y:ℤ):ℝ)| ≤ 2*l := by rw [← Int.cast_abs]; exact_mod_cast not_lt.mp h
      rw [decay,max_eq_right (by linarith),mul_zero,neg_zero,Real.exp_zero]
    rw [e,mul_one]
    calc _ ≤ b^2 := (norm_gibbs_le _ _ _ hr.herm).trans ((norm_mul_le _ _).trans hn)
      _ = 1*b^2*1 := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp hκ.le

/-- The two factors in terms of operators with a fixed range. -/
theorem evolved_core {η : Bond d} {β C κ k b : ℝ} {l r : ℕ} {ψ : One d} (hψ : Admissible η ψ) (hr : Rates (fieldEnergy η β ψ n) 1 C κ)
    (hm : ∀ (x : ℤ) (X : Obs d (n+1)), Near l x X → (X ≠ 0 → 0 ≤ x ∧ x ≤ n) → ∃ K : Obs d (n+1), Kᴴ = K ∧ ∀ t : ℝ, 0 ≤ t → Near ((l+r:ℕ):ℝ) x (evo K t X) ∧
      ‖evo (η.HZ 0 (n+1)) t X-evo K t X‖ ≤ ‖X‖*(1/2:ℝ)^r*Real.exp (k*t))
    {A V : ℤ → Obs d (n+1)} (hA : Field (fieldEnergy η β ψ n) 1 l b A) (hV : Field (fieldEnergy η β ψ n) 1 l b V) (hA₀ : ∀ x, A x ≠ 0 → 0 ≤ x ∧ x ≤ n) (hV₀ : ∀ x, V x ≠ 0 → 0 ≤ x ∧ x ≤ n)
    {τ e P Λ : ℝ} (hτ : 0 ≤ τ) (hk : 0 ≤ k) (hb : 0 ≤ b) (he : b*(1/2:ℝ)^r*Real.exp (k*τ) ≤ e) (hP : 0 ≤ P) (hl : l ≤ r) (hr₀ : 0 < r) {s t : Finset ℤ} (hs : (s.card:ℝ) ≤ P) {a : ℤ → ℤ → ℂ} (ha : ∀ y ∈ t, ∀ x ∈ s, ‖a y x‖ ≤ 1)
    (hd : (∀ y ∈ t, ∀ x ∈ s, a y x ≠ 0 → x+14*r ≤ y) ∨ ∀ y ∈ t, ∀ x ∈ s, a y x ≠ 0 → y+14*r ≤ x) (hΛ : ∀ y, ∑ y' ∈ t, C*b^2*Real.exp κ*decay κ l (y'-y) ≤ Λ) :
    deviation (fieldEnergy η β ψ n) 1 (∑ y ∈ t, drift (η.HZ 0 (n+1)) (∑ x ∈ s, a y x•A x) τ*evo (η.HZ 0 (n+1)) τ (V y)) ≤
      √(Λ*∑ y ∈ t, (2*deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ s, a y x•A x) τ)^2+3*(P*(e*τ))^2)+(t.card:ℝ)^2*(6*b*e*(P*(b*τ))^2+C*Real.exp (-(κ*(2*r)))*((P*(b*τ))^2*(2*b)^2)))+t.card*(3*P*b*τ*e) := by
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hS := hψ.stationary β n
  have hH : Hᴴ = H := hS.state
  have hC := hr.one_le
  have hκ := hr.pos
  have he₀ : 0 ≤ e := le_trans (by positivity) he
  choose K hK hK' using fun x => hm x (A x) (hA.near x) (hA₀ x)
  choose L hL hL' using fun y => hm y (V y) (hV.near y) (hV₀ y)
  have small {X : Obs d (n+1)} (hX : ‖X‖ ≤ b) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ τ) : ‖X‖*(1/2:ℝ)^r*Real.exp (k*u) ≤ e := by
    refine le_trans ?_ he
    gcongr
  let A' (x : ℤ) := drift (K x) (A x) τ
  let V' (y : ℤ) := centered H 1 (evo (L y) τ (V y))
  let U (y : ℤ) := ∑ x ∈ s, a y x•A' x
  let W (y : ℤ) := drift H₀ (∑ x ∈ s, a y x•A x) τ
  have hA₁ (x : ℤ) : Near ((l+r:ℕ):ℝ) x (A' x) := by
    -- the evolution at negative times does not contribute
    have e₁ : A' x = ∫ u in (0:ℝ)..τ, evo (K x) |u| (A x) := intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hτ] at hu
      simp only [abs_of_nonneg hu.1]
    rw [e₁]
    exact Avoid.integral ((evo_continuous (K x) (A x)).comp continuous_abs) (fun u => (hK' x |u| (abs_nonneg u)).1) τ
  have hA₂ (x : ℤ) : ‖drift H₀ (A x) τ-A' x‖ ≤ e*τ := drift_near _ _ hτ fun u hu hu' => ((hK' x u hu).2).trans (small (hA.norm x) hu hu')
  have hA₃ (x : ℤ) : ‖A' x‖ ≤ b*τ := (drift_norm _ _ (hK x) hτ).trans (mul_le_mul_of_nonneg_right (hA.norm x) hτ)
  have hA₄ (x : ℤ) : ‖drift H₀ (A x) τ‖ ≤ b*τ := (drift_norm _ _ hH₀ hτ).trans (mul_le_mul_of_nonneg_right (hA.norm x) hτ)
  have hV₁ (y : ℤ) : ‖evo H₀ τ (V y)-evo (L y) τ (V y)‖ ≤ e := ((hL' y τ hτ).2).trans (small (hV.norm y) hτ le_rfl)
  have hV₂ (y : ℤ) : gibbs H 1 (evo H₀ τ (V y)) = 0 := (gibbs_evo H₀ (V y) 1 hS.commute τ).trans (hV.mean y)
  have hV₃ (y : ℤ) : ‖evo H₀ τ (V y)-V' y‖ ≤ 2*e := by
    have e₁ : evo H₀ τ (V y)-V' y = centered H 1 (evo H₀ τ (V y)-evo (L y) τ (V y)) := by
      simp only [V',centered,gibbs_sub,hV₂,zero_sub,neg_smul]
      abel
    rw [e₁]
    exact (centered_norm hH _).trans (by linarith [hV₁ y])
  have hV₄ (y : ℤ) : ‖V' y‖ ≤ 2*b := (centered_norm hH _).trans (by rw [opnorm_evo (hL y)]; linarith [hV.norm y])
  have hV₅ (y : ℤ) : ‖evo H₀ τ (V y)‖ ≤ b := by rw [opnorm_evo hH₀]; exact hV.norm y
  have hW (y : ℤ) : W y = ∑ x ∈ s, a y x•drift H₀ (A x) τ := drift_sum H₀ s (a y) A τ
  have weighted {y : ℤ} (hy : y ∈ t) {f : ℤ → Obs d (n+1)} {q : ℝ} (hq : 0 ≤ q) (hf : ∀ x, ‖f x‖ ≤ q) : ‖∑ x ∈ s, a y x•f x‖ ≤ P*q := by
    refine (norm_sum_le_of_le (n:=fun _ => q) _ fun x hx => ?_).trans ?_
    · rw [norm_smul]
      exact (mul_le_mul (ha y hy x hx) (hf x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs hq
  have hU₁ (y : ℤ) (hy : y ∈ t) : ‖U y‖ ≤ P*(b*τ) := weighted hy (by positivity) hA₃
  have hU₂ (y : ℤ) (hy : y ∈ t) : ‖W y-U y‖ ≤ P*(e*τ) := by
    rw [hW,← sum_sub_distrib]
    simp only [← smul_sub]
    exact weighted hy (by positivity) hA₂
  have hW₀ (y : ℤ) : gibbs H 1 (W y) = 0 := drift_mean _ _ _ hS.commute (by
    rw [gibbs_sum]
    exact sum_eq_zero fun x _ => by rw [gibbs_smul,hA.mean,mul_zero]) _
  have hg : (0:ℝ) < 2*r := by positivity
  have hlr : ((l+r:ℕ):ℝ) ≤ 2*r := by exact_mod_cast (by omega : l+r ≤ 2*r)
  have hside : Aside (2*(r:ℝ)) t U := by
    rcases hd with hd | hd
    · refine .inl fun y hy => Avoid.sum _ _ fun x hx => ?_
      by_cases h₀ : a y x = 0
      · rw [h₀,zero_smul]; exact Avoid.zero
      · have h₁ : (x:ℝ)+14*r ≤ y := by exact_mod_cast hd y hy x hx h₀
        exact (Avoid.mono (hA₁ x) fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)).smul _
    · refine .inr fun y hy => Avoid.sum _ _ fun x hx => ?_
      by_cases h₀ : a y x = 0
      · rw [h₀,zero_smul]; exact Avoid.zero
      · have h₁ : (y:ℝ)+14*r ≤ x := by exact_mod_cast hd y hy x hx h₀
        exact (Avoid.mono (hA₁ x) fun i hi => by rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)).smul _
  have hcorr (y : ℤ) (_ : y ∈ t) (y' : ℤ) (_ : y' ∈ t) : ‖gibbs H 1 ((V' y)ᴴ*V' y')‖ ≤ C*b^2*Real.exp κ*decay κ l (y'-y)+6*b*e := by
    have e₁ : gibbs H 1 ((evo H₀ τ (V y))ᴴ*evo H₀ τ (V y')) = gibbs H 1 ((V y)ᴴ*V y') := by rw [evo_conjTranspose hH₀,← evo_mul,gibbs_evo _ _ _ hS.commute]
    have h₁ := field_decay hr hV y y'
    have h₂ : ‖(evo H₀ τ (V y))ᴴ*evo H₀ τ (V y')-(V' y)ᴴ*V' y'‖ ≤ 6*b*e := by
      have e₂ : (evo H₀ τ (V y))ᴴ*evo H₀ τ (V y')-(V' y)ᴴ*V' y' = (evo H₀ τ (V y)-V' y)ᴴ*evo H₀ τ (V y')+(V' y)ᴴ*(evo H₀ τ (V y')-V' y') := by
        rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
        abel
      rw [e₂]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul ((l2_opNorm_conjTranspose _).trans_le (hV₃ y)) (hV₅ y') (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul ((l2_opNorm_conjTranspose _).trans_le (hV₄ y)) (hV₃ y') (norm_nonneg _) (by positivity)))).trans_eq ?_)
      ring
    have h₃ : ‖gibbs H 1 ((evo H₀ τ (V y))ᴴ*evo H₀ τ (V y'))-gibbs H 1 ((V' y)ᴴ*V' y')‖ ≤ 6*b*e := by
      rw [← gibbs_sub]
      exact (norm_gibbs_le _ _ _ hH).trans h₂
    rw [e₁] at h₃
    have h₄ := norm_sub_norm_le (gibbs H 1 ((V' y)ᴴ*V' y')) (gibbs H 1 ((V y)ᴴ*V y'))
    rw [norm_sub_rev] at h₄
    linarith
  have hsum := separated_sum hr hg (s:=t) (U:=U) (V:=V') (G:=fun z => C*b^2*Real.exp κ*decay κ l z) (Λ:=Λ) hU₁ (fun y _ => hV₄ y) (fun y _ => centered_mean hH _) (show 0 ≤ 6*b*e by positivity)
    (fun z => mul_nonneg (by positivity) (decay_pos κ l z).le) hΛ (fun y => by
      have e₁ (z : ℤ) : decay κ l (y-z) = decay κ l (z-y) := by simp only [decay,Int.cast_sub]; rw [abs_sub_comm]
      simp only [e₁]
      exact hΛ y) hcorr (fun y _ => ((hL' y τ hτ).1.mono hlr).centered H 1) hside
  have hmain : deviation H 1 (∑ y ∈ t, U y*V' y) ≤ √(Λ*∑ y ∈ t, (2*deviation H 1 (W y)^2+3*(P*(e*τ))^2)+(t.card:ℝ)^2*(6*b*e*(P*(b*τ))^2+C*Real.exp (-(κ*(2*r)))*((P*(b*τ))^2*(2*b)^2))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h₁ := mean_square (β:=1) hH (∑ y ∈ t, U y*V' y)
    have h₂ : deviation H 1 (∑ y ∈ t, U y*V' y)^2 ≤ (gibbs H 1 ((∑ y ∈ t, U y*V' y)ᴴ*∑ y ∈ t, U y*V' y)).re := by rw [h₁]; linarith [sq_nonneg ‖gibbs H 1 (∑ y ∈ t, U y*V' y)‖]
    have hΛ₀ : 0 ≤ Λ := (sum_nonneg fun y' _ => mul_nonneg (by positivity) (decay_pos κ l _).le).trans (hΛ 0)
    refine h₂.trans (hsum.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) hΛ₀) le_rfl))
    exact deviation_close hH (hU₂ y hy) (hW₀ y)
  have hdiff : ‖∑ y ∈ t, W y*evo H₀ τ (V y)-∑ y ∈ t, U y*V' y‖ ≤ t.card*(3*P*b*τ*e) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le (n:=fun _ => 3*P*b*τ*e) _ fun y hy => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
    have e₂ : W y*evo H₀ τ (V y)-U y*V' y = (W y-U y)*evo H₀ τ (V y)+U y*(evo H₀ τ (V y)-V' y) := by
      rw [Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [e₂]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hU₂ y hy) (hV₅ y) (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul (hU₁ y hy) (hV₃ y) (norm_nonneg _) (by positivity)))).trans_eq ?_)
    ring
  have hfin := deviation_sum H 1 (∑ y ∈ t, U y*V' y) (∑ y ∈ t, W y*evo H₀ τ (V y)-∑ y ∈ t, U y*V' y) hH
  rw [add_sub_cancel] at hfin
  exact hfin.trans (add_le_add hmain ((dev_norm hH _).trans hdiff))

/-- The correlation of an evolved product of two distant operators with a local operator. -/
theorem evolved_pair {η : Bond d} {β C κ k b : ℝ} {l r : ℕ} {ψ : One d} (hψ : Admissible η ψ) (hr : Rates (fieldEnergy η β ψ n) 1 C κ)
    (hm : ∀ (x : ℤ) (X : Obs d (n+1)), Near l x X → (X ≠ 0 → 0 ≤ x ∧ x ≤ n) → ∃ K : Obs d (n+1), Kᴴ = K ∧ ∀ t : ℝ, 0 ≤ t → Near ((l+r:ℕ):ℝ) x (evo K t X) ∧
      ‖evo (η.HZ 0 (n+1)) t X-evo K t X‖ ≤ ‖X‖*(1/2:ℝ)^r*Real.exp (k*t))
    {A V : ℤ → Obs d (n+1)} (hA : Field (fieldEnergy η β ψ n) 1 l b A) (hV : Field (fieldEnergy η β ψ n) 1 l b V) (hA₀ : ∀ x, A x ≠ 0 → 0 ≤ x ∧ x ≤ n) (hV₀ : ∀ x, V x ≠ 0 → 0 ≤ x ∧ x ≤ n)
    {τ e : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ b) (he : b*(1/2:ℝ)^r*Real.exp (k*τ) ≤ e) (hl : l ≤ r) (hr₀ : 0 < r) {x u v : ℤ} (huv : 14*(r:ℤ) ≤ |u-v|) {X : Obs d (n+1)} (hX : Near l x X) (hX' : ‖X‖ ≤ 1) :
    ‖gibbs (fieldEnergy η β ψ n) 1 (X*evo (η.HZ 0 (n+1)) τ (A u*V v))‖ ≤ 9*(C*Real.exp (-(κ*(2*r)))*b^2)+12*b*e := by
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hS := hψ.stationary β n
  have hH : Hᴴ = H := hS.state
  have hC := hr.one_le
  have hκ := hr.pos
  have he₀ : 0 ≤ e := le_trans (by positivity) he
  have hlr : (l:ℝ) ≤ r := by exact_mod_cast hl
  have approx {Y : Obs d (n+1)} {y : ℤ} (hY : Near l y Y) (hY₀ : Y ≠ 0 → 0 ≤ y ∧ y ≤ n) (hn : ‖Y‖ ≤ b) (hz : gibbs H 1 Y = 0) :
      ∃ Y' : Obs d (n+1), Near ((l+r:ℕ):ℝ) y Y' ∧ ‖evo H₀ τ Y-Y'‖ ≤ 2*e ∧ ‖Y'‖ ≤ 2*b ∧ gibbs H 1 Y' = 0 := by
    obtain ⟨K,hK,hK'⟩ := hm y Y hY hY₀
    obtain ⟨h₁,h₂⟩ := hK' τ hτ
    refine ⟨centered H 1 (evo K τ Y),h₁.centered H 1,?_,(centered_norm hH _).trans (by rw [opnorm_evo hK]; linarith),centered_mean hH _⟩
    have e₀ : gibbs H 1 (evo H₀ τ Y) = 0 := (gibbs_evo H₀ Y 1 hS.commute τ).trans hz
    have e₁ : evo H₀ τ Y-centered H 1 (evo K τ Y) = centered H 1 (evo H₀ τ Y-evo K τ Y) := by
      simp only [centered,gibbs_sub,e₀,zero_sub,neg_smul]
      abel
    rw [e₁]
    refine (centered_norm hH _).trans (mul_le_mul_of_nonneg_left (h₂.trans (le_trans ?_ he)) (by norm_num))
    gcongr
  obtain ⟨A',a₁,a₂,a₃,a₄⟩ := approx (hA.near u) (hA₀ u) (hA.norm u) (hA.mean u)
  obtain ⟨V',v₁,v₂,v₃,v₄⟩ := approx (hV.near v) (hV₀ v) (hV.norm v) (hV.mean v)
  have h₁ : ‖gibbs H 1 (evo H₀ τ (A u*V v))‖ ≤ C*Real.exp (-(κ*(2*r)))*b^2 := by
    rw [gibbs_evo _ _ _ hS.commute]
    refine (pair_far (g:=14*r) hr (hA.near u) (hV.near v) (hA.mean u) (by omega) (by push_cast; exact huv)).trans ?_
    have h₂ : Real.exp (-(κ*(((14*r:ℕ):ℝ)-2*l))) ≤ Real.exp (-(κ*(2*r))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ.le))
      push_cast
      linarith [show (0:ℝ) ≤ r from Nat.cast_nonneg r]
    have h₃ : ‖A u‖*‖V v‖ ≤ b^2 := by
      rw [sq]
      exact mul_le_mul (hA.norm u) (hV.norm v) (norm_nonneg _) hb
    gcongr
  have hXc : ‖centered H 1 X‖ ≤ 2 := (centered_norm hH _).trans (by linarith)
  have h₂ : ‖gibbs H 1 (centered H 1 X*(A'*V'))‖ ≤ 8*(C*Real.exp (-(κ*(2*r)))*b^2) := by
    have := three_far (g:=6*r) (l:=l+r) hr ((hX.centered H 1).mono (by push_cast; linarith [show (0:ℝ) ≤ r from Nat.cast_nonneg r])) a₁ v₁ (centered_mean hH _) a₄ v₄ (by omega) (.inr (by
      push_cast
      rw [abs_sub_comm]
      omega))
    refine this.trans ?_
    have h₃ : Real.exp (-(κ*(((6*r:ℕ):ℝ)-2*((l+r:ℕ):ℝ)))) ≤ Real.exp (-(κ*(2*r))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ.le))
      push_cast
      linarith
    calc _ ≤ C*Real.exp (-(κ*(2*r)))*(2*(2*b*(2*b))) := by gcongr
      _ = _ := by ring
  have h₃ : ‖evo H₀ τ (A u*V v)-A'*V'‖ ≤ 6*b*e := by
    have e₁ : evo H₀ τ (A u*V v)-A'*V' = (evo H₀ τ (A u)-A')*evo H₀ τ (V v)+A'*(evo H₀ τ (V v)-V') := by
      rw [evo_mul,Matrix.sub_mul,Matrix.mul_sub]
      abel
    have h₄ : ‖evo H₀ τ (V v)‖ ≤ b := by rw [opnorm_evo hH₀]; exact hV.norm v
    rw [e₁]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul a₂ h₄ (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans (mul_le_mul a₃ v₂ (norm_nonneg _) (by positivity)))).trans_eq ?_)
    ring
  have h₄ : ‖gibbs H 1 (centered H 1 X*(evo H₀ τ (A u*V v)-A'*V'))‖ ≤ 12*b*e :=
    (norm_gibbs_le _ _ _ hH).trans ((norm_mul_le _ _).trans ((mul_le_mul hXc h₃ (norm_nonneg _) (by norm_num)).trans_eq (by ring)))
  have h₅ : ‖gibbs H 1 X‖ ≤ 1 := (norm_gibbs_le _ _ _ hH).trans hX'
  have e₂ : gibbs H 1 (X*evo H₀ τ (A u*V v)) = gibbs H 1 (centered H 1 X*(A'*V'))+gibbs H 1 (centered H 1 X*(evo H₀ τ (A u*V v)-A'*V'))+gibbs H 1 X*gibbs H 1 (evo H₀ τ (A u*V v)) := by
    rw [← gibbs_add,← Matrix.mul_add,add_sub_cancel,centered,Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul,gibbs_sub,gibbs_smul,sub_add_cancel]
  rw [e₂]
  refine (norm_add₃_le).trans ?_
  have h₆ : ‖gibbs H 1 X*gibbs H 1 (evo H₀ τ (A u*V v))‖ ≤ C*Real.exp (-(κ*(2*r)))*b^2 := by
    rw [norm_mul]
    exact (mul_le_mul h₅ h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith

/-- The exponent of the truncation error for times that are short compared with the distance. -/
theorem truncation_exponent {b k τ : ℝ} {r : ℕ} (hb : 0 ≤ b) (h : 4*k*τ ≤ r) : b*(1/2:ℝ)^r*Real.exp (k*τ) ≤ b*Real.exp (-(r/4:ℝ)) := by
  have h₁ : (1/2:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
    have := Real.add_one_le_exp (-(1/2:ℝ))
    linarith
  have h₂ : (1/2:ℝ)^r ≤ Real.exp (-(r/2:ℝ)) := by
    refine (pow_le_pow_left₀ (by norm_num) h₁ r).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb
  refine (mul_le_mul h₂ (Real.exp_le_exp.mpr (show k*τ ≤ r/4 by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Sums of products of a time integral with a distant evolved operator.** The sum is bounded by the sizes of the time integrals, uniformly in the length of the chain. The second part bounds correlations with
local operators. -/
theorem evolved_sum (η : Bond d) (β : ℝ) {ψ : One d} (hψ : Admissible η ψ) (l : ℕ) {b : ℝ} (hb : 1 ≤ b) : ∃ B κ k : ℝ, 0 < B ∧ 0 < κ ∧ 0 < k ∧ ∀ (n r : ℕ) (A V : ℤ → Obs d (n+1)) (τ : ℝ), Field (fieldEnergy η β ψ n) 1 l b A → Field (fieldEnergy η β ψ n) 1 l b V →
    (∀ x, A x ≠ 0 → 0 ≤ x ∧ x ≤ n) → (∀ x, V x ≠ 0 → 0 ≤ x ∧ x ≤ n) → l ≤ r → 0 < r → 0 ≤ τ → k*τ ≤ r →
    (∀ (s t : Finset ℤ) (a : ℤ → ℤ → ℂ) (P : ℝ), 1 ≤ P → (s.card:ℝ) ≤ P → (t.card:ℝ) ≤ P → (∀ y ∈ t, ∀ x ∈ s, ‖a y x‖ ≤ 1) →
      ((∀ y ∈ t, ∀ x ∈ s, a y x ≠ 0 → x+14*r ≤ y) ∨ ∀ y ∈ t, ∀ x ∈ s, a y x ≠ 0 → y+14*r ≤ x) →
      deviation (fieldEnergy η β ψ n) 1 (∑ y ∈ t, drift (η.HZ 0 (n+1)) (∑ x ∈ s, a y x•A x) τ*evo (η.HZ 0 (n+1)) τ (V y)) ≤
        B*√(∑ y ∈ t, deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ s, a y x•A x) τ)^2)+B*(P^2*τ*Real.exp (-(κ*r)))) ∧
    ∀ (x u v : ℤ) (X : Obs d (n+1)), 14*(r:ℤ) ≤ |u-v| → Near l x X → ‖X‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (X*evo (η.HZ 0 (n+1)) τ (A u*V v))‖ ≤ B*Real.exp (-(κ*r)) := by
  obtain ⟨C,κ,hC,hκ,hr⟩ := rates_exist η β hψ
  obtain ⟨k,hk,hm⟩ := local_motion η
  obtain ⟨Θ,hΘ,hsum⟩ := decay_sum hκ
  have hb₀ : 0 < b := by linarith
  let Λ := C*b^2*Real.exp κ*(Θ*(l+1))
  have hΛ : 0 < Λ := by positivity
  let κ' := min (1/8) κ
  have hκ' : 0 < κ' := by positivity
  let M := √(3*Λ*b^2+6*b^4+4*C*b^4)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let B := √(2*Λ)+M+3*b^2+9*C*b^2+12*b^2
  have hB : 0 < B := by positivity
  refine ⟨B,κ',4*k,hB,hκ',by positivity,fun n r A V τ hA hV hA₀ hV₀ hl hr₀ hτ hkτ => ?_⟩
  let e := b*Real.exp (-(r/4:ℝ))
  have he := truncation_exponent hb₀.le hkτ
  let q := Real.exp (-(κ'*r))
  have hq : 0 < q := Real.exp_pos _
  have hr₁ : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hq₁ : Real.exp (-(r/4:ℝ)) ≤ q^2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (show κ' ≤ 1/8 from min_le_left _ _) hr₁
    push_cast
    linarith
  have hq₂ : Real.exp (-(κ*(2*r))) ≤ q^2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (show κ' ≤ κ from min_le_right _ _) hr₁
    push_cast
    linarith
  have hq₃ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hq₄ : q^2 ≤ q := by rw [sq]; exact mul_le_of_le_one_left hq.le hq₃
  have he₂ : e ≤ b*q^2 := mul_le_mul_of_nonneg_left hq₁ hb₀.le
  have he₀ : 0 ≤ e := by positivity
  constructor
  · intro s t a P hP hs ht ha hd
    have hP₀ : 0 ≤ P := by linarith
    have h := evolved_core hψ (hr n) (hm n l r) hA hV hA₀ hV₀ hτ hk.le hb₀.le he hP₀ hl hr₀ hs ha hd (Λ:=Λ) fun y => by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (le_of_eq (sum_congr rfl fun y' _ => ?_)) (hsum l t y)
      simp only [decay,Int.cast_sub]
      rw [abs_sub_comm]
    refine h.trans ?_
    let D₂ := ∑ y ∈ t, deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ s, a y x•A x) τ)^2
    have hD₂ : 0 ≤ D₂ := sum_nonneg fun _ _ => sq_nonneg _
    have ht₀ : (0:ℝ) ≤ t.card := Nat.cast_nonneg _
    have b₂ : b^2 ≤ b^4 := pow_le_pow_right₀ hb (by norm_num)
    have k₁ : Λ*∑ y ∈ t, (2*deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ s, a y x•A x) τ)^2+3*(P*(e*τ))^2)+(t.card:ℝ)^2*(6*b*e*(P*(b*τ))^2+C*Real.exp (-(κ*(2*r)))*((P*(b*τ))^2*(2*b)^2)) ≤
        2*Λ*D₂+(P^2*τ*M*q)^2 := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      have j₁ : (t.card:ℝ)*(3*(P*(e*τ))^2) ≤ P^4*τ^2*(3*b^2*q^2) := by
        have : e^2 ≤ b^2*q^2 := by
          calc _ ≤ (b*q^2)^2 := pow_le_pow_left₀ he₀ he₂ 2
            _ = b^2*(q^2*q^2) := by ring
            _ ≤ b^2*(1*q^2) := by gcongr; exact pow_le_one₀ hq.le hq₃
            _ = _ := by ring
        calc _ ≤ P*(3*(P*(e*τ))^2) := by gcongr
          _ = P^3*τ^2*(3*e^2) := by ring
          _ ≤ P^4*τ^2*(3*(b^2*q^2)) := by gcongr <;> norm_num
          _ = _ := by ring
      have j₂ : (t.card:ℝ)^2*(6*b*e*(P*(b*τ))^2+C*Real.exp (-(κ*(2*r)))*((P*(b*τ))^2*(2*b)^2)) ≤ P^4*τ^2*((6*b^4+4*C*b^4)*q^2) := by
        calc _ ≤ P^2*(6*b*(b*q^2)*(P*(b*τ))^2+C*q^2*((P*(b*τ))^2*(2*b)^2)) := by gcongr
          _ = _ := by ring
      have j₃ : (P^2*τ*M*q)^2 = P^4*τ^2*((3*Λ*b^2+6*b^4+4*C*b^4)*q^2) := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
        ring
      rw [j₃]
      have := mul_le_mul_of_nonneg_left j₁ hΛ.le
      change Λ*(2*D₂+_)+_ ≤ _
      linarith
    have k₂ : √(2*Λ*D₂+(P^2*τ*M*q)^2) ≤ √(2*Λ)*√D₂+P^2*τ*M*q := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [add_sq,show (√(2*Λ)*√D₂)^2 = 2*Λ*D₂ by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hD₂]]
      have : 0 ≤ 2*(√(2*Λ)*√D₂)*(P^2*τ*M*q) := by positivity
      linarith
    have k₃ : t.card*(3*P*b*τ*e) ≤ P^2*τ*(3*b^2)*q := by
      calc _ ≤ P*(3*P*b*τ*(b*q)) := by
            have := he₂.trans (mul_le_mul_of_nonneg_left hq₄ hb₀.le)
            gcongr
        _ = _ := by ring
    refine (add_le_add ((Real.sqrt_le_sqrt k₁).trans k₂) k₃).trans ?_
    have k₄ : √(2*Λ)*√D₂ ≤ B*√D₂ := mul_le_mul_of_nonneg_right (by simp only [B]; linarith [show 0 ≤ 3*b^2+9*C*b^2+12*b^2 by positivity]) (Real.sqrt_nonneg _)
    have k₅ : (M+3*b^2)*(P^2*τ*q) ≤ B*(P^2*τ*q) := mul_le_mul_of_nonneg_right (by simp only [B]; linarith [show 0 ≤ √(2*Λ)+9*C*b^2+12*b^2 by positivity]) (by positivity)
    change _ ≤ B*√D₂+B*(P^2*τ*q)
    linarith
  · intro x u v X huv hX hX'
    refine (evolved_pair hψ (hr n) (hm n l r) hA hV hA₀ hV₀ hτ hb₀.le he hl hr₀ huv hX hX').trans ?_
    calc _ ≤ 9*(C*q*b^2)+12*b*(b*q) := by
          have := hq₂.trans hq₄
          have := he₂.trans (mul_le_mul_of_nonneg_left hq₄ hb₀.le)
          gcongr
      _ = (9*C*b^2+12*b^2)*q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp only [B]; linarith [show 0 ≤ √(2*Λ)+M+3*b^2 by positivity]) hq.le

end Kpz.ThermalOrder
