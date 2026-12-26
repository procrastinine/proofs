import Kpz.Hubbard.PathExponential
import Kpz.Hubbard.SpinTransport

/-!
# The response of the first site

In a finite Hubbard chain the correlation of the spin of the first site with the total spin has a positive lower bound that does not depend on the length. The corrected spin charge therefore
has a nonzero overlap with the spin current at every temperature.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.ThermalState Kpz.Rows Kpz.CurrentBound Kpz.Setting
open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

/-- The hops of a bond have norm at most two. -/
theorem kin_norm (x : Fin k) : ‖pairHom (n:=k+1) (x:=x.val) (by omega) kin‖ ≤ 2 := by
  have h (X : Pair) (h₁ : Xᵀ = X) (h₂ : X*X*X = X) : ‖base X‖ ≤ 1 := norm_cube (by rw [← base_transpose,h₁]) (by rw [← map_mul,← map_mul,h₂])
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := kin_split
  refine (Kpz.Experiment.norm_padL_le (d:=4) (r:=2) (L:=k+1) (o:=x.val) (by omega) 0 (base kin)).trans ?_
  rw [h₁,map_add]
  exact (norm_add_le _ _).trans (by linarith [h _ h₂ h₄,h _ h₃ h₅])

section Detached
variable {r : ℤ} {t : Fin k → ℝ} {v : Fin (k+1) → Fin 4 → ℝ}

/-- The terms of the energy on the sites after the first. -/
def tailMatrix (r : ℤ) (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) : Obs 4 (k+1) :=
  ∑ x : Fin k, ((r:ℂ)*(t x:ℂ))•pairHom (n:=k+1) (x:=x.val) (by omega) kin+∑ x : Fin k, loc x.succ (diagonal fun p => (v x.succ p:ℂ))

theorem detached_form : chainMatrix r t v = loc 0 (diagonal fun p => (v 0 p:ℂ))+tailMatrix r t v := by
  rw [chainMatrix,tailMatrix,Fin.sum_univ_succ (f:=fun y : Fin (k+1) => loc y (diagonal fun p => (v y p:ℂ)))]
  abel

/-- Without hops across the first bond the first site commutes with the energy of the others. -/
theorem tail_first (ht : ∀ x : Fin k, x.castSucc = 0 → t x = 0) (q : Kpz.Yangian.One 4) : Commute (loc 0 q) (tailMatrix r t v) := by
  refine Commute.add_right (Commute.sum_right _ _ _ fun x _ => ?_) (Commute.sum_right _ _ _ fun x _ => loc_comm (Fin.succ_ne_zero x).symm _ _)
  by_cases hx : x.castSucc = 0
  · rw [ht x hx,Complex.ofReal_zero,mul_zero,zero_smul]
    exact Commute.zero_right _
  · have hx' : 0 < x.val := Nat.pos_of_ne_zero fun hh => hx (Fin.ext hh)
    have h := Kpz.ThermalTransport.FiniteRow.pad_avoid (d:=4) (n:=k+1) (o:=x.val) (m:=2) (by omega) (base kin) 0 (.inl hx') q
    rw [dite_eq_left (Nat.succ_pos k)] at h
    exact h.symm.smul_right _

/-- The weight of one electron on a detached first site. -/
theorem detached_weight (ht : ∀ x : Fin k, x.castSucc = 0 → t x = 0) :
    (∑ p, Real.exp (v 0 p) : ℝ)*(trace (diagonal (fun a : State k => (firstSingle a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re =
      (Real.exp (v 0 1)+Real.exp (v 0 2))*(trace (NormedSpace.exp (chainMatrix r t v))).re := by
  let D : Kpz.Yangian.One 4 := diagonal fun p => (v 0 p:ℂ)
  let P : Kpz.Yangian.One 4 := diagonal fun p => if Single p then 1 else 0
  let E : Kpz.Yangian.One 4 := diagonal fun p => ((Real.exp (v 0 p) : ℝ):ℂ)
  let R := NormedSpace.exp (tailMatrix r t v)
  have h₁ : NormedSpace.exp (chainMatrix r t v) = loc 0 E*R := by
    rw [detached_form,Matrix.exp_add_of_commute _ _ (tail_first ht D)]
    congr 1
    rw [Kpz.Experiment.loc_diagonal,Kpz.Experiment.loc_diagonal,Matrix.exp_diagonal,Pi.exp_def]
    congr 1
    funext a
    rw [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  have h₂ : diagonal (fun a : State k => (firstSingle a:ℂ)) = loc 0 P := by
    rw [Kpz.Experiment.loc_diagonal]
    congr 1
    funext a
    simp only [firstSingle]
    split <;> simp
  have hR : (siteMU (d:=4) (0 : Fin (k+1))).Comm R := fun a b => by
    rw [siteMU_E]
    exact ((tail_first ht (eu a b)).exp_right).symm.eq
  have h₃ (X : Kpz.Yangian.One 4) : trace (loc 0 X*R) = (((4:ℕ):ℂ)⁻¹*trace X)*trace R := by
    rw [← (siteMU (d:=4) (0 : Fin (k+1))).trace_ptr,(siteMU (d:=4) (0 : Fin (k+1))).ptr_mul_right hR,ptr_loc_self,smul_mul_assoc,Matrix.one_mul,trace_smul,smul_eq_mul]
  have h₄ : trace E = ((∑ p, Real.exp (v 0 p) : ℝ):ℂ) := by
    rw [trace_diagonal]
    push_cast
    rfl
  have h₅ : trace (P*E) = ((Real.exp (v 0 1)+Real.exp (v 0 2) : ℝ):ℂ) := by
    rw [diagonal_mul_diagonal,trace_diagonal,Fin.sum_univ_four]
    simp [Single]
  rw [h₁,h₂,← Matrix.mul_assoc,loc_mul_loc,h₃,h₃,h₄,h₅]
  have k₁ (x : ℝ) : ((4:ℕ):ℂ)⁻¹*(x:ℂ)*trace R = ((4⁻¹*x : ℝ):ℂ)*trace R := by push_cast; rfl
  rw [k₁,k₁,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

end Detached

variable (U μ β : ℝ)

/-- The interaction and the chemical potential on a site as a function of its state. -/
def siteEnergy : Fin 4 → ℝ := ![U/4+μ,-(U/4),-(U/4),U/4-μ]

theorem onsite_diagonal : onsite U μ = diagonal fun p => (siteEnergy U μ p:ℂ) := by
  have h₁ : cast parity = diagonal fun p => ((![1,-1,-1,1] p : ℤ):ℂ) := by
    have h : parity = diagonal ![1,-1,-1,1] := by decide
    rw [h]
    exact diagonal_map (map_zero (Int.castRingHom ℂ))
  have h₂ : cast charge = diagonal fun p => ((![-1,0,0,1] p : ℤ):ℂ) := by
    have h : charge = diagonal ![-1,0,0,1] := by decide
    rw [h]
    exact diagonal_map (map_zero (Int.castRingHom ℂ))
  rw [onsite,h₁,h₂,← diagonal_smul,← diagonal_smul,diagonal_sub]
  congr 1
  funext p
  fin_cases p <;> simp [siteEnergy]

/-- The exponent of the Gibbs weight on a site. The last site has no terms. -/
def siteExponent (k : ℕ) (y : Fin (k+1)) (p : Fin 4) : ℝ := if y = Fin.last k then 0 else -(β*siteEnergy U μ p)

/-- The sign of the inverse temperature. -/
def temperatureSign : ℤ := if 0 ≤ β then 1 else -1

theorem temperature_sq : temperatureSign β*temperatureSign β = 1 := by
  unfold temperatureSign
  split <;> rfl

theorem temperature_abs : (temperatureSign β:ℂ)*((|β| : ℝ):ℂ) = β := by
  unfold temperatureSign
  split
  · rename_i h
    rw [abs_of_nonneg h,Int.cast_one,one_mul]
  · rename_i h
    rw [abs_of_neg (not_le.mp h)]
    push_cast
    ring

/-- The exponent of the Gibbs weight of a finite chain. -/
theorem exponent_form (k : ℕ) : β•(-(hubbard U μ).HZ 0 (k+1)) = chainMatrix (temperatureSign β) (fun _ : Fin k => |β|) (siteExponent U μ β k) := by
  have h₁ (x : Fin k) : loc x.castSucc (diagonal fun p => (siteExponent U μ β k x.castSucc p:ℂ)) = -((β:ℂ)•loc x.castSucc (onsite U μ)) := by
    rw [onsite_diagonal,← loc_smul,← loc_neg,← diagonal_smul,diagonal_neg]
    congr 2
    funext p
    rw [siteExponent,ite_eq_right (Fin.castSucc_lt_last x).ne]
    simp
  have h₂ : loc (Fin.last k) (diagonal fun p => (siteExponent U μ β k (Fin.last k) p:ℂ)) = 0 := by
    have h : (diagonal fun p => (siteExponent U μ β k (Fin.last k) p:ℂ)) = 0 := by
      rw [← diagonal_zero]
      congr 1
      funext p
      rw [siteExponent,ite_eq_left rfl,Complex.ofReal_zero]
    rw [h,loc_zero]
  rw [chainMatrix,Fin.sum_univ_castSucc (f:=fun y : Fin (k+1) => loc y (diagonal fun p => (siteExponent U μ β k y p:ℂ))),h₂,add_zero,sum_congr rfl fun x _ => h₁ x,bonds_form,hop_sum,
    ← Complex.coe_smul]
  simp only [temperature_abs]
  rw [neg_add,neg_neg,smul_add,smul_neg,smul_sum,smul_sum,sum_neg_distrib]

theorem spin_diagonal : spin 2 = diagonal fun p => ((twiceSpin p/2 : ℝ):ℂ) := by
  have h : weight = diagonal twiceSpin := by decide
  change (2:ℂ)⁻¹•cast weight = _
  have hc : cast weight = diagonal fun p => ((twiceSpin p : ℤ):ℂ) := by
    rw [h]
    exact diagonal_map (map_zero (Int.castRingHom ℂ))
  rw [hc,← diagonal_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

/-- The product of the first spin and the total spin as a function of the state. -/
theorem first_product (k : ℕ) : loc (0 : Fin (k+1)) (spin 2)*∑ i : Fin (k+1), loc i (spin 2) = (4:ℂ)⁻¹•diagonal fun a : State k => (firstSpin a:ℂ) := by
  have h₁ : ∑ i : Fin (k+1), loc i (spin 2) = diagonal fun a : State k => ∑ i, ((twiceSpin (a i)/2 : ℝ):ℂ) := by
    ext a b
    simp only [spin_diagonal,Kpz.Experiment.loc_diagonal,Matrix.sum_apply,diagonal_apply]
    by_cases h : a = b
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h,sum_const_zero]
  rw [h₁,spin_diagonal,Kpz.Experiment.loc_diagonal,diagonal_mul_diagonal,← diagonal_smul]
  congr 1
  funext a
  simp only [Pi.smul_apply,smul_eq_mul,firstSpin,stateSpin]
  push_cast
  rw [mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- A lower bound for the correlation of the first spin with the total spin in a chain. -/
def firstBound : ℝ := Real.exp (-(2*|β|))/(4*(1+Real.exp (-(β*U/2))*Real.cosh (β*μ)))

theorem firstBound_pos : 0 < firstBound U μ β := by
  have := Real.cosh_pos (β*μ)
  unfold firstBound
  positivity

/-- The correlation of the first spin with the total spin is bounded from below uniformly in the length. -/
theorem first_bound (hk : 0 < k) : firstBound U μ β ≤ (gibbs ((hubbard U μ).HZ 0 (k+1)) β (loc 0 (spin 2)*∑ i : Fin (k+1), loc i (spin 2))).re := by
  let H := (hubbard U μ).HZ 0 (k+1)
  let r := temperatureSign β
  let v := siteExponent U μ β k
  let t : Fin k → ℝ := fun _ => |β|
  let t' : Fin k → ℝ := fun x => if x.castSucc = 0 then 0 else |β|
  let L := chainMatrix r t' v
  have hH : Hᴴ = H := (hubbard U μ).HZ_conjTranspose 0 (k+1)
  have hr := temperature_sq β
  have h₀ (x : Fin k) : 0 ≤ t' x := by
    simp only [t']
    split
    exacts [le_rfl,abs_nonneg β]
  have h₁ (x : Fin k) : t' x ≤ t x := by
    simp only [t',t]
    split
    exacts [abs_nonneg β,le_rfl]
  have hf (x : Fin k) (hx : x.castSucc = 0) : t' x = 0 := ite_eq_left hx
  have hs (y : Fin (k+1)) : v y 1 = v y 2 := rfl
  have he : Kpz.ThermalState.weight H β = NormedSpace.exp (chainMatrix r t v) := congrArg NormedSpace.exp (exponent_form U μ β k)
  -- the numerator
  have h₂ := exponential_bound hr h₀ h₁ hf hs
  have h₃ : (trace (Kpz.ThermalState.weight H β*(loc 0 (spin 2)*∑ i : Fin (k+1), loc i (spin 2)))).re = 4⁻¹*(trace (diagonal (fun a : State k => (firstSpin a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re := by
    rw [first_product,Matrix.mul_smul,trace_smul,trace_mul_comm,he,smul_eq_mul]
    have : (4:ℂ)⁻¹ = ((4⁻¹ : ℝ):ℂ) := by push_cast; rfl
    rw [this,Complex.re_ofReal_mul]
  have h₄ := detached_weight (r:=r) (v:=v) hf
  -- the denominator
  have hzero : (0 : Fin (k+1)) ≠ Fin.last k := fun hh => hk.ne (congrArg Fin.val hh)
  have hv (p : Fin 4) : v 0 p = -(β*siteEnergy U μ p) := ite_eq_right hzero
  have h₅ : ‖chainMatrix r t v-L‖ ≤ 2*|β| := by
    let x₀ : Fin k := ⟨0,hk⟩
    have hd : chainMatrix r t v-L = ((r:ℂ)*(|β|:ℝ))•pairHom (n:=k+1) (x:=x₀.val) (by omega) kin := by
      rw [show chainMatrix r t v-L = ∑ x : Fin k, ((r:ℂ)*((t x-t' x : ℝ):ℂ))•pairHom (n:=k+1) (x:=x.val) (by omega) kin by
        simp only [L,chainMatrix]
        rw [add_sub_add_right_eq_sub,← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sub_smul]
        congr 1
        push_cast
        ring]
      refine (sum_eq_single x₀ (fun x _ hx => ?_) (fun hh => (hh (mem_univ _)).elim)).trans ?_
      · have hx' : x.castSucc ≠ 0 := fun hh => hx (Fin.ext (show x.val = 0 from congrArg Fin.val hh))
        have : t x-t' x = 0 := by
          simp only [t,t']
          rw [ite_eq_right hx',sub_self]
        rw [this,Complex.ofReal_zero,mul_zero,zero_smul]
      · have : t x₀-t' x₀ = |β| := by
          simp only [t,t']
          rw [ite_eq_left (show x₀.castSucc = 0 from rfl),sub_zero]
        rw [this]
    rw [hd,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
    have hr' : ‖(r:ℂ)‖ = 1 := by
      simp only [r,temperatureSign]
      split <;> simp
    rw [hr',one_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (kin_norm x₀) (abs_nonneg β)
  have hA : (chainMatrix r t v)ᴴ = chainMatrix r t v := by
    rw [← exponent_form,conjTranspose_smul,conjTranspose_neg,star_trivial]
    exact congrArg (fun X => β•(-X)) hH
  have hL : Lᴴ = L := by
    have hk₁ (x : Fin k) : (pairHom (n:=k+1) (x:=x.val) (by omega) kin)ᴴ = pairHom (n:=k+1) (x:=x.val) (by omega) kin := by
      have h := (map_star (Kpz.Experiment.padStar (d:=4) (r:=2) (L:=k+1) (o:=x.val) (by omega) 0) (base kin)).symm
      rw [Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,← base_transpose,pair_conserved.2.2.2.2.2.2] at h
      exact h
    simp only [L,chainMatrix,conjTranspose_add,conjTranspose_sum,conjTranspose_smul,hk₁,conjTranspose_loc,diagonal_conjTranspose]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      congr 1
      simp
  have hw (X : Obs 4 (k+1)) : partition (-X) 1 = trace (NormedSpace.exp X) := by rw [partition,Kpz.ThermalState.weight,one_smul,neg_neg]
  have h₆ : (partition H β).re ≤ Real.exp (2*|β|)*(trace (NormedSpace.exp L)).re := by
    have h := partition_change (H:=-chainMatrix r t v) (L:=-L) (by rw [conjTranspose_neg,hA]) (by rw [conjTranspose_neg,hL])
    rw [hw,hw,neg_sub_neg,norm_sub_rev] at h
    rw [partition,he]
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₅) ?_)
    rw [← hw]
    exact (partition_pos (-L) 1 (by rw [conjTranspose_neg,hL])).le
  have hZ := partition_pos H β hH
  have hZ' : 0 < (trace (NormedSpace.exp L)).re := by
    rw [← hw]
    exact partition_pos (-L) 1 (by rw [conjTranspose_neg,hL])
  -- the ratio
  have h₇ : (gibbs H β (loc 0 (spin 2)*∑ i : Fin (k+1), loc i (spin 2))).re = (trace (Kpz.ThermalState.weight H β*(loc 0 (spin 2)*∑ i : Fin (k+1), loc i (spin 2)))).re/(partition H β).re := by
    have hc : partition H β = (((partition H β).re : ℝ):ℂ) := Complex.ext (by simp) (by rw [partition_im H β hH]; simp)
    rw [gibbs,hc,Complex.div_ofReal_re,Complex.ofReal_re]
  let c := 1+Real.exp (-(β*U/2))*Real.cosh (β*μ)
  have hc : 0 < c := by
    have := Real.cosh_pos (β*μ)
    positivity
  have h₈ : ∑ p, Real.exp (v 0 p) = 2*Real.exp (β*U/4)*c := by
    have e₀ : Real.exp (v 0 0) = Real.exp (β*U/4)*(Real.exp (-(β*U/2))*Real.exp (-(β*μ))) := by
      rw [hv,← Real.exp_add,← Real.exp_add]
      congr 1
      change -(β*(U/4+μ)) = _
      ring
    have e₁ : Real.exp (v 0 1) = Real.exp (β*U/4) := by
      rw [hv]
      congr 1
      change -(β*-(U/4)) = _
      ring
    have e₂ : Real.exp (v 0 2) = Real.exp (β*U/4) := e₁
    have e₃ : Real.exp (v 0 3) = Real.exp (β*U/4)*(Real.exp (-(β*U/2))*Real.exp (β*μ)) := by
      rw [hv,← Real.exp_add,← Real.exp_add]
      congr 1
      change -(β*(U/4-μ)) = _
      ring
    rw [Fin.sum_univ_four,e₀,e₁,e₂,e₃]
    simp only [c]
    rw [Real.cosh_eq]
    ring
  have h₉ : Real.exp (v 0 1)+Real.exp (v 0 2) = 2*Real.exp (β*U/4) := by
    have e₁ : Real.exp (v 0 1) = Real.exp (β*U/4) := by
      rw [hv]
      congr 1
      change -(β*-(U/4)) = _
      ring
    rw [← hs 0,e₁]
    ring
  rw [h₈,h₉,mul_assoc] at h₄
  have h₁₀ := mul_left_cancel₀ (by positivity : 2*Real.exp (β*U/4) ≠ 0) h₄
  rw [h₇,h₃,le_div_iff₀ hZ]
  have h₁₁ : (partition H β).re ≤ Real.exp (2*|β|)*(c*(trace (diagonal (fun a : State k => (firstSpin a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re) := by
    refine h₆.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← h₁₀]
    exact mul_le_mul_of_nonneg_left h₂ hc.le
  have hb : firstBound U μ β = Real.exp (-(2*|β|))/(4*c) := rfl
  rw [hb]
  refine (mul_le_mul_of_nonneg_left h₁₁ (by positivity)).trans (le_of_eq ?_)
  have hx : Real.exp (-(2*|β|))*Real.exp (2*|β|) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  generalize (trace (diagonal (fun a : State k => (firstSpin a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re = N
  calc _ = (Real.exp (-(2*|β|))*Real.exp (2*|β|))*(c/c)*(4⁻¹*N) := by ring
    _ = _ := by rw [hx,div_self hc.ne',one_mul,one_mul]

/-- The overlap of the spin current with the corrected charge is the limit of the correlation of the first spin with the total spin, up to a factor. -/
theorem overlap_limit (hU : U ≠ 0) :
    Tendsto (fun n => 2/U*(gibbs ((hubbard U μ).HZ 0 (n+1)) β (loc 0 (spin 2)*∑ i : Fin (n+1), loc i (spin 2))).re) atTop (𝓝 (spinOverlap U μ β)) := by
  exact (spin_boundary U μ hU).end_susceptibility (r:=2) (hubbard_isotropic U μ)
    (fun c => match c with | none => Nat.le_succ 1 | some _ => le_rfl) rfl β

/-- The overlap has the sign of the interaction and is bounded from below at every temperature. -/
theorem overlap_bound (hU : U ≠ 0) : firstBound U μ β ≤ U/2*spinOverlap U μ β := by
  have h := (overlap_limit U μ β hU).const_mul (U/2)
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : U/2*(2/U) = 1 := by field_simp
  rw [← mul_assoc,hc,one_mul]
  exact first_bound U μ β hn

theorem overlap_ne (hU : U ≠ 0) : spinOverlap U μ β ≠ 0 := by
  intro h
  have hb := overlap_bound U μ β hU
  rw [h,mul_zero] at hb
  exact (firstBound_pos U μ β).not_ge hb

/-- Superdiffusion with the exponent three halves of every spin component in the Hubbard chain, at every temperature, every chemical potential and every nonzero interaction. -/
theorem spin_three_halves (hU : U ≠ 0) {a : Fin 3 → ℝ} (ha : Kpz.ThermalTransport.FiniteRow.component spin a ≠ 0) :
    Kpz.ThermalCurrent.ThreeHalves (hubbard U μ) (Kpz.ThermalTransport.FiniteRow.component spin a) β :=
  (spin_transport hU μ).2.2.2.2 β (overlap_ne U μ β hU) a ha

end Kpz.Hubbard
