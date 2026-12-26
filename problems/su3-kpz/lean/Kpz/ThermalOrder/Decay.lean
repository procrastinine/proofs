import Kpz.ThermalState.Admissible
import Kpz.ThermalTransport.Deviation

/-!
# Letters that are far from all other factors

The state of an open chain decorrelates exponentially, uniformly in the length. If a factor of a product has mean zero and is separated from all other factors, then the expectation of the
product is therefore exponentially small in the separation.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ}

/-- The operator acts only on sites at distance at most `l` from `x`. -/
def Near (l x : ℝ) (X : Obs d n) : Prop := Avoid (fun i => l < |(i.val:ℝ)-x|) X

/-- The operator is a product of two contractions, one to the left and one to the right of the interval of half the width `g` around `a`. -/
def Apart (a g : ℝ) (X : Obs d n) : Prop :=
  ∃ U V : Obs d n, X = U*V ∧ ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧ Avoid (fun i => a-g < (i.val:ℝ)) U ∧ Avoid (fun i => (i.val:ℝ) < a+g) V

variable [NeZero d]

theorem commute_real {a b : ℝ} {X Y : Obs d n} (h : a < b) (hx : Avoid (fun i => a < (i.val:ℝ)) X) (hy : Avoid (fun i => (i.val:ℝ) < b) Y) : Commute X Y := by
  refine commute_separate (p:=⌈b⌉₊) (hx.mono fun i hi => ?_) (hy.mono fun i hi => ?_)
  · exact h.trans_le ((Nat.le_ceil b).trans (by exact_mod_cast hi))
  · exact Nat.lt_ceil.mp hi

theorem Apart.one (a g : ℝ) : Apart a g (1 : Obs d n) := ⟨1,1,(one_mul 1).symm,norm_one.le,norm_one.le,Avoid.one,Avoid.one⟩

omit [NeZero d] in
theorem short {X Y : Obs d n} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  nlinarith [norm_nonneg X,norm_nonneg Y]

theorem Apart.mul {a g : ℝ} (hg : 0 < g) {X Y : Obs d n} (hx : Apart a g X) (hy : Apart a g Y) : Apart a g (X*Y) := by
  obtain ⟨U,V,rfl,nu,nv,hu,hv⟩ := hx
  obtain ⟨U',V',rfl,nu',nv',hu',hv'⟩ := hy
  refine ⟨U*U',V*V',?_,short nu nu',short nv nv',hu.mul hu',hv.mul hv'⟩
  have h : V*U' = U'*V := (commute_real (by linarith) hu' hv).eq.symm
  calc _ = U*(V*U')*V' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

theorem Apart.adjoint {a g : ℝ} (hg : 0 < g) {X : Obs d n} (hx : Apart a g X) : Apart a g Xᴴ := by
  obtain ⟨U,V,rfl,nu,nv,hu,hv⟩ := hx
  refine ⟨Uᴴ,Vᴴ,?_,(Matrix.l2_opNorm_conjTranspose U).trans_le nu,(Matrix.l2_opNorm_conjTranspose V).trans_le nv,hu.adjoint,hv.adjoint⟩
  rw [conjTranspose_mul]
  exact (commute_real (by linarith) hu.adjoint hv.adjoint).eq.symm

theorem Near.apart {a g l x : ℝ} {X : Obs d n} (h : Near l x X) (hn : ‖X‖ ≤ 1) (hx : g+l ≤ |x-a|) : Apart a g X := by
  rcases le_abs.mp hx with hc | hc
  · exact ⟨1,X,(one_mul X).symm,norm_one.le,hn,Avoid.one,h.mono fun i hi => by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
  · exact ⟨X,1,(mul_one X).symm,hn,norm_one.le,h.mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _),Avoid.one⟩

theorem Near.commute {a g l : ℝ} {X Y : Obs d n} (h : Near l a X) (hy : Apart a g Y) (hl : l < g) : Commute X Y := by
  obtain ⟨U,V,rfl,_,_,hu,hv⟩ := hy
  refine Commute.mul_right (commute_real (a:=a-g) (b:=a-l) (by linarith) hu (h.mono fun i hi => ?_)).symm (commute_real (a:=a+l) (b:=a+g) (by linarith) (h.mono fun i hi => ?_) hv)
  · rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)

variable (η : Bond d) (β : ℝ)

/-- Exponential decorrelation in all open chains with one constant and one rate for all temperatures above a given one, with or without a field. -/
theorem decorrelation_all : ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧ ∀ {ψ : One d}, Admissible η ψ → ∀ s : ℝ, |s| ≤ |β| → ∀ (n : ℕ) (X Y : Obs d (n+1)) (a b : ℝ), a < b → Avoid (fun i => a < (i.val:ℝ)) X → Avoid (fun i => (i.val:ℝ) < b) Y →
    ‖connected (fieldEnergy η s ψ n) 1 X Y‖ ≤ K*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖ := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η (β/2))
  have hq := B.rate
  have hq₀ := B.qpos
  let κ := Real.log B.q/2
  have hκ : 0 < κ := div_pos (Real.log_pos hq) two_pos
  have hB : 0 ≤ B.coeff := by
    have := B.single_pos
    unfold Buffer.coeff
    positivity
  let K := (1+B.coeff)*Real.exp (4*κ)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  refine ⟨K,κ,hK,hκ,fun {ψ} hψ s hs n X Y a b hab hx hy => ?_⟩
  have hH := hψ.exponent s n
  have hpos : 0 ≤ K*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖ := by positivity
  have hscalar (z : ℂ) (Z : Obs d (n+1)) : connected (fieldEnergy η s ψ n) 1 (z•1) Z = 0 := by
    rw [connected,smul_mul_assoc,one_mul,gibbs_smul,gibbs_smul,gibbs_one _ _ hH,mul_one,sub_self]
  have hscalar' (z : ℂ) (Z : Obs d (n+1)) : connected (fieldEnergy η s ψ n) 1 Z (z•1) = 0 := by
    rw [connected,mul_smul_comm,mul_one,gibbs_smul,gibbs_smul,gibbs_one _ _ hH,mul_one,mul_comm,sub_self]
  by_cases ha : a < 0
  · have hX := scalar_of_avoid (X:=X) fun i => hx i (ha.trans_le (Nat.cast_nonneg _))
    rw [hX,hscalar,norm_zero,← hX]
    exact hpos
  by_cases hb : (n:ℝ) < b
  · have hY := scalar_of_avoid (X:=Y) fun i => hy i (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hb)
    rw [hY,hscalar',norm_zero,← hY]
    exact hpos
  rw [not_lt] at ha hb
  let p := ⌊a⌋₊
  let r := ⌈b⌉₊
  have h₁ : Before (p+1) X := hx.mono fun i hi => (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast hi)
  have h₂ : After r Y := hy.mono fun i hi => Nat.lt_ceil.mp hi
  have h₃ : r ≤ n+1 := (Nat.ceil_le.mpr hb).trans (Nat.le_succ n)
  have h₄ : (p:ℝ) ≤ a := Nat.floor_le ha
  have h₅ : b ≤ r := Nat.le_ceil b
  let t := (r-(p+2))/2
  have ht : t = 0 ∨ p+1+2*t+1 ≤ r := by
    by_cases h : t = 0
    · exact Or.inl h
    · right
      simp only [t] at h ⊢
      omega
  have hβ : correctionBound η (s/2) ≤ correctionBound η (β/2) := correctionBound_mono η (by rw [abs_div,abs_div]; gcongr)
  have h := polarized_decay η univ hψ.conserved hψ.herm B hβ h₁ h₂ h₃ ht
  rw [← fieldEnergy_all] at h
  have hl : (b-a)-4 ≤ 2*t := by
    have h₆ : r ≤ p+2+2*t+1 := by simp only [t]; omega
    have h₇ : (r:ℝ) ≤ p+2+2*t+1 := by exact_mod_cast h₆
    linarith
  have he : Real.exp (κ*(b-a))*Real.exp (-(4*κ)) ≤ B.q^t := by
    rw [← Real.exp_add,← Real.exp_log (pow_pos hq₀ t),Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have : κ*(b-a)+-(4*κ) = κ*((b-a)-4) := by ring
    rw [this]
    calc _ ≤ κ*(2*t) := mul_le_mul_of_nonneg_left hl hκ.le
      _ = _ := by simp only [κ]; ring
  have hc := mul_le_mul_of_nonneg_left he (norm_nonneg (connected (fieldEnergy η s ψ n) 1 X Y))
  have hc' := (hc.trans h).trans (show B.coeff*‖X‖*‖Y‖ ≤ (1+B.coeff)*‖X‖*‖Y‖ by gcongr; linarith)
  calc _ = ‖connected (fieldEnergy η s ψ n) 1 X Y‖*(Real.exp (κ*(b-a))*Real.exp (-(4*κ)))*(Real.exp (-(κ*(b-a)))*Real.exp (4*κ)) := by
        have e₁ : Real.exp (κ*(b-a))*Real.exp (-(κ*(b-a))) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        have e₂ : Real.exp (-(4*κ))*Real.exp (4*κ) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
        linear_combination (-‖connected (fieldEnergy η s ψ n) 1 X Y‖)*(e₁*Real.exp (-(4*κ))*Real.exp (4*κ)+e₂)
    _ ≤ (1+B.coeff)*‖X‖*‖Y‖*(Real.exp (-(κ*(b-a)))*Real.exp (4*κ)) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by simp only [K]; ring

theorem decorrelation_uniform {ψ : One d} (hψ : Admissible η ψ) : ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧ ∀ s : ℝ, |s| ≤ |β| → ∀ (n : ℕ) (X Y : Obs d (n+1)) (a b : ℝ), a < b → Avoid (fun i => a < (i.val:ℝ)) X → Avoid (fun i => (i.val:ℝ) < b) Y →
    ‖connected (fieldEnergy η s ψ n) 1 X Y‖ ≤ K*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖ := by
  obtain ⟨K,κ,hK,hκ,h⟩ := decorrelation_all η β
  exact ⟨K,κ,hK,hκ,h hψ⟩

/-- Exponential decorrelation at one temperature. -/
theorem decorrelation {ψ : One d} (hψ : Admissible η ψ) : ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧ ∀ (n : ℕ) (X Y : Obs d (n+1)) (a b : ℝ), a < b → Avoid (fun i => a < (i.val:ℝ)) X → Avoid (fun i => (i.val:ℝ) < b) Y →
    ‖connected (fieldEnergy η β ψ n) 1 X Y‖ ≤ K*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖ := by
  obtain ⟨K,κ,hK,hκ,h⟩ := decorrelation_uniform η β hψ
  exact ⟨K,κ,hK,hκ,h β le_rfl⟩

/-- A centred factor that is far from all others makes an expectation small. -/
theorem isolated {K κ : ℝ} (hK : 0 ≤ K) {H : Obs d n} (hH : Hᴴ = H)
    (hd : ∀ (X Y : Obs d n) (a b : ℝ), a < b → Avoid (fun i => a < (i.val:ℝ)) X → Avoid (fun i => (i.val:ℝ) < b) Y → ‖connected H β X Y‖ ≤ K*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖)
    {a g l : ℝ} (hl₀ : 0 ≤ l) (hl : l < g) {A Y : Obs d n} (ha : Near l a A) (hn : ‖A‖ ≤ 1) (hz : gibbs H β A = 0) (hy : Apart a g Y) :
    ‖gibbs H β (A*Y)‖ ≤ 2*K*Real.exp (-(κ*(g-l))) := by
  obtain ⟨U,V,rfl,nu,nv,hu,hv⟩ := hy
  have ha₁ : Avoid (fun i => (i.val:ℝ) < a-l) A := ha.mono fun i hi => by
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have ha₂ : Avoid (fun i => a+l < (i.val:ℝ)) A := ha.mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hc : A*U = U*A := (commute_real (by linarith) hu ha₁).eq.symm
  have hu₁ : Avoid (fun i => a+l < (i.val:ℝ)) U := hu.mono fun i hi => lt_of_le_of_lt (by have := hl₀; linarith) hi
  have hE : 0 ≤ K*Real.exp (-(κ*(g-l))) := by positivity
  have h₁ : ‖gibbs H β (U*A)‖ ≤ K*Real.exp (-(κ*(g-l))) := by
    have h := hd U A (a-g) (a-l) (by linarith) hu ha₁
    rw [connected,hz,mul_zero,sub_zero,show a-l-(a-g) = g-l by ring] at h
    refine h.trans ?_
    calc _ ≤ K*Real.exp (-(κ*(g-l)))*1*1 := by gcongr
      _ = _ := by ring
  have h₂ : ‖connected H β (U*A) V‖ ≤ K*Real.exp (-(κ*(g-l))) := by
    have h := hd (U*A) V (a+l) (a+g) (by linarith) (hu₁.mul ha₂) hv
    rw [show a+g-(a+l) = g-l by ring] at h
    refine h.trans ?_
    calc _ ≤ K*Real.exp (-(κ*(g-l)))*1*1 := by gcongr; exact short nu hn
      _ = _ := by ring
  have h₃ : ‖gibbs H β V‖ ≤ 1 := (norm_gibbs_le H V β hH).trans nv
  have h : gibbs H β (A*(U*V)) = connected H β (U*A) V+gibbs H β (U*A)*gibbs H β V := by rw [connected,sub_add_cancel,← hc,Matrix.mul_assoc]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ K*Real.exp (-(κ*(g-l)))+K*Real.exp (-(κ*(g-l)))*1 := by gcongr
    _ = _ := by ring

end Kpz.ThermalOrder
