module

public import Squeezing.GraphDynamicsEvolution

@[expose] public section

/-!
# Choice of a uniform barrier and its decay rate
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open Filter
open scoped Topology

variable {C a b θ σ γ d r R : ℝ} {A : Op N}

structure Scale (C a b θ σ γ d r : ℝ) : Prop where
  size : 0 ≤ C
  coeff : 0 < a
  remainder : 0 ≤ b
  margin : 0 < θ
  fraction : 0 < σ
  length : σ ≤ 1
  separation : 8*σ ≤ θ
  low : 30*C*σ ≤ γ/4
  high : b*σ ≤ γ
  gap : 0 < γ
  effective : γ = a*θ/4
  energy : γ ≤ d
  cap : (20*C)^2 ≤ d*γ
  positive : 0 ≤ r
  decay : r < 1
  ratio : d-γ/4 ≤ d*r

theorem scale_exists (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    ∃ σ γ d r, Scale C a b θ σ γ d r := by
  let γ := a*θ/4
  let d := γ + (20*C)^2/γ
  let σ := min 1 (min (θ/8) (γ / (120*C+b+1)))
  have hg : 0 < γ := by unfold γ; positivity
  have hd : 0 < d := by unfold d; positivity
  have hs : 0 < σ := by unfold σ; positivity
  have he : γ ≤ d := le_add_of_nonneg_right (by positivity)
  have ht := (le_div_iff₀ (show 0 < 120*C+b+1 by positivity)).mp
    (show σ ≤ γ/(120*C+b+1) from (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨σ,γ,d,1-γ/(4*d),hC,ha,hb,hθ,hs,min_le_left _ _,?_,?_,?_,hg,rfl,he,?_,?_,?_,?_⟩
  · linarith only [show σ ≤ θ/8 from (min_le_right _ _).trans (min_le_left _ _)]
  · linarith only [ht,mul_nonneg hb hs.le,hs]
  · linarith only [ht,mul_nonneg hC hs.le,hs]
  · rw [show d*γ = γ^2+(20*C)^2 by unfold d; field_simp]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [he,hd]
  · exact sub_lt_self _ (by positivity)
  · exact le_of_eq (by field_simp)

theorem Scale.edge (s : Scale C a b θ σ γ d r) (hn : 8 ≤ θ*N) :
    θ*N/2 ≤ ((⌊θ*N⌋₊ - (2*⌊σ*N⌋₊+1) : ℕ) : ℝ) := by
  have hm := Nat.floor_le (mul_nonneg s.fraction.le (Nat.cast_nonneg N))
  have hL := Nat.lt_floor_add_one (θ*N)
  have hs := mul_le_mul_of_nonneg_right s.separation (Nat.cast_nonneg N)
  have h : 2*⌊σ*N⌋₊+1 ≤ ⌊θ*N⌋₊ := by
    exact_mod_cast (show 2*(⌊σ*N⌋₊:ℝ)+1 ≤ ↑⌊θ*N⌋₊ by linarith only [hm,hL,hs,hn])
  rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only [hm,hL,hs,hn]

theorem Scale.barrier (s : Scale C a b θ σ γ d r) (hn : 8 ≤ θ*N)
    (hR : R ≤ σ*N) (hw : Controlled A R C) (hc : Coercive A ⌊θ*N⌋₊ R a b) :
    Barrier (restrict A ⌊θ*N⌋₊) ⌊θ*N⌋₊ ⌊σ*N⌋₊ (d*N) (γ*N) r := by
  have hN : 0 < (N:ℝ) := by
    by_contra! h
    linarith only [hn,mul_nonpos_of_nonneg_of_nonpos s.margin.le h]
  have hp := hw.compress ⌊θ*N⌋₊
  have hd := s.gap.trans_le s.energy
  have hC := s.size
  have hR' := zero_le_one.trans hw.radius
  have hσ := s.fraction
  refine ⟨mul_pos hd hN,mul_pos s.gap hN,mul_le_mul_of_nonneg_right s.energy hN.le,
    s.positive,?_,hp.symm,hp.band,fun v => below_cut _ _,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right s.ratio hN.le]
  · intro v hv
    have ht := (hp.action v).trans (mul_le_mul_of_nonneg_left (hv.shifted_norm hR')
      (by positivity))
    rw [←mul_assoc,Nat.cast_mul,Nat.cast_ofNat] at ht
    apply ht.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hm := Nat.floor_le (mul_nonneg hσ.le hN.le)
    linarith only [mul_le_mul_of_nonneg_left hm hC,mul_le_mul_of_nonneg_left hR hC,
      mul_le_mul_of_nonneg_right s.low hN.le]
  intro v hv hl
  constructor
  · have hl' := (mul_le_mul_of_nonneg_right (s.edge hn) (sq_nonneg ‖v‖)).trans
      (hl.shifted_form hR')
    have he := (mul_le_mul_of_nonneg_left hl' s.coeff.le).trans (hc.compress v hv)
    have hb' := (mul_le_mul_of_nonneg_left hR s.remainder).trans
      ((mul_assoc b σ (N:ℝ)).symm.le.trans (mul_le_mul_of_nonneg_right s.high hN.le))
    have h₁ := mul_le_mul_of_nonneg_right hb' (sq_nonneg ‖v‖)
    linarith only [he,h₁,congrArg (fun z => z*N*‖v‖^2) s.effective]
  have hr := hR.trans ((mul_le_mul_of_nonneg_right s.length hN.le).trans_eq (one_mul _))
  have he : ‖restrict A ⌊θ*N⌋₊ v‖ ≤ (20*C)*N*‖v‖ := by
    apply (hp.global v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hr hC]
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.cap
    (sq_nonneg (N:ℝ))) (sq_nonneg ‖v‖)).trans_eq (by ring)


def rate (σ r : ℝ) := Real.exp ((r-1)*σ/4)

theorem Scale.rate_range (s : Scale C a b θ σ γ d r) : 0 < rate σ r ∧ rate σ r < 1 := by
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr s.decay) s.fraction)
    (by norm_num)

theorem Scale.exponential (s : Scale C a b θ σ γ d r) (hn : 2 ≤ σ*N) :
    r^⌊σ*N⌋₊ ≤ (rate σ r)^N * (rate σ r)^N := by
  have he : r ≤ Real.exp (r-1) := by linarith only [Real.add_one_le_exp (r-1)]
  apply (pow_le_pow_left₀ s.positive he _).trans
  rw [rate,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  have hf : σ*N/2 ≤ (⌊σ*N⌋₊:ℝ) := by linarith only [hn,Nat.lt_floor_add_one (σ*N)]
  linarith only [mul_le_mul_of_nonpos_right hf (sub_nonpos.mpr s.decay.le)]

theorem Scale.eventual (s : Scale C a b θ σ γ d r) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ θ*n ∧
      ∀ w : ℝ, w ≤ σ*n → n * escape n ⌊σ*n⌋₊ w C r ≤ rate σ r ^ n := by
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hθ := (hN.const_mul_atTop s.margin).eventually (eventually_ge_atTop 8)
  have hσ := (hN.const_mul_atTop s.fraction).eventually (eventually_ge_atTop 2)
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 2 s.rate_range.1.le
    s.rate_range.2).const_mul (20*C)
  rw [mul_zero] at hh
  filter_upwards [hθ,hσ,hh.eventually_lt_const zero_lt_one] with n h₁ h₂ h₃
  refine ⟨h₁,?_⟩
  intro w hw
  have hc := s.size
  have hr := s.positive
  have ht := s.rate_range.1
  have hn := hw.trans ((mul_le_mul_of_nonneg_right s.length (Nat.cast_nonneg n)).trans_eq
    (one_mul _))
  unfold escape
  calc
    _ ≤ (n:ℝ) * (r^⌊σ*n⌋₊ * (10*C*(n+(n:ℝ)))) := by gcongr
    _ ≤ (n:ℝ) * (rate σ r ^ n * rate σ r ^ n * (10*C*(n+(n:ℝ)))) := by
      gcongr
      exact s.exponential h₂
    _ = (20*C*((n:ℝ)^2 * rate σ r ^ n)) * rate σ r ^ n := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₃.le (pow_nonneg ht.le n)).trans_eq (one_mul _)

end Squeezing.GraphDynamics
