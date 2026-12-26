import Kpz.ThermalOrder.OneSize

/-!
# Averages over several sizes of the cutoff

All estimates at one size of the cutoff are collected for a block with averaged edges. An average over several sizes then reduces the products of three operators, because their contributions for different sizes are nearly uncorrelated.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

theorem Loose.symm {g : ℝ} {q q' : ℝ × (Fin 3 → ℝ)} (h : Loose g q q') : Loose g q' q := by
  unfold Loose at *
  rw [add_comm q'.1 q.1]
  exact h.symm

section family
variable {d n : ℕ} [NeZero d] {H₀ H : Obs d n} {β C κ g a N : ℝ}

/-- An average of nearly uncorrelated operators. -/
theorem cloud_average (hR : Rates H β C κ) (hg : 0 < g) {M : ℕ} (hM : 0 < M) (X : ℕ → Obs d n) (S : ℕ → Set (ℝ × (Fin 3 → ℝ))) (hX : ∀ ν < M, ∃ N', Cloud H β (S ν) N' (X ν) ∧ N' ≤ N)
    (hS : ∀ ν < M, ∀ q ∈ S ν, 0 ≤ q.1 ∧ ∀ s t, s ≠ t → q.1+q.1+g ≤ |q.2 s-q.2 t|) (hl : ∀ ν < M, ∀ ν' < ν, ∀ q ∈ S ν, ∀ q' ∈ S ν', Loose g q' q) (ha : ∀ ν < M, deviation H β (X ν) ≤ a) :
    deviation H β ((M:ℂ)⁻¹•∑ ν ∈ range M, X ν) ≤ a/√M+√(4*C*Real.exp (-(κ*g)))*N := by
  have hH := hR.herm
  have hC := hR.one_le
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have ha₀ : 0 ≤ a := (dev_nonneg _ _ _).trans (ha 0 hM)
  have hN : 0 ≤ N := by
    obtain ⟨N',h,h'⟩ := hX 0 hM
    exact h.nonneg.trans h'
  let e := 4*C*Real.exp (-(κ*g))
  have he : 0 ≤ e := by positivity
  have cov (ν : ℕ) (h : ν < M) (ν' : ℕ) (h' : ν' < M) : ‖covariance H (X ν) (X ν') β‖ ≤ (if ν = ν' then a^2 else 0)+e*N^2 := by
    by_cases hν : ν = ν'
    · subst hν
      rw [ite_eq_left rfl]
      have := (covariance_bound (β:=β) hH (X ν) (X ν)).trans (mul_le_mul (ha ν h) (ha ν h) (dev_nonneg _ _ _) ha₀)
      have : 0 ≤ e*N^2 := by positivity
      linarith
    · rw [ite_eq_right hν,zero_add]
      obtain ⟨N₁,c₁,b₁⟩ := hX ν h
      obtain ⟨N₂,c₂,b₂⟩ := hX ν' h'
      refine (c₁.orth hR hg c₂ (hS ν h) (hS ν' h') fun q hq q' hq' => ?_).trans (mul_le_mul_of_nonneg_left ((mul_le_mul b₁ b₂ c₂.nonneg hN).trans_eq (sq N).symm) he)
      rcases Nat.lt_or_gt_of_ne hν with h₁ | h₁
      · exact hl ν' h' ν h₁ q' hq' q hq
      · exact (hl ν h ν' h₁ q hq q' hq').symm
  have key : deviation H β (∑ ν ∈ range M, X ν)^2 ≤ M*a^2+M^2*(e*N^2) := by
    refine (dev_double hH _ X).trans ((sum_le_sum fun ν hν => sum_le_sum fun ν' hν' => cov ν (mem_range.mp hν) ν' (mem_range.mp hν')).trans_eq ?_)
    simp only [sum_add_distrib,sum_ite_eq,sum_const,card_range,nsmul_eq_mul]
    rw [sum_congr rfl fun ν hν => ite_eq_left hν,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [dev_smul hH,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hM']
  refine le_of_sq_le_sq (key.trans ?_) (by positivity)
  have h₁ : M*(a/√M+√e*N) = √M*a+M*(√e*N) := by
    have : √(M:ℝ)*√M = M := Real.mul_self_sqrt hM'.le
    have h₂ : √(M:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM').ne'
    field_simp
    nlinarith
  change _ ≤ (M*(a/√M+√e*N))^2
  rw [h₁]
  have h₂ : (√(M:ℝ)*a+M*(√e*N))^2 = M*a^2+M^2*(e*N^2)+2*(√M*a)*(M*(√e*N)) := by
    have h₃ := Real.sq_sqrt hM'.le
    have h₄ := Real.sq_sqrt he
    calc _ = (√(M:ℝ))^2*a^2+M^2*((√e)^2*N^2)+2*(√M*a)*(M*(√e*N)) := by ring
      _ = _ := by rw [h₃,h₄]
  rw [h₂]
  have : 0 ≤ 2*(√M*a)*(M*(√e*N)) := by positivity
  linarith

end family

section small
variable {d n : ℕ} [NeZero d]

/-- A small operator is close to the time derivative of zero. -/
theorem Prim.small {H Y : Obs d (n+1)} {β e' : ℝ} {P : Fin (n+1) → Prop} (hH : Hᴴ = H) (h : deviation H β Y ≤ e') : Prim H₀ H β P 0 e' 0 Y :=
  ⟨0,(dev_zero hH).le,by rw [map_zero]; exact (dev_sub hH 0 Y).trans (by rw [dev_zero hH,zero_add]; exact h),norm_zero.le,Avoid.zero⟩

end small

section weights
variable {x : ℤ} {h w : ℕ}

theorem ramp_bell (hw : 0 < w) : Bell (ramp x h w) 1 (w:ℝ)⁻¹ x (h+2*w) := by
  refine ⟨ramp_norm hw,fun y => ?_,fun y hy => ?_⟩
  · have := gradient_norm (a:=x) (h:=h) hw (y+1)
    rwa [add_sub_cancel_right] at this
  · have := ramp_support hy
    push_cast
    omega

theorem gradient_bell (hw : 0 < w) : Bell (fun y => ramp x h w y-ramp x h w (y-1)) (w:ℝ)⁻¹ (2*((w:ℝ)^2)⁻¹) x (h+2*w) := by
  refine ⟨gradient_norm hw,fun y => gradient_step hw y,fun y hy => ?_⟩
  have := gradient_support hy
  push_cast
  omega

theorem gradient_total' (hw : 0 < w) (s : Finset ℤ) : ∑ y ∈ s, ‖(ramp x h w y-ramp x h w (y-1))-(ramp x h w (y-1)-ramp x h w (y-1-1))‖^2 ≤ (√(16/w))^2 := by
  rw [Real.sq_sqrt (by positivity)]
  let G : ℤ → ℂ := fun y => ramp x h w y-ramp x h w (y-1)
  have h₁ (y : ℤ) : ‖G y-G (y-1)‖^2 ≤ 2*‖G y‖^2+2*‖G (y-1)‖^2 := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (G y) (G (y-1))) 2
    nlinarith [sq_nonneg (‖G y‖-‖G (y-1)‖)]
  have h₂ : ∑ y ∈ s, ‖G (y-1)‖^2 ≤ 4/w := by
    have h₃ := gradient_total (a:=x) (h:=h) hw (s.map ⟨fun y => y-1,fun a b h => by simpa using h⟩)
    rwa [sum_map] at h₃
  refine (sum_le_sum fun y _ => h₁ y).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₃ := gradient_total (a:=x) (h:=h) hw s
  change ∑ y ∈ s, ‖G y‖^2 ≤ _ at h₃
  calc _ ≤ 2*(4/(w:ℝ))+2*(4/w) := by linarith
    _ = _ := by ring

end weights

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ b K Λ N A₀ e₀ N₀ : ℝ} {ι : Type} [Fintype ι] {D j : ι → ℤ → Obs d (n+1)} {c : ι × ι → ℂ} {z u : ℤ → Obs d (n+1)} {s : ι → ι → ℂ} {l L m M₀ P₀ J g G q₀ J₁ h w : ℕ}
  {x lo hi : ℤ} {ê : ℕ → ℝ} {ϑ : ℝ} {P : Fin (n+1) → Prop}

/-- The data for a block of `h` sites that begins at `x`, with edges of width `w`. The largest size is `2^J₁*q₀`, and `ê q` is the error of the primitives at the scale `q`. -/
structure Stage (H₀ H : Obs d (n+1)) (β C κ : ℝ) (l L : ℕ) (b K : ℝ) (D j : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (z u : ℤ → Obs d (n+1)) (m : ℕ) (s : ι → ι → ℂ) (x : ℤ) (h w : ℕ) (lo hi : ℤ) (Λ : ℝ) (ê : ℕ → ℝ) (N : ℝ)
    (M₀ P₀ J g G q₀ J₁ : ℕ) (ϑ : ℝ) (A₀ e₀ N₀ : ℝ) (P : Fin (n+1) → Prop) : Prop where
  rates : Rates H β C κ
  commute : Commute H H₀
  pairing : Pairing H₀ H β l b D j c z u m
  balance : ∀ R, 200*L ≤ R → Balance H β κ l L R D j s K
  one_b : 1 ≤ b
  nonneg_K : 0 ≤ K
  separate : 8*l < L
  tiny : tail κ l n L ≤ 1
  base : 25*L+m+2 ≤ q₀
  width : 16*(2^J₁*q₀) ≤ w
  left : lo+80*w ≤ x
  right : x+h+80*w ≤ hi
  low : 0 ≤ lo
  high : hi ≤ n
  short : ∀ i, Short H₀ H β P A₀ e₀ N₀ (j i) (2*w) lo hi
  supply : ∀ p e i, Supply H₀ H β C κ (currents j p e i) Λ ê N M₀ P₀ J g G q₀ (2^J₁*q₀) lo hi l ϑ
  decay : ∀ J₂ ≤ J₁, ∀ i ≤ J₂, ê (2^i*q₀) ≤ (6/5)^(J₂-i)*ê (2^J₂*q₀)
  errors : ∀ q, 0 ≤ ê q
  small : reach (h+2*w) (2^J₁*q₀)^2*Real.exp (-(κ*g)) ≤ 1
  gaps : 0 < g ∧ 4*g ≤ q₀
  away : ∀ i, P i → ∀ y : ℤ, x ≤ y → y ≤ x+(h+2*w:ℕ) → (6*w:ℝ) < |(i.val:ℝ)-y|

namespace Stage
variable (S : Stage H₀ H β C κ l L b K D j c z u m s x h w lo hi Λ ê N M₀ P₀ J g G q₀ J₁ ϑ A₀ e₀ N₀ P)
include S

theorem window {R : ℕ} (hR : 200*L ≤ R) (hR' : R ≤ w) : Window H β C κ l L R (ramp x h w) (h+2*w) (√(4/w)) ∧ Window H β C κ l L R (fun y => ramp x h w y-ramp x h w (y-1)) (4/w) (√(16/w)) := by
  have hL := S.separate
  have hw : 0 < w := by omega
  have h₁ := S.left
  have h₂ := S.right
  have h₃ := S.low
  have h₄ := S.high
  refine ⟨⟨S.rates,S.separate,hR,S.tiny,ramp_norm hw,fun y hy => ?_,ramp_total hw _,by positivity,fun t => ?_⟩,⟨S.rates,S.separate,hR,S.tiny,fun y => ?_,fun y hy => ?_,gradient_total hw _,by positivity,gradient_total' hw⟩⟩
  · have := ramp_support hy
    omega
  · rw [Real.sq_sqrt (by positivity)]
    exact gradient_total hw t
  · exact (gradient_norm hw y).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hw))
  · have := gradient_support hy
    omega

end Stage

/-- A bound for the operator norms of the products of three operators. -/
def stageNorm (N b : ℝ) (M₀ P₀ J J₁ a q : ℕ) : ℝ := (J₁+1)*((J+1)*(24640200*(a*q)*cellNorm N b M₀ P₀ q))

/-- The exponentially small part. -/
def stageFaint (C κ N b : ℝ) (M₀ P₀ J J₁ g a q : ℕ) : ℝ := 192*stageNorm N b M₀ P₀ J J₁ a q*√(2*(C*Real.exp (-(κ*g))))

/-- The error from the end of the decomposition and from close triples. -/
def stageLoss (C b : ℝ) (l G q₀ J₁ J₀ a : ℕ) : ℝ := 2*C*(l+1)^3*b^3*(√a*((J₁+1)*(195000*G/q₀)+84*√(1/2^J₀)))

/-- The error of the identity at one size. -/
def stageFlow (C b K : ℝ) (l L q₀ a M : ℕ) : ℝ := flowCost C b K M*(L^3*√(a/q₀)+1)+nearCost C b K M*(2*L^3+1)

theorem cellNorm_mono (hN : 0 ≤ N) (hb : 0 ≤ b) {q q' : ℕ} (h : q ≤ q') : cellNorm N b M₀ P₀ q ≤ cellNorm N b M₀ P₀ q' := by
  unfold cellNorm slotNorm
  gcongr

theorem cellNorm_nonneg (hN : 0 ≤ N) (hb : 0 ≤ b) (q : ℕ) : 0 ≤ cellNorm N b M₀ P₀ q := by
  unfold cellNorm slotNorm
  positivity

theorem reach_sq (a q : ℕ) : reach a q^2 = 6160050*(a*q^2) := by
  rw [reach,Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- The size of the kernel times the size of the weights, for each of the five products. -/
def height (r w : ℕ) (i : Fin 5) : ℝ := (if i = 4 then (w:ℝ)⁻¹ else 1)*kernelSize r (kind i)

theorem height_eq (r w : ℕ) (i : Fin 5) : height r w i = if i = 4 then (w:ℝ)⁻¹ else (r:ℝ)⁻¹ := by
  unfold height kernelSize
  fin_cases i <;> simp [kind]

/-- The proportion of the error in each of the five products. -/
def share (q w : ℕ) (i : Fin 5) : ℝ := if i = 4 then (q:ℝ)/w else 1

theorem height_share {q q' w : ℕ} (hq : 0 < q) (hqq : q ≤ q') (hw : 0 < w) (i : Fin 5) : 0 ≤ height (8*q) w i ∧ q*height (8*q) w i ≤ share q' w i := by
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have hw₀ : (0:ℝ) < w := by exact_mod_cast hw
  have hqq' : (q:ℝ) ≤ q' := by exact_mod_cast hqq
  rw [height_eq,share]
  split
  · exact ⟨by positivity,by rw [div_eq_mul_inv]; gcongr⟩
  · refine ⟨by positivity,?_⟩
    push_cast
    rw [mul_inv,mul_left_comm,mul_inv_cancel₀ hq₀.ne']
    norm_num

theorem share_le {q w : ℕ} (hw : 0 < w) (h : q ≤ w) (i : Fin 5) : 0 ≤ share q w i ∧ share q w i ≤ 1 := by
  have hw₀ : (0:ℝ) < w := by exact_mod_cast hw
  unfold share
  split
  · exact ⟨by positivity,(div_le_one hw₀).mpr (by exact_mod_cast h)⟩
  · norm_num

namespace Stage
variable (S : Stage H₀ H β C κ l L b K D j c z u m s x h w lo hi Λ ê N M₀ P₀ J g G q₀ J₁ ϑ A₀ e₀ N₀ P)
include S

theorem bell (i : Fin 5) : ∃ φ', Bell (load (ramp x h w) i) (if i = 4 then (w:ℝ)⁻¹ else 1) φ' x (h+2*w) ∧ φ'*w ≤ 9*(if i = 4 then (w:ℝ)⁻¹ else 1) := by
  have hw : 0 < w := by have := S.base; have := S.width; have : q₀ ≤ 2^J₁*q₀ := Nat.le_mul_of_pos_left _ (by positivity); omega
  have hw₀ : (0:ℝ) < w := by exact_mod_cast hw
  unfold load
  split
  · exact ⟨_,gradient_bell hw,by field_simp; norm_num⟩
  · exact ⟨_,ramp_bell hw,by rw [inv_mul_cancel₀ hw₀.ne']; norm_num⟩

/-- One product at one size. -/
theorem piece (hN : 0 ≤ N) (hΛ : 0 ≤ Λ) (hϑ : 0 ≤ ϑ) {J₀ J₂ : ℕ} (h₀ : J₀ ≤ J₂) (h₁ : J₂ ≤ J₁) (p : ι × ι) (e : ι) (i : Fin 5) : ∃ W E : Obs d (n+1),
    deviation H β (product₃ L (8*(2^J₂*q₀)) (ramp x h w) D j p e i-(dot H₀ W-E)) ≤ stageLoss C b l G q₀ J₁ J₀ (h+2*w) ∧
    (deviation H β W ≤ 60800000*slotCost C b l^3*√(h+2*w:ℕ)*((2^J₁*q₀:ℕ)*(Λ/M₀))+stageFaint C κ N b M₀ P₀ J J₁ g (h+2*w) (2^J₁*q₀) ∧ ‖W‖ ≤ stageNorm N b M₀ P₀ J J₁ (h+2*w) (2^J₁*q₀) ∧ Avoid P W) ∧
    (∃ N', Cloud H β (Placements (point (load (ramp x h w) i) (smoothKernel L (8*(2^J₂*q₀)) (kind i))) g (2^J₂*q₀)) N' E ∧ N' ≤ stageNorm N b M₀ P₀ J J₁ (h+2*w) (2^J₁*q₀)) ∧
    deviation H β E ≤ 152000000*slotCost C b l^3*√(h+2*w:ℕ)*share (2^J₁*q₀) w i*(ê (2^J₂*q₀)+ϑ)+stageFaint C κ N b M₀ P₀ J J₁ g (h+2*w) (2^J₁*q₀) := by
  have hR := S.rates
  have hC := hR.one_le
  have hb := S.one_b
  have hb₀ : 0 < b := by linarith
  have hbase := S.base
  have hsep := S.separate
  have hwid := S.width
  have hleft := S.left
  have hright := S.right
  have hlow := S.low
  have hhigh := S.high
  have hq₀ : 0 < q₀ := by omega
  have hq₂ : q₀ ≤ 2^J₂*q₀ := Nat.le_mul_of_pos_left _ (by positivity)
  have hq₂₁ : 2^J₂*q₀ ≤ 2^J₁*q₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h₁)
  have hw : 0 < w := by omega
  let q := 2^J₂*q₀
  let Q := 2^J₁*q₀
  let a := h+2*w
  let v := height (8*q) w i
  obtain ⟨hv₀,hv⟩ : 0 ≤ v ∧ q*v ≤ share Q w i := height_share (by omega) hq₂₁ hw i
  obtain ⟨hs₀,hs₁⟩ := share_le hw (by omega : Q ≤ w) i
  have hv₁ : q*v ≤ 1 := hv.trans hs₁
  obtain ⟨φ',hF,hφ⟩ := S.bell i
  have hφ' : 0 ≤ φ' := (norm_nonneg _).trans (hF.step 0)
  have hqw : (q:ℝ) ≤ w := by exact_mod_cast (by omega : q ≤ w)
  have hqQ : (q:ℝ) ≤ Q := by exact_mod_cast hq₂₁
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hJ : (J₂:ℝ) ≤ J₁ := by exact_mod_cast h₁
  have hcell := cellNorm_mono (M₀:=M₀) (P₀:=P₀) hN hb₀.le hq₂₁
  have hcell₀ := cellNorm_nonneg (M₀:=M₀) (P₀:=P₀) hN hb₀.le q
  have hreach : reach a q ≤ reach a Q := by
    refine Real.sqrt_le_sqrt ?_
    push_cast
    gcongr
  have hreach₀ : 0 ≤ reach a q := Real.sqrt_nonneg _
  have hc₀ : 0 ≤ slotCost C b l := by unfold slotCost; positivity
  have hsm : reach a q^2*Real.exp (-(κ*g)) ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hreach₀ hreach 2) (Real.exp_pos _).le).trans S.small
  have hk := smooth_kernel (L:=L) (r:=8*q) (by omega) (by omega) (kind i)
  obtain ⟨W,E,k₁,⟨⟨M₁,k₂,k₂'⟩,M₂,k₃,k₃'⟩,k₄,k₅⟩ := cubic_shells hR (S.pairing.trio p e i) (fun q h h' => S.supply p e i q h (h'.trans hq₂₁)) hb hF rfl hk (L:=L) (by omega) hsep S.tiny (by omega) ((mul_le_mul_of_nonneg_left hqw hφ').trans hφ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (S.decay J₂ h₁) (S.errors _) hsm
  change deviation H β (product₃ L (8*q) (ramp x h w) D j p e i-(dot H₀ W-E)) ≤ 2*C*(l+1)^3*b^3*((J₂+1)*(reach a q*(78*G*v/q₀))+√(54*(a*(2*q₀)*(65*q:ℕ)))*v) at k₁
  change M₁ ≤ (J₂+1)*((J+1)*(reach a q^2*(4*v*cellNorm N b M₀ P₀ q))) at k₂'
  change M₂ ≤ (J₂+1)*((J+1)*(reach a q^2*(4*v*cellNorm N b M₀ P₀ q))) at k₃'
  change deviation H β W ≤ 24320*slotCost C b l^3*reach a q*v*(q*(Λ/M₀))+faint C κ N b v M₀ P₀ J J₂ g q a at k₄
  change deviation H β E ≤ 60800*slotCost C b l^3*reach a q*v*(ê q+ϑ)+faint C κ N b v M₀ P₀ J J₂ g q a at k₅
  have hnorm : (J₂+1)*((J+1)*(reach a q^2*(4*v*cellNorm N b M₀ P₀ q))) ≤ stageNorm N b M₀ P₀ J J₁ a Q := by
    have e₁ : reach a q^2*(4*v*cellNorm N b M₀ P₀ q) = 24640200*(a*q)*(q*v)*cellNorm N b M₀ P₀ q := by rw [reach_sq]; ring
    rw [e₁,stageNorm]
    have e₂ : 24640200*((a:ℝ)*q)*(q*v)*cellNorm N b M₀ P₀ q ≤ 24640200*(a*Q)*cellNorm N b M₀ P₀ Q := by
      calc _ ≤ 24640200*((a:ℝ)*Q)*1*cellNorm N b M₀ P₀ Q := by gcongr
        _ = _ := by ring
    have : 0 ≤ 24640200*((a:ℝ)*Q)*cellNorm N b M₀ P₀ Q := by have := hcell₀.trans hcell; positivity
    gcongr
  have hfaint : faint C κ N b v M₀ P₀ J J₂ g q a ≤ stageFaint C κ N b M₀ P₀ J J₁ g a Q := by
    unfold stageFaint
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 192)) (Real.sqrt_nonneg _))
    unfold faint ThermalOrder.tiny
    ring
  have hv₂ : reach a q*v ≤ 2500*√a*(q*v) := (mul_le_mul_of_nonneg_right (reach_size a q) hv₀).trans_eq (by ring)
  have hv₃ : reach a q*v ≤ 2500*√a := hv₂.trans (mul_le_of_le_one_right (by positivity) hv₁)
  have hG : (0:ℝ) < q₀ := by exact_mod_cast hq₀
  refine ⟨W,E,k₁.trans ?_,⟨k₄.trans (add_le_add ?_ hfaint),k₂.norm_le.trans (k₂'.trans hnorm),?_⟩,⟨M₂,k₃,k₃'.trans hnorm⟩,k₅.trans (add_le_add ?_ hfaint)⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e₁ : (J₂+1)*(reach a q*(78*G*v/q₀)) ≤ √a*((J₁+1)*(195000*G/q₀)) := by
      calc _ = (J₂+1)*(78*G/q₀)*(reach a q*v) := by ring
        _ ≤ (J₁+1)*(78*G/q₀)*(2500*√a) := by gcongr
        _ = _ := by ring
    have e₂ : √(54*((a:ℝ)*(2*q₀)*(65*q:ℕ)))*v ≤ √a*(84*√(1/2^J₀)) := by
      have e₃ : √(54*((a:ℝ)*(2*q₀)*(65*q:ℕ))) ≤ 84*√a*(q*√(1/2^J₂)) := by
        rw [Real.sqrt_le_left (by positivity),mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg a),Real.sq_sqrt (by positivity)]
        have e₄ : (q:ℝ)^2*(1/2^J₂) = q*q₀ := by
          simp only [q]
          push_cast
          field_simp
        rw [e₄]
        push_cast
        have : 0 ≤ (a:ℝ)*(q*q₀) := by positivity
        nlinarith
      calc _ ≤ 84*√a*(q*√(1/2^J₂))*v := mul_le_mul_of_nonneg_right e₃ hv₀
        _ = √a*(84*√(1/2^J₂))*(q*v) := by ring
        _ ≤ √a*(84*√(1/2^J₂)) := mul_le_of_le_one_right (by positivity) hv₁
        _ ≤ _ := by
          gcongr
          norm_num
    calc _ ≤ √a*((J₁+1)*(195000*G/q₀))+√a*(84*√(1/2^J₀)) := add_le_add e₁ e₂
      _ = _ := by ring
  · calc _ = 24320*slotCost C b l^3*(reach a q*v)*(q*(Λ/M₀)) := by ring
      _ ≤ 24320*slotCost C b l^3*(2500*√a)*(Q*(Λ/M₀)) := by gcongr
      _ = _ := by ring
  · refine k₂.avoid fun i₁ hi₁ => placements_avoid hF.support (fun y₁ y₂ hy => ?_) (fun i₂ hi₂ y h₁ h₂ => ?_) (by omega) i₁ hi₁
    · obtain ⟨⟨a₁,a₂⟩,a₃⟩ := hk.support _ _ hy
      have a₄ : ((8*(8*q)+1:ℕ):ℤ) ≤ (65*q:ℕ) := by exact_mod_cast (by omega : 8*(8*q)+1 ≤ 65*q)
      exact ⟨by rw [abs_of_nonneg (by omega)]; exact a₂.trans a₄,a₃.trans a₄⟩
    · refine lt_of_le_of_lt ?_ (S.away i₂ hi₂ y h₁ h₂)
      have : 16*(q:ℝ) ≤ w := by exact_mod_cast (by omega : 16*q ≤ w)
      linarith
  · have := S.errors q
    calc _ = 60800*slotCost C b l^3*(reach a q*v)*(ê q+ϑ) := by ring
      _ ≤ 60800*slotCost C b l^3*(2500*√a*share Q w i)*(ê q+ϑ) := by
        have := hv₂.trans (mul_le_mul_of_nonneg_left hv (by positivity))
        gcongr
      _ = _ := by ring

/-- The bounds for the primitive, the error and the operator norm at one size. -/
def _root_.Kpz.ThermalOrder.stageA (C κ N b K Λ A₀ : ℝ) (l L M₀ P₀ J J₁ g a Q M : ℕ) : ℝ := M*(b*(12*K*A₀+5*(60800000*slotCost C b l^3*√a*(Q*(Λ/M₀))+stageFaint C κ N b M₀ P₀ J J₁ g a Q)))+primCost C b K l M*(16*Q*√a+L^3*√(16*(a*Q))+1)

def _root_.Kpz.ThermalOrder.stageE (C b K e₀ : ℝ) (l L G q₀ J₁ J₀ a M : ℕ) : ℝ := M*(b*(12*K*e₀+5*stageLoss C b l G q₀ J₁ J₀ a))+stageFlow C b K l L q₀ a M

def _root_.Kpz.ThermalOrder.stageN (N b K N₀ : ℝ) (n w M₀ P₀ J J₁ a Q M : ℕ) : ℝ := M*(b*(12*K*N₀+5*stageNorm N b M₀ P₀ J J₁ a Q))+(n+3)*(2*(1+M)*(8*w+1)^2*b^4)

/-- **A combination of currents on a block at one size.** -/
theorem size (hN : 0 ≤ N) (hΛ : 0 ≤ Λ) (hϑ : 0 ≤ ϑ) {J₀ J₂ : ℕ} (h₀ : J₀ ≤ J₂) (h₁ : J₂ ≤ J₁) (e : ι) : ∃ E : ι × ι → Fin 5 → Obs d (n+1),
    (∀ p i, (∃ N', Cloud H β (Placements (point (load (ramp x h w) i) (smoothKernel L (8*(2^J₂*q₀)) (kind i))) g (2^J₂*q₀)) N' (E p i) ∧ N' ≤ stageNorm N b M₀ P₀ J J₁ (h+2*w) (2^J₁*q₀)) ∧
      deviation H β (E p i) ≤ 152000000*slotCost C b l^3*√(h+2*w:ℕ)*share (2^J₁*q₀) w i*(ê (2^J₂*q₀)+ϑ)+stageFaint C κ N b M₀ P₀ J J₁ g (h+2*w) (2^J₁*q₀)) ∧
    Prim H₀ H β P (stageA C κ N b K Λ A₀ l L M₀ P₀ J J₁ g (h+2*w) (2^J₁*q₀) (Fintype.card (ι × ι))) (stageE C b K e₀ l L G q₀ J₁ J₀ (h+2*w) (Fintype.card (ι × ι))) (stageN N b K N₀ n w M₀ P₀ J J₁ (h+2*w) (2^J₁*q₀) (Fintype.card (ι × ι)))
      (∑ p : ι × ι, (2*c p*s p.2 e)•lump (j p.1) x h-∑ p, c p•∑ i, sign i•E p i) := by
  have hH := S.rates.herm
  have hC := S.rates.one_le
  have hb := S.one_b
  have hb₀ : 0 < b := by linarith
  have hK := S.nonneg_K
  have hbase := S.base
  have hsep := S.separate
  have hwid := S.width
  have hleft := S.left
  have hright := S.right
  have hlow := S.low
  have hhigh := S.high
  have ht := S.tiny
  have hq₀ : 0 < q₀ := by omega
  have hq₂ : q₀ ≤ 2^J₂*q₀ := Nat.le_mul_of_pos_left _ (by positivity)
  have hq₂₁ : 2^J₂*q₀ ≤ 2^J₁*q₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h₁)
  have hw : 0 < w := by omega
  let q := 2^J₂*q₀
  let Q := 2^J₁*q₀
  let a := h+2*w
  let r := 8*q
  have hr : 0 < r := by omega
  have hrw : 2*r ≤ w := by omega
  have win (R : ℕ) (hR : r ≤ R) (hR' : R < 2*r) := S.window (R:=R) (by omega) (by omega)
  have bal (R : ℕ) (hR : r ≤ R) (_ : R < 2*r) := S.balance R (by omega)
  choose W E k₁ k₂ k₃ k₄ using fun p i => S.piece hN hΛ hϑ h₀ h₁ p e i
  refine ⟨E,fun p i => ⟨k₃ p i,k₄ p i⟩,?_⟩
  have ha : (a:ℝ) = h+2*w := by simp only [a]; push_cast; rfl
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hq₀' : (0:ℝ) < q₀ := by exact_mod_cast hq₀
  have hrQ : (r:ℝ) ≤ 8*Q := by exact_mod_cast (by omega : r ≤ 8*Q)
  have hrw' : 2*(r:ℝ) ≤ w := by exact_mod_cast hrw
  have hr₀ : (q₀:ℝ) ≤ r := by exact_mod_cast (by omega : q₀ ≤ r)
  have m₁ := primitive_avg (P:=P) hr (fun R hR hR' => (win R hR hR').1) S.pairing bal hb hK e (fun i₁ hi₁ y hy => by
    have h₂ := ramp_support hy
    refine lt_of_le_of_lt ?_ (S.away i₁ hi₁ y h₂.1 (by push_cast; omega))
    exact_mod_cast (by omega : l+8*r ≤ 6*w))
  have m₂ := flow_average S.commute hr (fun R hR hR' => (win R hR hR').1) (fun R hR hR' => (win R hR hR').2) S.pairing bal hb hK (by omega) e
  have key := one_size (P:=P) hH hr hw hrw S.short (by omega) (by omega) (by omega) (by omega) S.pairing.coefficient (S.balance (200*L) le_rfl).bounded hb₀.le hK e _ m₁ m₂ W E k₁ k₂
  have c₁ : 0 ≤ primCost C b K l (Fintype.card (ι × ι)) := by unfold primCost nearCost; positivity
  have c₂ : 0 ≤ flowCost C b K (Fintype.card (ι × ι)) := by unfold flowCost; positivity
  have c₃ : 0 ≤ nearCost C b K (Fintype.card (ι × ι)) := by unfold nearCost; positivity
  refine key.mono ?_ ?_ ?_
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ c₁)
    rw [← ha]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))) ht
    have : (0:ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  · refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ?_ c₂) (mul_le_mul_of_nonneg_left (add_le_add ?_ ht) c₃))
    · rw [← ha]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg a) hq₀' hr₀)) (by positivity)) ht
    · have h₃ : √(4/(w:ℝ)*(2*r)) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num),div_mul_eq_mul_div,div_le_iff₀ hw']
        linarith
      exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (mul_comm _ _)
  · have h₃ : (16*(r:ℝ)+1)^2 ≤ (8*w+1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)) (by positivity))

/-- The part of the error that comes from the products of three operators. -/
def _root_.Kpz.ThermalOrder.stageRest (C κ N b ê₁ ϑ : ℝ) (l M₀ P₀ J J₁ g a Q w M : ℕ) : ℝ := (152000000*slotCost C b l^3*√a*(ê₁+ϑ))*(4/√M+Q/w)+5*(stageFaint C κ N b M₀ P₀ J J₁ g a Q+√(4*C*Real.exp (-(κ*g)))*stageNorm N b M₀ P₀ J J₁ a Q)

/-- **A combination of currents on a block, averaged over `M` sizes.** -/
theorem sizes (hN : 0 ≤ N) (hΛ : 0 ≤ Λ) (hϑ : 0 ≤ ϑ) {J₀ M : ℕ} (hM : 0 < M) (h₀ : J₀+6*M ≤ J₁) {ê₁ : ℝ} (hê : ∀ J₂, J₀ ≤ J₂ → J₂ ≤ J₁ → ê (2^J₂*q₀) ≤ ê₁) (e : ι) :
    Prim H₀ H β P (stageA C κ N b K Λ A₀ l L M₀ P₀ J J₁ g (h+2*w) (2^J₁*q₀) (Fintype.card (ι × ι)))
      (stageE C b K e₀ l L G q₀ J₁ J₀ (h+2*w) (Fintype.card (ι × ι))+Fintype.card (ι × ι)*(b*stageRest C κ N b ê₁ ϑ l M₀ P₀ J J₁ g (h+2*w) (2^J₁*q₀) w M))
      (stageN N b K N₀ n w M₀ P₀ J J₁ (h+2*w) (2^J₁*q₀) (Fintype.card (ι × ι))) (∑ p : ι × ι, (2*c p*s p.2 e)•lump (j p.1) x h) := by
  have hH := S.rates.herm
  have hC := S.rates.one_le
  have hb := S.one_b
  have hb₀ : 0 < b := by linarith
  have hbase := S.base
  have hwid := S.width
  have hgap := S.gaps
  have hq₀ : 0 < q₀ := by omega
  have hq₁ : q₀ ≤ 2^J₁*q₀ := Nat.le_mul_of_pos_left _ (by positivity)
  have hw : 0 < w := by omega
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  let Q := 2^J₁*q₀
  let a := h+2*w
  let f := stageFaint C κ N b M₀ P₀ J J₁ g a Q
  let T := stageNorm N b M₀ P₀ J J₁ a Q
  let X := 152000000*slotCost C b l^3*√a
  have hX : 0 ≤ X := by simp only [X]; unfold slotCost; positivity
  have hex (ν : ℕ) : ∃ E : ι × ι → Fin 5 → Obs d (n+1), ν < M → (∀ p i, (∃ N', Cloud H β (Placements (point (load (ramp x h w) i) (smoothKernel L (8*(2^(J₁-6*ν)*q₀)) (kind i))) g (2^(J₁-6*ν)*q₀)) N' (E p i) ∧ N' ≤ T) ∧
      deviation H β (E p i) ≤ X*share Q w i*(ê₁+ϑ)+f) ∧ Prim H₀ H β P (stageA C κ N b K Λ A₀ l L M₀ P₀ J J₁ g a Q (Fintype.card (ι × ι))) (stageE C b K e₀ l L G q₀ J₁ J₀ a (Fintype.card (ι × ι)))
        (stageN N b K N₀ n w M₀ P₀ J J₁ a Q (Fintype.card (ι × ι))) (∑ p : ι × ι, (2*c p*s p.2 e)•lump (j p.1) x h-∑ p, c p•∑ i, sign i•E p i) := by
    by_cases hν : ν < M
    · obtain ⟨E,k₁,k₂⟩ := S.size hN hΛ hϑ (J₀:=J₀) (J₂:=J₁-6*ν) (by omega) (by omega) e
      refine ⟨E,fun _ => ⟨fun p i => ⟨(k₁ p i).1,(k₁ p i).2.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hê _ (by omega) (by omega)) le_rfl) ?_) le_rfl)⟩,k₂⟩⟩
      exact mul_nonneg hX (share_le hw (by omega) i).1
    · exact ⟨0,fun h => (hν h).elim⟩
  choose E hE using hex
  have hê₀ : 0 ≤ ê₁ := (S.errors _).trans (hê J₁ (by omega) le_rfl)
  let Y := ∑ p : ι × ι, (2*c p*s p.2 e)•lump (j p.1) x h
  have avg₁ := Prim.sum (Z:=1) (P:=P) (β:=β) hH (range M) (fun _ => (M:ℂ)⁻¹) (fun ν => Y-∑ p, c p•∑ i, sign i•E ν p i) (fun ν hν => (hE ν (mem_range.mp hν)).2) (le_of_eq (by
    rw [sum_const,card_range,nsmul_eq_mul,norm_inv,Complex.norm_natCast,mul_inv_cancel₀ hM'.ne'])) (hE 0 hM).2.nonneg.1 (hE 0 hM).2.nonneg.2.1 (hE 0 hM).2.nonneg.2.2
  have e₁ : ∑ ν ∈ range M, (M:ℂ)⁻¹•(Y-∑ p, c p•∑ i, sign i•E ν p i) = Y-∑ p, c p•∑ i, sign i•((M:ℂ)⁻¹•∑ ν ∈ range M, E ν p i) := by
    have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [← smul_sum,sum_sub_distrib,smul_sub,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hMc,one_smul]
    congr 1
    rw [sum_comm,smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← smul_sum,smul_comm,sum_comm,smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_sum,smul_comm]
  rw [e₁] at avg₁
  have good (ν : ℕ) (_ : ν < M) (i : Fin 5) (q : ℝ × (Fin 3 → ℝ)) (hq : q ∈ Placements (point (load (ramp x h w) i) (smoothKernel L (8*(2^(J₁-6*ν)*q₀)) (kind i))) g (2^(J₁-6*ν)*q₀)) : 0 ≤ q.1 ∧ ∀ s t, s ≠ t → q.1+q.1+g ≤ |q.2 s-q.2 t| := ⟨hq.1.1,hq.2.1⟩
  have hf : 0 ≤ f := by
    obtain ⟨⟨N',k₁,k₂⟩,-⟩ := (hE 0 hM).1 (e,e) 0
    have : 0 ≤ T := k₁.nonneg.trans k₂
    simp only [f]
    unfold stageFaint
    positivity
  have hT : 0 ≤ T := by
    obtain ⟨⟨N',k₁,k₂⟩,-⟩ := (hE 0 hM).1 (e,e) 0
    exact k₁.nonneg.trans k₂
  have hroot : 1 ≤ √(M:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have dev₁ (p : ι × ι) (i : Fin 5) : deviation H β ((M:ℂ)⁻¹•∑ ν ∈ range M, E ν p i) ≤ X*(ê₁+ϑ)*(if i = 4 then (Q:ℝ)/w else (√M)⁻¹)+f+√(4*C*Real.exp (-(κ*g)))*T := by
    have hrest : 0 ≤ √(4*C*Real.exp (-(κ*g)))*T := by positivity
    by_cases hi : i = 4
    · rw [ite_eq_left hi]
      refine le_trans ?_ (le_add_of_nonneg_right hrest)
      rw [dev_smul hH,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hM']
      refine (dev_sum hH _ _).trans ((sum_le_sum fun ν hν => ((hE ν (mem_range.mp hν)).1 p i).2).trans_eq ?_)
      rw [sum_const,card_range,nsmul_eq_mul,share,ite_eq_left hi]
      ring
    · rw [ite_eq_right hi]
      have hk : kind i ≠ 3 := by
        revert hi
        fin_cases i <;> simp [kind]
      have k := cloud_average S.rates (by exact_mod_cast hgap.1 : (0:ℝ) < g) hM (fun ν => E ν p i) _ (fun ν hν => ((hE ν hν).1 p i).1) (fun ν hν => good ν hν i) (fun ν hν ν' hν' q hq q' hq' => ?_) (a:=X*(ê₁+ϑ)+f) fun ν hν =>
        ((hE ν hν).1 p i).2.trans (le_of_eq (by rw [share,ite_eq_right hi,mul_one]))
      · refine k.trans (add_le_add ?_ le_rfl)
        rw [add_div,div_eq_mul_inv]
        exact add_le_add le_rfl (div_le_self hf hroot)
      · have a₁ : 64*(2^(J₁-6*ν)*q₀) ≤ 2^(J₁-6*ν')*q₀ := by
          rw [← mul_assoc,show 64*2^(J₁-6*ν) = 2^(J₁-6*ν+6) by rw [pow_add]; norm_num [mul_comm]]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have a₂ : q₀ ≤ 2^(J₁-6*ν)*q₀ := Nat.le_mul_of_pos_left _ (by positivity)
        have hsep := S.separate
        refine placements_loose (fun y₁ y₂ hy => kernel_wide (by omega) _ hk hy) (fun y₁ y₂ hy => ?_) a₁ (by omega) (by omega) hq' hq
        obtain ⟨⟨b₁,b₂⟩,b₃⟩ := (smooth_kernel (L:=L) (r:=8*(2^(J₁-6*ν)*q₀)) (by omega) (by omega) (kind i)).support _ _ hy
        have b₄ : ((8*(8*(2^(J₁-6*ν)*q₀))+1:ℕ):ℤ) ≤ (65*(2^(J₁-6*ν)*q₀):ℕ) := by exact_mod_cast (by omega : 8*(8*(2^(J₁-6*ν)*q₀))+1 ≤ 65*(2^(J₁-6*ν)*q₀))
        exact ⟨by rw [abs_of_nonneg (by omega)]; exact b₂.trans b₄,b₃.trans b₄⟩
  have dev₂ : deviation H β (∑ p, c p•∑ i, sign i•((M:ℂ)⁻¹•∑ ν ∈ range M, E ν p i)) ≤ Fintype.card (ι × ι)*(b*stageRest C κ N b ê₁ ϑ l M₀ P₀ J J₁ g a Q w M) := by
    refine (dev_sum hH _ _).trans ((sum_le_sum (g:=fun _ => b*stageRest C κ N b ê₁ ϑ l M₀ P₀ J J₁ g a Q w M) fun p _ => ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
    rw [dev_smul hH]
    refine mul_le_mul (S.pairing.coefficient p) ((dev_sum hH _ _).trans ((sum_le_sum (g:=fun i => X*(ê₁+ϑ)*(if i = 4 then (Q:ℝ)/w else (√M)⁻¹)+f+√(4*C*Real.exp (-(κ*g)))*T) fun i _ => ?_).trans_eq ?_)) (dev_nonneg _ _ _) hb₀.le
    · rw [dev_smul hH,sign_norm,one_mul]
      exact dev₁ p i
    · rw [Fin.sum_univ_five]
      simp only [stageRest,X,f,T,show ¬(0:Fin 5) = 4 by decide,show ¬(1:Fin 5) = 4 by decide,show ¬(2:Fin 5) = 4 by decide,show ¬(3:Fin 5) = 4 by decide,if_false,if_true]
      ring
  have key := avg₁.add hH (Prim.small (P:=P) hH dev₂)
  rw [sub_add_cancel] at key
  exact key.mono (by rw [one_mul,add_zero]) (by rw [one_mul]) (by rw [one_mul,add_zero])

end Stage

end Kpz.ThermalOrder
