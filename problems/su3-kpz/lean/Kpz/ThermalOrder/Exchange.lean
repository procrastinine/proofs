import Kpz.ThermalOrder.Products
import Kpz.ThermalOrder.Blocks

/-!
# Sums of a current times a distant charge

The derivative of a truncated ordered pair contains the products of a current with the charge of an interval at the distance of the cutoff. The current is divided into blocks. On each block it is
nearly a time derivative, and the charge of the distant interval moves slowly. Hence the whole sum is nearly a time derivative.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

/-- The average over the distances between `R` and `2R`. -/
def weight (R : ℕ) (r : ℤ) : ℂ := if (R:ℤ) ≤ r ∧ r < 2*R then (R:ℂ)⁻¹ else 0

theorem weight_norm (R : ℕ) (r : ℤ) : ‖weight R r‖ ≤ (R:ℝ)⁻¹ := by
  unfold weight
  split
  · rw [norm_inv,Complex.norm_natCast]
  · rw [norm_zero]
    positivity

theorem weight_support {R : ℕ} {r : ℤ} (h : weight R r ≠ 0) : (R:ℤ) ≤ r ∧ r < 2*R := by
  by_contra hc
  exact h (ite_eq_right hc)

theorem drop_weight {R : ℕ} (hR : 0 < R) (r : ℤ) : drop (cutoff R R) r = weight R r := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  by_cases h₀ : 0 ≤ r
  · rw [drop_eq h₀,change]
    unfold weight
    by_cases h₁ : (R:ℤ) ≤ r
    · by_cases h₂ : r < 2*R
      · rw [ite_eq_left ⟨h₁,h₂⟩]
        have e (s : ℤ) (hs : (R:ℤ) ≤ s) (hs' : s ≤ 2*R) : cutoff R R s = (((2*R-s)/R:ℝ):ℂ) := by
          have a₁ : (R:ℝ) ≤ s := by exact_mod_cast hs
          have a₂ : (s:ℝ) ≤ 2*R := by exact_mod_cast hs'
          rw [cutoff,level,abs_of_nonneg (by linarith),show (R:ℝ)+R-s = 2*R-s by ring,min_eq_right ((div_le_one hR').mpr (by linarith)),max_eq_right (div_nonneg (by linarith) hR'.le)]
        rw [e r h₁ h₂.le,e (r+1) (by omega) (by omega),← Complex.ofReal_sub,← Complex.ofReal_natCast,← Complex.ofReal_inv]
        congr 1
        push_cast
        field_simp
        ring
      · rw [ite_eq_right (by omega),cutoff_zero (by rw [abs_of_nonneg h₀]; omega),cutoff_zero (by rw [abs_of_nonneg (by omega)]; omega),sub_zero]
    · rw [ite_eq_right (by omega),cutoff_one hR (by rw [abs_of_nonneg h₀]; omega),cutoff_one hR (by rw [abs_of_nonneg (by omega)]; omega),sub_self]
  · rw [drop,weight,ite_eq_right h₀,ite_eq_right (by omega)]

/-- A sign of an orientation. -/
def Sign (σ : ℤ) : Prop := σ = 1 ∨ σ = -1

/-- A small shift changes the weights only near the two ends of their support. -/
theorem weight_shift {R h : ℕ} {σ : ℤ} (hσ : Sign σ) (s : Finset ℤ) (x t e : ℤ) (he : |e| ≤ h) : ∑ y ∈ s, ‖weight R (σ*(y-x)-t)-weight R (σ*(y-x)-t+e)‖^2 ≤ 4*h/(R:ℝ)^2 := by
  let r (y : ℤ) := σ*(y-x)-t
  let B := Ico ((R:ℤ)-h) (R+h) ∪ Ico (2*(R:ℤ)-h) (2*R+h)
  have hp (y : ℤ) : ‖weight R (r y)-weight R (r y+e)‖^2 ≤ if r y ∈ B then ((R:ℝ)⁻¹)^2 else 0 := by
    have he' := abs_le.mp he
    by_cases hy : r y ∈ B
    · rw [ite_eq_left hy]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold weight
      split <;> split <;> simp
    · rw [ite_eq_right hy]
      simp only [B,mem_union,mem_Ico,not_or,not_and,not_lt] at hy
      have : weight R (r y) = weight R (r y+e) := by
        unfold weight
        by_cases h₁ : (R:ℤ) ≤ r y ∧ r y < 2*R
        · rw [ite_eq_left h₁,ite_eq_left (by omega)]
        · rw [ite_eq_right h₁,ite_eq_right (by omega)]
      rw [this,sub_self,norm_zero]
      norm_num
  refine (sum_le_sum fun y _ => hp y).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (s.filter fun y => r y ∈ B).card ≤ 4*h := by
    have h₁ : (s.filter fun y => r y ∈ B).card ≤ B.card := card_le_card_of_injOn r (fun y hy => (mem_filter.mp hy).2) fun a _ b _ hab => by
      simp only [r] at hab
      rcases hσ with rfl | rfl <;> omega
    refine h₁.trans ((card_union_le _ _).trans ?_)
    rw [Int.card_Ico,Int.card_Ico]
    omega
  have hc' : (((s.filter fun y => r y ∈ B).card:ℕ):ℝ) ≤ 4*h := by exact_mod_cast hc
  calc _ ≤ 4*h*((R:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [inv_pow]; rfl

/-- The support of the weights in an interval is an interval on one side. -/
theorem weight_interval {R : ℕ} {σ : ℤ} (hσ : Sign σ) (b₀ b₁ x t : ℤ) : ∃ u v : ℤ, u ≤ v ∧ v ≤ u+R ∧ (σ = 1 → x+t+R ≤ u) ∧ (σ = -1 → v ≤ x-t-R+1) ∧
    ∀ y, y ∈ Ico u v ↔ y ∈ Ico b₀ b₁ ∧ (R:ℤ) ≤ σ*(y-x)-t ∧ σ*(y-x)-t < 2*R := by
  simp only [mem_Ico]
  rcases hσ with rfl | rfl
  · by_cases h : max b₀ (x+t+R) ≤ min b₁ (x+t+2*R)
    · exact ⟨max b₀ (x+t+R),min b₁ (x+t+2*R),h,by omega,fun _ => le_max_right _ _,fun h => by omega,fun y => by omega⟩
    · exact ⟨x+t+R,x+t+R,le_rfl,by omega,fun _ => le_rfl,fun h => by omega,fun y => by omega⟩
  · by_cases h : max b₀ (x-t-2*R+1) ≤ min b₁ (x-t-R+1)
    · exact ⟨max b₀ (x-t-2*R+1),min b₁ (x-t-R+1),h,by omega,fun h => by omega,fun _ => min_le_right _ _,fun y => by omega⟩
    · exact ⟨x-t-R+1,x-t-R+1,le_rfl,by omega,fun h => by omega,fun _ => le_rfl,fun y => by omega⟩

/-- The weighted sum over an interval is an average. -/
theorem weight_sum {M : Type*} [AddCommMonoid M] [Module ℂ M] {R : ℕ} {σ b₀ b₁ x t u v : ℤ} (h : ∀ y, y ∈ Ico u v ↔ y ∈ Ico b₀ b₁ ∧ (R:ℤ) ≤ σ*(y-x)-t ∧ σ*(y-x)-t < 2*R) (f : ℤ → M) :
    ∑ y ∈ Ico b₀ b₁, weight R (σ*(y-x)-t)•f y = (R:ℂ)⁻¹•∑ y ∈ Ico u v, f y := by
  have e : Ico u v = (Ico b₀ b₁).filter fun y => (R:ℤ) ≤ σ*(y-x)-t ∧ σ*(y-x)-t < 2*R := by
    ext y
    rw [mem_filter,h]
  rw [e,smul_sum,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  unfold weight
  split
  · rfl
  · rw [zero_smul]

/-- A sum over consecutive blocks. -/
theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : ℤ → M) (x : ℤ) (h K : ℕ) : ∑ y ∈ Ico x (x+K*h), f y = ∑ i ∈ range K, ∑ y ∈ Ico (x+i*h) (x+i*h+h), f y := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ,← ih]
    have h₀ : 0 ≤ (K:ℤ)*h := by positivity
    have : Ico x (x+(K+1:ℕ)*h) = Ico x (x+K*h) ∪ Ico (x+K*h) (x+K*h+h) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      push_cast
      ring
    rw [this,sum_union]
    exact Ico_disjoint_Ico_consecutive _ _ _

variable {d n : ℕ} [NeZero d] {H : Obs d n} {β C κ : ℝ}

/-- Sums of products of operators on consecutive blocks with operators on one side of the blocks. -/
theorem sided_sum (hR : Rates H β C κ) {h K : ℕ} (hh : 0 < h) {x : ℤ} {X Y : ℕ → Obs d n} {s t S T : ℝ} (hz : ∀ i < K, gibbs H β (X i) = 0) (hs : ∀ i < K, (gibbs H β ((X i)ᴴ*X i)).re ≤ s)
    (ht : ∀ i < K, (gibbs H β ((Y i)ᴴ*Y i)).re ≤ t) (hS : ∀ i < K, ‖X i‖ ≤ S) (hT : ∀ i < K, ‖Y i‖ ≤ T)
    (hr : ∀ i < K, Avoid (fun k => (x:ℝ)+i*h+3*h < (k.val:ℝ)) (X i)) (hl : ∀ i < K, Avoid (fun k => (k.val:ℝ) < x+i*h-2*h) (X i))
    (hside : (∀ i < K, Avoid (fun k => (k.val:ℝ) < x+i*h+4*h) (Y i)) ∨ ∀ i < K, Avoid (fun k => (x:ℝ)+i*h-3*h < (k.val:ℝ)) (Y i)) :
    deviation H β (∑ i ∈ range K, X i*Y i)^2 ≤ K*(12*(s*t)+(12+K)*(C*Real.exp (-(κ*h))*(S^2*T^2))) := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have step {i j : ℕ} (hij : i+6 ≤ j) : (i:ℝ)*h+6*h ≤ j*h := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh'.le
  refine (product_sum hR hh' (J:=6) (by norm_num) hz hs ht hS hT (fun i hi => ?_) fun i hi j hj hij => ?_).trans_eq (by push_cast; ring)
  · rcases hside with hy | hy
    · exact ⟨(x:ℝ)+i*h+3*h,(x:ℝ)+i*h+4*h,by linarith,.inl ⟨hr i hi,by rintro _ rfl; exact hy i hi⟩⟩
    · exact ⟨(x:ℝ)+i*h-3*h,(x:ℝ)+i*h-2*h,by linarith,.inr ⟨hl i hi,by rintro _ rfl; exact hy i hi⟩⟩
  · have hs := step hij
    rcases hside with hy | hy
    · refine .inl ⟨(x:ℝ)+i*h+3*h,(x:ℝ)+i*h+4*h,by linarith,.inl ⟨hr i hi,fun Z hZ => ?_⟩⟩
      rcases hZ with rfl | rfl | rfl
      · exact hy i hi
      · exact (hl j hj).mono fun k hk => by linarith
      · exact (hy j hj).mono fun k hk => by linarith
    · refine .inr ⟨(x:ℝ)+j*h-3*h,(x:ℝ)+j*h-2*h,by linarith,.inr ⟨hl j hj,fun Z hZ => ?_⟩⟩
      rcases hZ with rfl | rfl | rfl
      · exact hy j hj
      · exact (hr i hi).mono fun k hk => by linarith
      · exact (hy i hi).mono fun k hk => by linarith

/-- The average of a charge over an interval of at most `R` sites. -/
def chargeAverage (q : One d) (n R : ℕ) (u v : ℤ) : Obs d (n+1) := (R:ℂ)⁻¹•∑ y ∈ Ico u v, spinAt q n y

section Average
variable {η : Bond d} {ψ q : One d} {l R : ℕ} {b : ℝ} {u v : ℤ} {n : ℕ}

theorem average_norm (hb : ‖q‖ ≤ b) (hR : 0 < R) (hv : v ≤ u+R) : ‖chargeAverage q n R u v‖ ≤ b := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans hb
  rw [chargeAverage,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hR']
  refine (norm_sum_le_of_le (n:=fun _ => b) _ fun y _ => (spinAt_norm q n y).trans hb).trans ?_
  rw [sum_const,Int.card_Ico,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hb₀
  exact_mod_cast (show (v-u).toNat ≤ R by omega)

theorem average_mean (hD : ∀ x, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) : gibbs (fieldEnergy η β ψ n) 1 (chargeAverage q n R u v) = 0 := by
  rw [chargeAverage,gibbs_smul,gibbs_sum,sum_eq_zero fun y _ => hD y,mul_zero]

theorem average_second (hr : Rates (fieldEnergy η β ψ n) 1 C κ) (hD : Field (fieldEnergy η β ψ n) 1 l b (spinAt q n)) (hb : 0 < b) (hR : 0 < R) (hv : v ≤ u+R) :
    (gibbs (fieldEnergy η β ψ n) 1 ((chargeAverage q n R u v)ᴴ*chargeAverage q n R u v)).re ≤ (4*C*(l+1)*b)^2/R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hC := hr.one_le
  rw [dev_sq hr.herm (average_mean hD.mean)]
  have h := hr.locals hD.near hb hD.norm (Ico u v) (fun _ => (R:ℂ)⁻¹)
  rw [← smul_sum] at h
  have h₁ : ∑ x ∈ Ico u v, ‖(R:ℂ)⁻¹‖^2 ≤ (R:ℝ)⁻¹ := by
    rw [sum_const,Int.card_Ico,nsmul_eq_mul,norm_inv,Complex.norm_natCast]
    have : (((v-u).toNat:ℕ):ℝ) ≤ R := by exact_mod_cast (show (v-u).toNat ≤ R by omega)
    calc _ ≤ (R:ℝ)*((R:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  calc _ ≤ (4*C*(l+1)*b*√(R:ℝ)⁻¹)^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) (h.trans (by gcongr)) 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity)]; rfl

theorem average_left : Avoid (fun k => (k.val:ℝ) < u) (chargeAverage q n R u v) := by
  refine (Avoid.sum _ _ fun y hy => Avoid.mono (spinAt_near q n 0 y) fun k hk => ?_).smul _
  have : (u:ℝ) ≤ y := by exact_mod_cast (mem_Ico.mp hy).1
  rw [abs_sub_comm,Nat.cast_zero]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem average_right : Avoid (fun k => (v:ℝ) ≤ k.val) (chargeAverage q n R u v) := by
  refine (Avoid.sum _ _ fun y hy => Avoid.mono (spinAt_near q n 0 y) fun k hk => ?_).smul _
  have : (y:ℝ) < v := by exact_mod_cast (mem_Ico.mp hy).2
  rw [Nat.cast_zero]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The charge of an interval changes only by the currents at its ends. -/
theorem average_dot (hc : η.Conserves q) (huv : u ≤ v) : dot (η.HZ 0 (n+1)) (chargeAverage q n R u v) = (R:ℂ)⁻¹•(placeAt (η.jcur2 q) n (u-1)-placeAt (η.jcur2 q) n (v-1)) := by
  rw [chargeAverage,map_smul,map_sum]
  congr 1
  obtain ⟨m,rfl⟩ := Int.le.dest huv
  induction m with
  | zero => simp
  | succ m ih =>
    have e : Ico u (u+(m+1:ℕ)) = insert (u+m) (Ico u (u+m)) := by
      ext y
      simp only [mem_insert,mem_Ico]
      omega
    rw [e,sum_insert (by simp),ih (by omega),spin_flow hc n]
    rw [show u+((m+1:ℕ):ℤ)-1 = u+m by push_cast; ring]
    abel

end Average

/-- An operator far from a block or far from the distant interval has a small correlation with the product of the two. -/
theorem triple_small {H : Obs d (n+1)} (hr : Rates H β C κ) {h : ℝ} (hh : 0 < h) {l : ℕ} {x y : ℝ} {X A Q : Obs d (n+1)} {b S : ℝ} (hX : Near l y X) (hlh : 8*(l:ℝ) < h) (nX : ‖X‖ ≤ b) (nA : ‖A‖ ≤ S)
    (nQ : ‖Q‖ ≤ b) (zA : gibbs H β A = 0) (zQ : gibbs H β Q = 0) (hAr : Avoid (fun k => x+2*h < (k.val:ℝ)) A) (hAl : Avoid (fun k => (k.val:ℝ) < x-h) A)
    (hQ : Avoid (fun k => (k.val:ℝ) < x+5*h) Q ∨ Avoid (fun k => x-5*h < (k.val:ℝ)) Q) : ‖gibbs H β (X*(A*Q))‖ ≤ C*Real.exp (-(κ*h))*(S*b^2) := by
  have hC := hr.one_le
  have hb : 0 ≤ b := (norm_nonneg _).trans nX
  have hS : 0 ≤ S := (norm_nonneg _).trans nA
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have key {B Z : Obs d (n+1)} (hB : gibbs H β B = 0) (hBZ : Alone h B {Z}) (he : X*(A*Q) = B*Z) (hn : ‖B‖*‖Z‖ ≤ S*b^2) : ‖gibbs H β (X*(A*Q))‖ ≤ C*Real.exp (-(κ*h))*(S*b^2) := by
    rw [he]
    exact (hBZ.small hr hh hB).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hX₁ {a : ℝ} (ha : a ≤ y-l) : Avoid (fun k => (k.val:ℝ) < a) X := Avoid.mono hX fun k hk => by
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hX₂ {a : ℝ} (ha : y+l ≤ a) : Avoid (fun k => a < (k.val:ℝ)) X := Avoid.mono hX fun k hk => lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hQ₀ : ‖Q‖*‖X*A‖ ≤ S*b^2 := by
    calc _ ≤ b*(b*S) := mul_le_mul nQ ((norm_mul_le _ _).trans (mul_le_mul nX nA (norm_nonneg _) hb)) (norm_nonneg _) hb
      _ = _ := by ring
  have hA₀ : ‖A‖*‖X*Q‖ ≤ S*b^2 := by
    calc _ ≤ S*(b*b) := mul_le_mul nA ((norm_mul_le _ _).trans (mul_le_mul nX nQ (norm_nonneg _) hb)) (norm_nonneg _) hS
      _ = _ := by ring
  have far (ha : Alone h Q {X*A}) : ‖gibbs H β (X*(A*Q))‖ ≤ C*Real.exp (-(κ*h))*(S*b^2) := key zQ ha (by rw [(ha.commute hh).eq,Matrix.mul_assoc]) hQ₀
  have block (ha : Alone h A {X,Q}) : ‖gibbs H β (X*(A*Q))‖ ≤ C*Real.exp (-(κ*h))*(S*b^2) := by
    have h₁ : Alone h A {X*Q} := by
      obtain ⟨a,c,hac,h | h⟩ := ha
      · exact ⟨a,c,hac,.inl ⟨h.1,by rintro _ rfl; exact (h.2 X (by simp)).mul (h.2 Q (by simp))⟩⟩
      · exact ⟨a,c,hac,.inr ⟨h.1,by rintro _ rfl; exact (h.2 X (by simp)).mul (h.2 Q (by simp))⟩⟩
    refine key zA h₁ ?_ hA₀
    rw [← Matrix.mul_assoc,← ((ha.subset (by simp : ({X} : Set _) ⊆ _)).commute hh).eq,Matrix.mul_assoc]
  rcases hQ with hq | hq
  · rcases le_or_gt y (x+3*h+l) with hy | hy
    · refine far ⟨x+4*h,x+5*h,by linarith,.inr ⟨hq,?_⟩⟩
      rintro _ rfl
      exact (hX₂ (by linarith)).mul (hAr.mono fun k hk => by linarith)
    · refine block ⟨x+2*h,x+3*h,by linarith,.inl ⟨hAr,?_⟩⟩
      rintro Z (rfl | rfl)
      · exact hX₁ (by linarith)
      · exact hq.mono fun k hk => by linarith
  · rcases le_or_gt (x-2*h-l) y with hy | hy
    · refine far ⟨x-5*h,x-4*h,by linarith,.inl ⟨hq,?_⟩⟩
      rintro _ rfl
      exact (hX₁ (by linarith)).mul (hAl.mono fun k hk => by linarith)
    · refine block ⟨x-2*h,x-h,by linarith,.inr ⟨hAl,?_⟩⟩
      rintro Z (rfl | rfl)
      · exact hX₂ (by linarith)
      · exact hq.mono fun k hk => by linarith

/-- The first position of the block that contains `x`. -/
def base (x₀ : ℤ) (h : ℕ) (x : ℤ) : ℤ := x₀+h*((x-x₀)/h)

/-- Replacing the position of the current by the beginning of its block changes the sum by a small amount. -/
theorem shift_sum {H : Obs d (n+1)} (hr : Rates H β C κ) {l h R K : ℕ} {b : ℝ} {j D : ℤ → Obs d (n+1)} (hj : Field H β l b j) (hD : Field H β l b D) (hb : 0 < b) (hh : 8*l < h) (hR : 6*h ≤ R)
    {x₀ b₀ b₁ σ t : ℤ} (hσ : Sign σ) (ht : 0 ≤ t) (hin : -1 ≤ x₀ ∧ x₀+K*h ≤ n+2) (hin' : -1 ≤ b₀ ∧ b₁ ≤ n+2) (hs : (n+3)^2*Real.exp (-(κ*((h:ℝ)/4-2*l))) ≤ 1) :
    deviation H β (∑ z ∈ Ico x₀ (x₀+K*h) ×ˢ Ico b₀ b₁, (weight R (σ*(z.2-z.1)-t)-weight R (σ*(z.2-base x₀ h z.1)-t))•(j z.1*D z.2)) ≤ 2*C*(l+1)^2*(b*b)*√(K*h*(4*h/(R:ℝ)^2)) := by
  have hC := hr.one_le
  have hlh : 8*(l:ℝ) < h := by exact_mod_cast hh
  have hbase (x : ℤ) : 0 ≤ x-base x₀ h x ∧ x-base x₀ h x < h := by
    have e₁ := Int.emod_add_mul_ediv (x-x₀) h
    have e₂ := Int.emod_nonneg (x-x₀) (show (h:ℤ) ≠ 0 by omega)
    have e₃ := Int.emod_lt_of_pos (x-x₀) (show (0:ℤ) < h by omega)
    simp only [base]
    constructor <;> linarith
  have hshift (x y : ℤ) : weight R (σ*(y-base x₀ h x)-t) = weight R (σ*(y-x)-t+σ*(x-base x₀ h x)) := by
    congr 1
    ring
  have hsmall (x : ℤ) : |σ*(x-base x₀ h x)| ≤ h := by
    have := hbase x
    rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  refine (hr.pair hj hD hb hb hlh _ _ (fun z _ hz => ?_) ?_).trans ?_
  · have hz' : weight R (σ*(z.2-z.1)-t) ≠ 0 ∨ weight R (σ*(z.2-base x₀ h z.1)-t) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (by rw [hc.1,hc.2,sub_zero])
    have k₁ : (R:ℤ)-h ≤ σ*(z.2-z.1) := by
      have := (abs_le.mp (hsmall z.1)).2
      rcases hz' with hz' | hz'
      · linarith [(weight_support hz').1]
      · rw [hshift] at hz'
        linarith [(weight_support hz').1]
    have k₂ : (h:ℤ) ≤ |z.1-z.2| := by
      have k₃ : σ*(z.2-z.1) ≤ |z.1-z.2| := by
        rcases hσ with rfl | rfl
        · rw [abs_sub_comm,one_mul]
          exact le_abs_self _
        · rw [show -1*(z.2-z.1) = z.1-z.2 by ring]
          exact le_abs_self _
      omega
    exact_mod_cast k₂
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hs
    have c₁ : (Ico x₀ (x₀+K*h)).card ≤ n+3 := by rw [Int.card_Ico]; omega
    have c₂ : (Ico b₀ b₁).card ≤ n+3 := by rw [Int.card_Ico]; omega
    have : (Ico x₀ (x₀+K*h) ×ˢ Ico b₀ b₁).card ≤ (n+3)^2 := by
      rw [card_product,sq]
      exact Nat.mul_le_mul c₁ c₂
    exact_mod_cast this
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    rw [sum_product]
    refine (sum_le_sum (g:=fun _ => 4*h/(R:ℝ)^2) fun x _ => ?_).trans_eq ?_
    · simp only [hshift]
      exact weight_shift hσ _ x t _ (hsmall x)
    · rw [sum_const,Int.card_Ico,nsmul_eq_mul,add_sub_cancel_left,show ((K:ℤ)*h).toNat = K*h by rw [← Nat.cast_mul,Int.toNat_natCast]]
      push_cast
      ring

/-- The bounds of `exchange_core` that decrease exponentially with the length of a block. -/
def leak (C κ b N : ℝ) (h : ℕ) : ℝ := C*Real.exp (-(κ*h))*(N^2*b^2)

section Core
variable {η : Bond d} {ψ q p : One d} {l R h K : ℕ} {b S e N : ℝ} {n : ℕ} {x₀ b₀ b₁ σ t : ℤ} {W E : ℕ → Obs d (n+1)}

/-- The products of a current with the charge at the distance `R` are nearly a time derivative. -/
theorem exchange_core (hψ : Admissible η ψ) (hr : Rates (fieldEnergy η β ψ n) 1 C κ) (hb : 0 < b) (hj : Field (fieldEnergy η β ψ n) 1 l b (placeAt (η.jcur2 q) n)) (hD : Field (fieldEnergy η β ψ n) 1 l b (spinAt p n)) (hc : η.Conserves p)
    (hp : ‖p‖ ≤ b) (hp' : ‖η.jcur2 p‖ ≤ b) (hl : 3 ≤ l) (hh : 8*l < h) (hR : 6*h ≤ R) (hσ : Sign σ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hin : -1 ≤ x₀ ∧ x₀+K*h ≤ n+2) (hin' : -1 ≤ b₀ ∧ b₁ ≤ n+2) (hs : (n+3)^2*Real.exp (-(κ*((h:ℝ)/4-2*l))) ≤ 1) (hW : ∀ i < K, Primitive η β ψ q n h (x₀+i*h) S e N (W i) (E i)) :
    ∃ V : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-∑ x ∈ Ico x₀ (x₀+K*h), ∑ y ∈ Ico b₀ b₁, weight R (σ*(y-x)-t)•(placeAt (η.jcur2 q) n x*spinAt p n y)) ≤
        2*C*(l+1)^2*(b*b)*√(K*h*(4*h/(R:ℝ)^2))+√(K*(12*(e^2*((4*C*(l+1)*b)^2/R))+(12+K)*leak C κ b N h))+√(K*(12*(S^2*(2*b/R)^2)+(12+K)*leak C κ b N h)) ∧
      deviation (fieldEnergy η β ψ n) 1 V ≤ √(K*(12*(S^2*((4*C*(l+1)*b)^2/R))+(12+K)*leak C κ b N h)) ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near l x X → ‖X‖ ≤ b → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ K*(C*Real.exp (-(κ*h))*(N*b^2)) := by
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH : Hᴴ = H := hr.herm
  have hC := hr.one_le
  have hκ := hr.pos
  have hh₀ : 0 < h := by omega
  have hh₁ : (0:ℝ) < h := by exact_mod_cast hh₀
  have hR₀ : 0 < R := by omega
  have hR₁ : (0:ℝ) < R := by exact_mod_cast hR₀
  have hRh : 6*(h:ℝ) ≤ R := by exact_mod_cast hR
  have hlh : 8*(l:ℝ) < h := by exact_mod_cast hh
  have hl₀ : (3:ℝ) ≤ l := by exact_mod_cast hl
  choose u v huv hvu hside₁ hside₂ hint using fun i : ℕ => weight_interval (R:=R) hσ b₀ b₁ (x₀+i*h) t
  let j := placeAt (η.jcur2 q) n
  let D := spinAt p n
  let Q (i : ℕ) := chargeAverage p n R (u i) (v i)
  let J (i : ℕ) := ∑ x ∈ Ico (x₀+i*h) (x₀+i*h+h), j x
  let V := ∑ i ∈ range K, W i*Q i
  have hQn (i : ℕ) : ‖Q i‖ ≤ b := average_norm hp hR₀ (hvu i)
  have hQm (i : ℕ) : gibbs H 1 (Q i) = 0 := average_mean hD.mean
  have hQs (i : ℕ) : (gibbs H 1 ((Q i)ᴴ*Q i)).re ≤ (4*C*(l+1)*b)^2/R := average_second hr hD hb hR₀ (hvu i)
  have hQd (i : ℕ) : dot H₀ (Q i) = (R:ℂ)⁻¹•(placeAt (η.jcur2 p) n (u i-1)-placeAt (η.jcur2 p) n (v i-1)) := average_dot hc (huv i)
  have hside : (∀ i : ℕ, Avoid (fun k => (k.val:ℝ) < x₀+i*h+5*h) (Q i) ∧ Avoid (fun k => (k.val:ℝ) < x₀+i*h+4*h) (dot H₀ (Q i))) ∨
      ∀ i : ℕ, Avoid (fun k => (x₀:ℝ)+i*h-5*h < (k.val:ℝ)) (Q i) ∧ Avoid (fun k => (x₀:ℝ)+i*h-3*h < (k.val:ℝ)) (dot H₀ (Q i)) := by
    rcases hσ with h₁ | h₁
    · refine .inl fun i => ?_
      have hu : (x₀:ℝ)+i*h+R ≤ u i := by exact_mod_cast (show x₀+i*h+R ≤ u i by linarith [hside₁ i h₁])
      exact ⟨average_left.mono fun k hk => by linarith,(dot_left average_left).mono fun k hk => by linarith⟩
    · refine .inr fun i => ?_
      have hv : (v i:ℝ) ≤ x₀+i*h-R+1 := by exact_mod_cast (show v i ≤ x₀+i*h-R+1 by linarith [hside₂ i h₁])
      exact ⟨average_right.mono fun k hk => by linarith,(dot_right (average_right.mono fun k (hk : (v i:ℝ) < k.val) => hk.le)).mono fun k hk => by linarith⟩
  have hx (i : ℕ) : (((x₀+i*h:ℤ)):ℝ) = x₀+i*h := by push_cast; rfl
  have hlk : leak C κ b N h = C*Real.exp (-(κ*h))*(N^2*b^2) := rfl
  have hQb : 2*b/R ≤ b := by
    rw [div_le_iff₀ hR₁]
    nlinarith
  have hQd' (i : ℕ) : ‖dot H₀ (Q i)‖ ≤ 2*b/R := by
    rw [hQd,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [(placeAt_norm (η.jcur2 p) n (u i-1)).trans hp',(placeAt_norm (η.jcur2 p) n (v i-1)).trans hp'])) hR₁.le
  have hsW (i : ℕ) (hi : i < K) : (gibbs H 1 ((W i)ᴴ*W i)).re ≤ S^2 := by
    rw [dev_sq hH (hW i hi).mean]
    exact pow_le_pow_left₀ (dev_nonneg _ _ _) (hW i hi).size 2
  have hsE (i : ℕ) (hi : i < K) : (gibbs H 1 ((E i)ᴴ*E i)).re ≤ e^2 := by
    rw [dev_sq hH (hW i hi).error_mean]
    exact pow_le_pow_left₀ (dev_nonneg _ _ _) (hW i hi).error 2
  have hsd (i : ℕ) : (gibbs H 1 ((dot H₀ (Q i))ᴴ*dot H₀ (Q i))).re ≤ (2*b/R)^2 := by
    rw [dev_sq hH (dot_mean (hψ.stationary β n).commute _ _)]
    exact pow_le_pow_left₀ (dev_nonneg _ _ _) ((dev_norm hH _).trans (hQd' i)) 2
  have hWr (i : ℕ) (hi : i < K) : Avoid (fun k => (x₀:ℝ)+i*h+3*h < (k.val:ℝ)) (W i) := (hW i hi).right.mono fun k hk => by rw [hx]; linarith
  have hWl (i : ℕ) (hi : i < K) : Avoid (fun k => (k.val:ℝ) < x₀+i*h-2*h) (W i) := (hW i hi).left.mono fun k hk => by rw [hx]; linarith
  have hEr (i : ℕ) (hi : i < K) : Avoid (fun k => (x₀:ℝ)+i*h+3*h < (k.val:ℝ)) (E i) := (hW i hi).error_right.mono fun k hk => by rw [hx]; linarith
  have hEl (i : ℕ) (hi : i < K) : Avoid (fun k => (k.val:ℝ) < x₀+i*h-2*h) (E i) := (hW i hi).error_left.mono fun k hk => by rw [hx]; linarith
  have hsQ : (∀ i < K, Avoid (fun k => (k.val:ℝ) < x₀+i*h+4*h) (Q i)) ∨ ∀ i < K, Avoid (fun k => (x₀:ℝ)+i*h-3*h < (k.val:ℝ)) (Q i) :=
    hside.imp (fun h i _ => (h i).1.mono fun k hk => by linarith) fun h i _ => (h i).1.mono fun k hk => by linarith
  have hsD : (∀ i < K, Avoid (fun k => (k.val:ℝ) < x₀+i*h+4*h) (dot H₀ (Q i))) ∨ ∀ i < K, Avoid (fun k => (x₀:ℝ)+i*h-3*h < (k.val:ℝ)) (dot H₀ (Q i)) :=
    hside.imp (fun h i _ => (h i).2) fun h i _ => (h i).2
  have h₁ : deviation H 1 (∑ i ∈ range K, E i*Q i) ≤ √(K*(12*(e^2*((4*C*(l+1)*b)^2/R))+(12+K)*leak C κ b N h)) :=
    Real.le_sqrt_of_sq_le (sided_sum hr hh₀ (fun i hi => (hW i hi).error_mean) hsE (fun i _ => hQs i) (fun i hi => (hW i hi).error_norm) (fun i _ => hQn i) hEr hEl hsQ)
  have h₂ : deviation H 1 (∑ i ∈ range K, W i*dot H₀ (Q i)) ≤ √(K*(12*(S^2*(2*b/R)^2)+(12+K)*leak C κ b N h)) :=
    Real.le_sqrt_of_sq_le (sided_sum hr hh₀ (fun i hi => (hW i hi).mean) hsW (fun i _ => hsd i) (fun i hi => (hW i hi).norm) (fun i _ => (hQd' i).trans hQb) hWr hWl hsD)
  have h₃ : deviation H 1 V ≤ √(K*(12*(S^2*((4*C*(l+1)*b)^2/R))+(12+K)*leak C κ b N h)) :=
    Real.le_sqrt_of_sq_le (sided_sum hr hh₀ (fun i hi => (hW i hi).mean) hsW (fun i _ => hQs i) (fun i hi => (hW i hi).norm) (fun i _ => hQn i) hWr hWl hsQ)
  let a (z : ℤ × ℤ) : ℂ := weight R (σ*(z.2-z.1)-t)-weight R (σ*(z.2-base x₀ h z.1)-t)
  let s := Ico x₀ (x₀+K*h) ×ˢ Ico b₀ b₁
  have h₄ : deviation H 1 (∑ z ∈ s, a z•(j z.1*D z.2)) ≤ 2*C*(l+1)^2*(b*b)*√(K*h*(4*h/(R:ℝ)^2)) := shift_sum hr hj hD hb hh hR hσ ht hin hin' hs
  have hJ : ∑ x ∈ Ico x₀ (x₀+K*h), ∑ y ∈ Ico b₀ b₁, weight R (σ*(y-base x₀ h x)-t)•(j x*D y) = ∑ i ∈ range K, J i*Q i := by
    rw [sum_blocks]
    refine sum_congr rfl fun i _ => ?_
    simp only [J,Q]
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_Ico.mp hx
    have e : base x₀ h x = x₀+i*h := by
      have k₁ : (x-x₀)/h = i := by
        rw [Int.ediv_eq_iff_of_pos (by omega)]
        constructor <;> linarith
      simp only [base]
      rw [k₁,mul_comm]
    rw [e,weight_sum (hint i) fun y => j x*D y,chargeAverage,mul_smul_comm,mul_sum]
  have hsplit : ∑ x ∈ Ico x₀ (x₀+K*h), ∑ y ∈ Ico b₀ b₁, weight R (σ*(y-x)-t)•(j x*D y) = ∑ z ∈ s, a z•(j z.1*D z.2)+∑ i ∈ range K, J i*Q i := by
    rw [← hJ,sum_product,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_smul]
    congr 1
    simp only [a]
    ring
  have hV : dot H₀ V-∑ x ∈ Ico x₀ (x₀+K*h), ∑ y ∈ Ico b₀ b₁, weight R (σ*(y-x)-t)•(j x*D y) = ∑ i ∈ range K, E i*Q i+∑ i ∈ range K, W i*dot H₀ (Q i)-∑ z ∈ s, a z•(j z.1*D z.2) := by
    have e : dot H₀ V = ∑ i ∈ range K, J i*Q i+(∑ i ∈ range K, E i*Q i+∑ i ∈ range K, W i*dot H₀ (Q i)) := by
      simp only [V]
      rw [map_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [dot_mul,(hW i (mem_range.mp hi)).flow,Matrix.add_mul,add_assoc]
    rw [hsplit,e]
    abel
  refine ⟨V,?_,h₃,fun x X hX hXn => ?_⟩
  · rw [hV]
    refine (dev_sub hH _ _).trans ((add_le_add ((deviation_sum _ _ _ _ hH).trans (add_le_add h₁ h₂)) h₄).trans_eq (by ring))
  · simp only [V]
    rw [mul_sum,gibbs_sum]
    refine (norm_sum_le_of_le _ fun i hi => ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
    have hi' := mem_range.mp hi
    have hP := hW i hi'
    refine triple_small hr hh₁ (x:=x₀+i*h) hX hlh hXn hP.norm (hQn i) hP.mean (hQm i) (hP.right.mono fun k hk => by rw [hx]; linarith) (hP.left.mono fun k hk => by rw [hx]; linarith) ?_
    exact hside.imp (fun h => (h i).1) fun h => (h i).1

end Core

/-- An exponential of the length of a block is smaller than every power. -/
theorem power_exp (a : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun h : ℕ => (h:ℝ)^a*Real.exp (-(c*h))) atTop (𝓝 0) := by
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h₂ := h₁.const_mul (c^a)⁻¹
  rw [mul_zero] at h₂
  refine h₂.congr fun h => ?_
  simp only [Function.comp]
  rw [mul_pow]
  field_simp

/-- For a current that is nearly a time derivative, its products with the charge at the distance of `m` blocks are nearly a time derivative. The total length of the blocks is `K*h`. -/
theorem Smooth.exchange {η : Bond d} {ψ q p : One d} (hψ : Admissible η ψ) (hq : Smooth η β ψ q) (hc : η.Conserves q) (hc' : η.Conserves p) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x) = 0) {l : ℕ} (hl : 3 ≤ l) {b : ℝ}
    (hb : 0 < b) (hj : ‖η.jcur2 q‖ ≤ b) (hp : ‖p‖ ≤ b) (hp' : ‖η.jcur2 p‖ ≤ b) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ h : ℕ in atTop, ∀ (n K : ℕ) (x₀ b₀ b₁ σ t : ℤ), n ≤ h^k → Sign σ → 0 ≤ t → t ≤ 1 → h ≤ x₀ → x₀+K*h+2*h ≤ n → -1 ≤ b₀ → b₁ ≤ n+2 → ∃ V : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-∑ x ∈ Ico x₀ (x₀+K*h), ∑ y ∈ Ico b₀ b₁, weight (m*h) (σ*(y-x)-t)•(placeAt (η.jcur2 q) n x*spinAt p n y)) ≤ ε*√((K:ℝ)/m) ∧
      deviation (fieldEnergy η β ψ n) 1 V ≤ ε*√(K*h*(m*h)) ∧ ∀ (x : ℤ) (X : Obs d (n+1)), Near l x X → ‖X‖ ≤ b → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ ε := by
  obtain ⟨C,κ,hC,hκ,hr⟩ := rates_exist η β hψ
  let A := 4*C*(l+1)*b
  let ε₁ := ε/(30*(A+b))
  have hA : 0 < A := by positivity
  have hε₁ : 0 < ε₁ := by positivity
  have e₁ : 12*ε₁^2*A^2 ≤ ε^2/18 := by
    have : ε₁*A ≤ ε/30 := by
      simp only [ε₁]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hε hb]
    have := pow_le_pow_left₀ (by positivity) this 2
    linarith [show 12*ε₁^2*A^2 = 12*(ε₁*A)^2 by ring,show (ε/30)^2 = ε^2/900 by ring,sq_nonneg ε]
  have e₂ : 48*ε₁^2*b^2 ≤ ε^2/18 := by
    have : ε₁*b ≤ ε/30 := by
      simp only [ε₁]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hε hA]
    have := pow_le_pow_left₀ (by positivity) this 2
    linarith [show 48*ε₁^2*b^2 = 48*(ε₁*b)^2 by ring,show (ε/30)^2 = ε^2/900 by ring,sq_nonneg ε]
  let B := 2*C*(l+1)^2*(b*b)
  have hB : 0 < B := by positivity
  refine ⟨⌈(6*B/ε)^2⌉₊+6,fun m hm => ?_⟩
  have hm₆ : 6 ≤ m := by omega
  have hm₁ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmB : (6*B/ε)^2 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(6*B/ε)^2⌉₊ ≤ m))
  have l₁ : Tendsto (fun h : ℕ => (12+(h:ℝ)^k)*leak C κ b ((h:ℝ)^(3*k+3)) h) atTop (𝓝 0) := by
    have := ((power_exp (6*k+6) hκ).const_mul (12*C*b^2)).add ((power_exp (7*k+6) hκ).const_mul (C*b^2))
    simp only [mul_zero,add_zero] at this
    refine this.congr fun h => ?_
    unfold leak
    ring
  have l₂ : Tendsto (fun h : ℕ => (h:ℝ)^k*(C*Real.exp (-(κ*h))*((h:ℝ)^(3*k+3)*b^2))) atTop (𝓝 0) := by
    have := (power_exp (4*k+3) hκ).const_mul (C*b^2)
    rw [mul_zero] at this
    refine this.congr fun h => ?_
    ring
  have l₃ : Tendsto (fun h : ℕ => ((h:ℝ)^k+3)^2*Real.exp (-(κ*((h:ℝ)/4-2*l)))) atTop (𝓝 0) := by
    have hκ' : 0 < κ/4 := by positivity
    have := ((((power_exp (2*k) hκ').add ((power_exp k hκ').const_mul 6)).add ((power_exp 0 hκ').const_mul 9))).const_mul (Real.exp (κ*(2*l)))
    simp only [mul_zero,add_zero] at this
    refine this.congr fun h => ?_
    rw [show -(κ*((h:ℝ)/4-2*l)) = κ*(2*l)+-(κ/4*h) by ring,Real.exp_add]
    ring
  filter_upwards [hq.blocks hψ hc k hε₁,l₁.eventually_le_const (show 0 < ε^2/(18*m) by positivity),l₂.eventually_le_const hε,l₃.eventually_le_const one_pos,eventually_gt_atTop (8*l)] with h h₁ h₂ h₃ h₄ h₅
    n K x₀ b₀ b₁ σ t hn hσ ht ht' hx hx' hb₀ hb₁
  have hh : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hK : (K:ℝ) ≤ (h:ℝ)^k := by
    have : K ≤ K*h := Nat.le_mul_of_pos_right K (by omega)
    have : (K:ℤ)*h ≤ n := by linarith
    have : K*h ≤ n := by exact_mod_cast this
    exact_mod_cast (by omega : K ≤ h^k)
  have hK₀ : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hblock (i : ℕ) : ∃ W E : Obs d (n+1), i < K → Primitive η β ψ q n h (x₀+i*h) (ε₁*h) (ε₁*√(h:ℝ)) ((h:ℝ)^(3*k+3)) W E := by
    by_cases hi : i < K
    · have h₀ : (0:ℤ) ≤ i*h := by positivity
      have h₆ : ((i:ℤ)+1)*h ≤ K*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      obtain ⟨W,E,hW⟩ := h₁ n (x₀+i*h) hn (by linarith) (by linarith)
      exact ⟨W,E,fun _ => hW⟩
    · exact ⟨0,0,fun h => absurd h hi⟩
  choose W E hW using hblock
  have hj' : Field (fieldEnergy η β ψ n) 1 l b (placeAt (η.jcur2 q) n) := ⟨fun x => (placeAt_near _ _ _).mono (by push_cast; linarith [show (3:ℝ) ≤ l by exact_mod_cast hl]),fun x => (placeAt_norm _ _ _).trans hj,
    fun x => current_mean hψ hc n x⟩
  have hD : Field (fieldEnergy η β ψ n) 1 l b (spinAt p n) := ⟨fun x => spinAt_near _ _ _ _,fun x => (spinAt_norm _ _ _).trans hp,hz n⟩
  have hs : (n+3)^2*Real.exp (-(κ*((h:ℝ)/4-2*l))) ≤ 1 := by
    refine le_trans ?_ h₄
    have : (n:ℝ) ≤ (h:ℝ)^k := by exact_mod_cast hn
    gcongr
  obtain ⟨V,k₁,k₂,k₃⟩ := exchange_core (R:=m*h) (b₀:=b₀) (b₁:=b₁) hψ (hr n) hb hj' hD hc' hp hp' hl h₅ (Nat.mul_le_mul_right h hm₆) hσ ht ht' ⟨by omega,by linarith⟩ ⟨hb₀,hb₁⟩ hs fun i hi => hW i hi
  have hleak : (12+K)*leak C κ b ((h:ℝ)^(3*k+3)) h ≤ ε^2/(18*m) := by
    refine le_trans ?_ h₂
    have : 0 ≤ leak C κ b ((h:ℝ)^(3*k+3)) h := by unfold leak; positivity
    gcongr
  have hR : ((m*h:ℕ):ℝ) = m*h := by push_cast; rfl
  rw [hR] at k₁ k₂
  have root {z : ℝ} (hz : z ≤ (ε/3)^2/m) : √(K*z) ≤ ε/3*√((K:ℝ)/m) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc _ ≤ K*((ε/3)^2/m) := mul_le_mul_of_nonneg_left hz hK₀
      _ = _ := by ring
  refine ⟨V,k₁.trans ?_,k₂.trans ?_,fun x X hX hXn => (k₃ x X hX hXn).trans (le_trans ?_ h₃)⟩
  · have r₁ : B*√(K*h*(4*h/(m*h)^2)) ≤ ε/3*√((K:ℝ)/m) := by
      have e : (K:ℝ)*h*(4*h/(m*h)^2) = (K/m)*(4/m) := by field_simp
      rw [e,Real.sqrt_mul (by positivity)]
      have h₆ : B*√(4/(m:ℝ)) ≤ ε/3 := by
        rw [← le_div_iff₀' hB]
        refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [div_le_iff₀ hm₁]
        calc (4:ℝ) = (ε/3/B)^2*(6*B/ε)^2 := by field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hmB (by positivity)
      calc _ = B*√(4/(m:ℝ))*√((K:ℝ)/m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₆ (Real.sqrt_nonneg _)
    have r₂ : 12*((ε₁*√(h:ℝ))^2*(A^2/(m*h)))+(12+K)*leak C κ b ((h:ℝ)^(3*k+3)) h ≤ (ε/3)^2/m := by
      have e : 12*((ε₁*√(h:ℝ))^2*(A^2/(m*h))) = 12*ε₁^2*A^2/m := by
        rw [mul_pow,Real.sq_sqrt hh.le]
        field_simp
      rw [e]
      calc _ ≤ ε^2/18/m+ε^2/(18*m) := by gcongr
        _ = _ := by field_simp; norm_num
    have r₃ : 12*((ε₁*h)^2*(2*b/(m*h))^2)+(12+K)*leak C κ b ((h:ℝ)^(3*k+3)) h ≤ (ε/3)^2/m := by
      have e : 12*((ε₁*h)^2*(2*b/(m*h))^2) = 48*ε₁^2*b^2/m/m := by
        field_simp
        norm_num
      rw [e]
      have : 48*ε₁^2*b^2/m/m ≤ ε^2/18/m := by
        refine div_le_div_of_nonneg_right ((div_le_self (by positivity) ?_).trans e₂) hm₁.le
        exact_mod_cast (by omega : 1 ≤ m)
      calc _ ≤ ε^2/18/m+ε^2/(18*m) := add_le_add this hleak
        _ = _ := by field_simp; norm_num
    refine (add_le_add (add_le_add r₁ (root r₂)) (root r₃)).trans_eq (by ring)
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow ε,Real.sq_sqrt (by positivity)]
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have e : 12*((ε₁*h)^2*(A^2/(m*h))) = 12*ε₁^2*A^2*(h/m) := by field_simp
    have r₁ : 12*((ε₁*h)^2*(A^2/(m*h))) ≤ ε^2/18*(h*(m*h)) := by
      rw [e]
      refine mul_le_mul e₁ ((div_le_self hh.le hm').trans (le_mul_of_one_le_right hh.le (one_le_mul_of_one_le_of_one_le hm' hh₁))) (by positivity) (by positivity)
    have r₂ : (12+K)*leak C κ b ((h:ℝ)^(3*k+3)) h ≤ ε^2/18*(h*(m*h)) := by
      refine hleak.trans ?_
      rw [← div_div]
      exact (div_le_self (by positivity) hm').trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hh₁ (one_le_mul_of_one_le_of_one_le hm' hh₁)))
    calc _ ≤ (K:ℝ)*(ε^2/18*(h*(m*h))+ε^2/18*(h*(m*h))) := mul_le_mul_of_nonneg_left (add_le_add r₁ r₂) hK₀
      _ ≤ _ := by
        have : 0 ≤ (K:ℝ)*(ε^2*(h*(m*h))) := by positivity
        linarith [show ε^2*(K*h*(m*h)) = K*(ε^2*(h*(m*h))) by ring]
  · gcongr

end Kpz.ThermalOrder
