import Kpz.ThermalCells.VarianceTransfer
import Kpz.ThermalTransport.PacketVariance
import Kpz.ThermalHierarchy.PacketOverlap
import Kpz.Transport.BondFourier

/-!
# A slowly varying packet

The amplitudes are a smooth bump of width `2M` minus its translate by `2M`. They
change by at most `2/M` from one position to the next, and their Fourier transform is
concentrated at momenta of the order `1/M`. It is small at much smaller momenta because the sum of
the amplitudes vanishes.
-/

noncomputable section

open Finset Kpz.Setting Kpz.ThermalHierarchy
open Kpz.ThermalTransport.Equilibrium

namespace Kpz.ThermalTransport.Test

/-- The indicator function of an interval of length `M`. -/
def box (M s x : ℕ) : ℝ := if s ≤ x ∧ x < s+M then 1 else 0

/-- The average of `M` neighbouring intervals. -/
def ramp (M s x : ℕ) : ℝ := (M:ℝ)⁻¹*∑ j ∈ range M, box M (s+j+1) x

/-- The difference of two bumps. -/
def wave (M x : ℕ) : ℝ := ramp M 0 x - ramp M (2*M) x

variable {M n : ℕ}

lemma ramp_zero {s x : ℕ} (h : x ≤ s ∨ s+2*M ≤ x) : ramp M s x = 0 := by
  rw [ramp,sum_eq_zero,mul_zero]
  intro j hj
  rw [mem_range] at hj
  rw [box,if_neg (by omega)]

lemma wave_support {x : ℕ} (h : wave M x ≠ 0) : 0 < x ∧ x < 4*M := by
  by_contra h₁
  refine h ?_
  rw [wave,ramp_zero (by omega),ramp_zero (by omega),sub_zero]

lemma ramp_step (s x : ℕ) : |ramp M s (x+1) - ramp M s x| ≤ (M:ℝ)⁻¹ := by
  have h₁ (j : ℕ) : box M (s+j+1) (x+1) = box M (s+j) x := by
    unfold box
    congr 1
    exact propext ⟨fun h => ⟨by omega,by omega⟩,fun h => ⟨by omega,by omega⟩⟩
  have h₂ : ∑ j ∈ range M, box M (s+j+1) (x+1) - ∑ j ∈ range M, box M (s+j+1) x =
      box M s x - box M (s+M) x := by
    rw [← sum_sub_distrib]
    simp only [h₁]
    have := sum_range_sub' (fun j => box M (s+j) x) M
    simpa only [add_zero,← add_assoc] using this
  rw [ramp,ramp,← mul_sub,h₂,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)⁻¹)]
  refine mul_le_of_le_one_right (by positivity) ?_
  unfold box
  split_ifs <;> norm_num

lemma wave_step (x : ℕ) : |wave M (x+1) - wave M x| ≤ 2*(M:ℝ)⁻¹ := by
  have h₁ := ramp_step (M := M) 0 x
  have h₂ := ramp_step (M := M) (2*M) x
  have h₃ : wave M (x+1) - wave M x =
    (ramp M 0 (x+1) - ramp M 0 x) - (ramp M (2*M) (x+1) - ramp M (2*M) x) := by unfold wave; ring
  rw [h₃]
  exact (abs_sub _ _).trans (by linarith)

lemma wave_gap [NeZero n] (hM : 0 < M) (hn : 4*M < n) :
    Packet.gap (fun x : Fin n => wave M x.val) 1 ≤ 16/M := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h₁ (x : Fin n) : (wave M (x+1).val - wave M x.val)^2 ≤
      if x.val < 4*M then (2*(M:ℝ)⁻¹)^2 else 0 := by
    have h₂ : (x+1).val = (x.val+1) % n := by
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    split_ifs with h
    · rw [h₂,Nat.mod_eq_of_lt (by omega),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (wave_step _) 2
    · have h₃ : wave M x.val = 0 := by
        by_contra h₄; exact h (wave_support h₄).2
      have h₄ : wave M (x+1).val = 0 := by
        by_contra h₅
        have h₆ := wave_support h₅
        rw [h₂] at h₆
        rcases Nat.lt_or_ge (x.val+1) n with h₇ | h₇
        · rw [Nat.mod_eq_of_lt h₇] at h₆; omega
        · rw [show x.val+1 = n by omega,Nat.mod_self] at h₆; omega
      rw [h₃,h₄]; norm_num
  refine (sum_le_sum fun x _ => h₁ x).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < 4*M then (2*(M:ℝ)⁻¹)^2 else 0) n,← sum_filter,
    sum_const,nsmul_eq_mul]
  have h₂ : (((range n).filter (· < 4*M)).card:ℝ) ≤ 4*M := by
    have : ((range n).filter (· < 4*M)).card ≤ 4*M := by
      refine (card_le_card (fun x hx => ?_)).trans (card_range (4*M)).le
      exact mem_range.mpr (mem_filter.mp hx).2
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq ?_)
  field_simp; norm_num

/-- The sum of a function against the indicator function of an interval. -/
lemma box_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) {s : ℕ}
    (h : s+M ≤ n) : ∑ x ∈ range n, box M s x • f x = ∑ i ∈ range M, f (s+i) := by
  have h₁ (x : ℕ) : box M s x • f x = if x ∈ Ico s (s+M) then f x else 0 := by
    unfold box
    simp only [mem_Ico]
    split_ifs <;> simp
  simp only [h₁]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (fun x hx => by
    rw [mem_Ico] at hx; rw [mem_range]; omega),sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

lemma ramp_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) {s : ℕ}
    (h : s+2*M ≤ n) : ∑ x ∈ range n, ramp M s x • f x =
      (M:ℝ)⁻¹ • ∑ j ∈ range M, ∑ i ∈ range M, f (s+j+1+i) := by
  simp only [ramp,mul_smul,sum_smul]
  rw [← smul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => box_sum f ?_
  rw [mem_range] at hj; omega

lemma wave_square (hM : 0 < M) (hn : 4*M < n) :
    (M:ℝ)/2 ≤ ∑ x : Fin n, wave M x.val^2 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [Fin.sum_univ_eq_sum_range (fun x => wave M x^2) n]
  have h₁ : ∑ x ∈ range (2*M+1), wave M x = M := by
    have h₂ : ∑ x ∈ range (2*M+1), wave M x = ∑ x ∈ range (2*M+1), ramp M 0 x • (1:ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      rw [wave,ramp_zero (s := 2*M) (by omega),sub_zero,smul_eq_mul,mul_one]
    rw [h₂,ramp_sum _ (by omega)]
    simp only [sum_const,card_range,nsmul_eq_mul,smul_eq_mul,mul_one]
    field_simp
  have h₂ : ∑ x ∈ range (2*M+1), wave M x = ∑ x ∈ Ico 1 (2*M+1), wave M x := by
    rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot (by omega)]
    have h₃ : wave M 0 = 0 := by
      by_contra h; exact absurd (wave_support h).1 (lt_irrefl _)
    rw [h₃,zero_add]
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Ico 1 (2*M+1)) (f := wave M)
  rw [← h₂,h₁,Nat.card_Ico,Nat.add_sub_cancel] at h₃
  push_cast at h₃
  have h₄ : ∑ x ∈ Ico 1 (2*M+1), wave M x^2 ≤ ∑ x ∈ range n, wave M x^2 :=
    sum_le_sum_of_subset_of_nonneg (fun x hx => by
      rw [mem_Ico] at hx; rw [mem_range]; omega) fun _ _ _ => sq_nonneg _
  have h₅ : (M:ℝ) ≤ 2*∑ x ∈ Ico 1 (2*M+1), wave M x^2 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc (M:ℝ)*M = M^2 := (sq _).symm
      _ ≤ _ := h₃
      _ = _ := by ring
  linarith

lemma ph_add' (k : ℝ) (a b : ℤ) : ph k (a+b) = ph k a*ph k b := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma ph_change (k : ℝ) (N : ℕ) : ‖ph k N - 1‖ = Dk (k*N) := by
  have h₁ : ph k N = Complex.exp (Complex.I*((-(k*N):ℝ):ℂ)) := by
    unfold ph; congr 1; push_cast; ring
  rw [h₁,Complex.norm_exp_I_mul_ofReal_sub_one,Dk,norm_mul,Real.norm_ofNat,Real.norm_eq_abs,neg_div,
    Real.sin_neg,abs_neg]

lemma phaseSum_range (N : ℕ) (k : ℝ) : phaseSum N k = ∑ i ∈ range N, ph k i := by
  rw [phaseSum]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ph k i) N

lemma phaseSum_product (N : ℕ) (k : ℝ) : ‖phaseSum N k‖*Dk k = Dk (k*N) := by
  have h₁ (i : ℕ) : ph k i = ph k 1^i := by
    unfold ph
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have h₂ := geom_sum_mul (ph k 1) N
  rw [← ph_change k N,h₁ N,← h₂,norm_mul]
  have h₃ := ph_change k 1
  rw [Nat.cast_one,Nat.cast_one,mul_one] at h₃
  rw [h₃,phaseSum_range]
  simp only [h₁]

/-- **The Fourier transform of the amplitudes.** -/
lemma wave_hat (hn : 4*M < n) (k : ℝ) :
    ‖hat (fun x : Fin n => (x.val:ℤ)) (fun x => wave M x.val) k‖ =
      (M:ℝ)⁻¹*Dk (k*(2*M:ℕ))*‖phaseSum M k‖^2 := by
  have h₁ (s : ℕ) (hs : s+2*M ≤ n) : ∑ x ∈ range n, ramp M s x • ph k (x:ℤ) =
      (M:ℝ)⁻¹ • (ph k ((s+1:ℕ):ℤ)*phaseSum M k^2) := by
    rw [ramp_sum (fun x : ℕ => ph k (x:ℤ)) hs]
    congr 1
    rw [phaseSum_range,sq,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← ph_add',← ph_add']
    congr 1
    push_cast; ring
  have h₂ : hat (fun x : Fin n => (x.val:ℤ)) (fun x => wave M x.val) k =
      -((M:ℝ)⁻¹ • (ph k (1:ℕ)*(ph k (2*M:ℕ) - 1)*phaseSum M k^2)) := by
    rw [hat,Fin.sum_univ_eq_sum_range (fun x : ℕ => ((wave M x:ℝ):ℂ)*ph k (x:ℤ)) n]
    have h₃ (x : ℕ) : ((wave M x:ℝ):ℂ)*ph k (x:ℤ) =
        ramp M 0 x • ph k (x:ℤ) - ramp M (2*M) x • ph k (x:ℤ) := by
      rw [← sub_smul,Complex.real_smul]; rfl
    simp only [h₃]
    rw [sum_sub_distrib,h₁ 0 (by omega),h₁ (2*M) (by omega),← smul_sub,← smul_neg]
    congr 1
    rw [Nat.cast_add (2*M) 1,ph_add',zero_add]
    ring
  rw [h₂,norm_neg,norm_smul,norm_mul,norm_mul,norm_pow,ph_change,norm_ph,one_mul,
    Real.norm_of_nonneg (by positivity),mul_assoc]

/-- The transform is concentrated at momenta of the order `1/M`. -/
theorem wave_bound (hM : 0 < M) (hn : 4*M < n) {k ℓ : ℝ} (hk : 0 < |k|) (hk' : |k| ≤ Real.pi)
    (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    ‖hat (fun x : Fin n => (x.val:ℤ)) (fun x => wave M x.val) k‖^2 ≤
      4*Real.pi^4*(M:ℝ)^2*(M*|k|)^(1-ℓ) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hπ := Real.pi_pos
  have hπ₁ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨p,hp⟩ : ∃ p, p = ‖phaseSum M k‖ := ⟨_,rfl⟩
  have hp₀ : 0 ≤ p := by rw [hp]; positivity
  have hp₁ : p ≤ M := by rw [hp]; exact phaseSum_bound M k
  obtain ⟨u,hu⟩ : ∃ u, u = Dk (k*(2*M:ℕ)) := ⟨_,rfl⟩
  have hu₀ : 0 ≤ u := by rw [hu,Dk]; positivity
  have hD₂ (x : ℝ) : Dk x ≤ 2 := by
    unfold Dk; linarith [Real.abs_sin_le_one (x/2)]
  have hu₁ : u ≤ 2 := by rw [hu]; exact hD₂ _
  have hp₂ : p*|k| ≤ Real.pi := by
    have h₁ := phaseSum_product M k
    have h₂ := Kpz.Transport.Dk_ge_abs_jordan hk'
    rw [← hp] at h₁
    have h₃ : p*(2/Real.pi*|k|) ≤ 2 :=
      (mul_le_mul_of_nonneg_left h₂ hp₀).trans (h₁.le.trans (hD₂ _))
    have h₄ : p*(2/Real.pi*|k|) = p*|k| *2/Real.pi := by ring
    rw [h₄,div_le_iff₀ hπ] at h₃
    linarith
  obtain ⟨s,hs⟩ : ∃ s, s = M*|k| := ⟨_,rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hu₂ : u ≤ 2*s := by
    have h₁ := Dk_sq_le (k*(2*M:ℕ))
    rw [← hu] at h₁
    refine (pow_le_pow_iff_left₀ hu₀ (by positivity) two_ne_zero).mp (h₁.trans (le_of_eq ?_))
    rw [hs]
    push_cast
    calc (k*(2*M))^2 = 4*M^2*k^2 := by ring
      _ = 4*M^2*|k|^2 := by rw [sq_abs]
      _ = _ := by ring
  rw [wave_hat hn,← hp,← hu,← hs]
  rcases le_total s 1 with h | h
  · have h₁ : s^2 ≤ s^(1-ℓ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hs₀ h (by linarith)
    calc ((M:ℝ)⁻¹*u*p^2)^2 ≤ ((M:ℝ)⁻¹*(2*s)*(M:ℝ)^2)^2 := by gcongr
      _ = 4*1*(M:ℝ)^2*s^2 := by field_simp; ring
      _ ≤ 4*Real.pi^4*(M:ℝ)^2*s^(1-ℓ) := by
        gcongr
        exact one_le_pow₀ hπ₁
  · have h₁ : (s^4)⁻¹ ≤ s^(1-ℓ) := by
      rw [← Real.rpow_natCast,← Real.rpow_neg hs₀.le]
      refine Real.rpow_le_rpow_of_exponent_le h ?_
      push_cast; linarith
    have h₂ : p ≤ Real.pi*M/s := by
      rw [le_div_iff₀ hs₀,hs]
      calc p*(M*|k|) = p*|k| *M := by ring
        _ ≤ _ := by gcongr
    calc ((M:ℝ)⁻¹*u*p^2)^2 ≤ ((M:ℝ)⁻¹*2*(Real.pi*M/s)^2)^2 := by gcongr
      _ = 4*Real.pi^4*(M:ℝ)^2*(s^4)⁻¹ := by field_simp; ring
      _ ≤ _ := by gcongr

end Kpz.ThermalTransport.Test
