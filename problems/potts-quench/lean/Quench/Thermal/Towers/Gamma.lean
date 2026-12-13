module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

/-!
# Power estimates for the two families of thermal levels

The weights used to separate the two chiral indices are ratios of
gamma functions. Euler's limit formula gives their precise power at
infinity and bounds valid from the lowest level onwards.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def J (i : ℕ) : ℝ := i + 1
def G (a : ℝ) (i : ℕ) := Gamma (i+a)
def R (a b : ℝ) (i : ℕ) := G a i / G b i

variable {a b : ℝ} {f g : ℕ → ℝ}

theorem J_pos (i : ℕ) : 0 < J i := by unfold J; positivity
theorem one_le_J (i : ℕ) : 1 ≤ J i := by simp [J]
theorem J_mono : StrictMono J := by
  intro i j h
  simpa [J] using h

theorem J_tendsto : Tendsto J atTop atTop :=
  tendsto_atTop_mono (show (fun i : ℕ => (i:ℝ)) ≤ J from fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem G_pos (ha : 0 < a) (i : ℕ) : 0 < G a i := Gamma_pos_of_pos (by positivity)
theorem G_one (i : ℕ) : G 1 i = i.factorial := Gamma_nat_eq_factorial i
theorem R_pos (ha : 0 < a) (hb : 0 < b) (i : ℕ) : 0 < R a b i :=
  div_pos (G_pos ha i) (G_pos hb i)

theorem G_succ (ha : 0 < a) (i : ℕ) : G a (i+1) = (i+a) * G a i := by
  unfold G
  rw [Nat.cast_succ,add_right_comm,Gamma_add_one (by positivity : (i:ℝ)+a ≠ 0)]

theorem R_succ (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    R a b (i+1) = ((i:ℝ)+a) / (i+b) * R a b i := by
  rw [R,G_succ ha,G_succ hb,R,mul_div_mul_comm]

theorem R_increasing (hb : 0 < b) (h : b ≤ a) : Monotone (R a b) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [R_succ (hb.trans_le h) hb]
  exact le_mul_of_one_le_left (R_pos (hb.trans_le h) hb i).le
    ((one_le_div (by positivity)).mpr (by gcongr))

theorem R_decreasing (ha : 0 < a) (h : a ≤ b) : Antitone (R a b) := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [R_succ ha (ha.trans_le h)]
  exact mul_le_of_le_one_left (R_pos ha (ha.trans_le h) i).le
    (div_le_one_of_le₀ (by gcongr) (add_nonneg (Nat.cast_nonneg _) (ha.trans_le h).le))

private theorem G_prod (ha : 0 < a) (i : ℕ) :
    G a i = Gamma a * ∏ j ∈ Finset.range i, (a+j) := by
  induction i with
  | zero => simp [G]
  | succ i ih => rw [G_succ ha,ih,Finset.prod_range_succ]; ring

private theorem euler (ha : 0 < a) :
    Tendsto (fun i : ℕ => (i:ℝ)^a * (i.factorial:ℝ) / G a (i+1)) atTop (𝓝 1) := by
  have h := (GammaSeq_tendsto_Gamma a).div_const (Gamma a)
  rw [div_self (Gamma_pos_of_pos ha).ne'] at h
  refine h.congr fun i => ?_
  rw [G_prod ha, GammaSeq, div_div, mul_comm (Gamma a)]

private theorem ratio_euler (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i : ℕ => R a b (i+1) / (i:ℝ)^(a-b)) atTop (𝓝 1) := by
  have h := (euler hb).div (euler ha) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hf : (0:ℝ) < i.factorial := by positivity
  have ha' := G_pos ha (i+1)
  have hb' := G_pos hb (i+1)
  rw [Pi.div_apply,R,rpow_sub hi']
  field_simp

def Power (f : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ Tendsto (fun i => f i / J i ^ a) atTop (𝓝 1)

theorem R_power (ha : 0 < a) (hb : 0 < b) : Power (R a b) (a-b) := by
  have hu := (tendsto_natCast_div_add_atTop b).div
    (tendsto_natCast_div_add_atTop a) one_ne_zero
  have hv := (tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const
    (p := a-b) (Or.inl one_ne_zero)
  have h := ((ratio_euler ha hb).div hu (by simp : 1 / (1:ℝ) ≠ 0)).mul hv
  simp only [div_one,one_rpow,mul_one] at h
  refine ⟨R_pos ha hb,h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  rw [Pi.div_apply,Pi.div_apply,R_succ ha hb,div_rpow hi'.le (by positivity),J]
  field_simp

theorem Power.pos (h : Power f a) (i : ℕ) : 0 < f i := h.1 i

theorem Power.mul (h : Power f a) (k : Power g b) :
    Power (fun i => f i * g i) (a+b) := by
  refine ⟨fun i => mul_pos (h.pos i) (k.pos i),?_⟩
  have hh := h.2.mul k.2
  rw [one_mul] at hh
  exact hh.congr fun i => by rw [rpow_add (J_pos i),mul_div_mul_comm]

theorem Power.div (h : Power f a) (k : Power g b) :
    Power (fun i => f i / g i) (a-b) := by
  refine ⟨fun i => div_pos (h.pos i) (k.pos i),?_⟩
  have hh := h.2.div k.2 one_ne_zero
  rw [div_one] at hh
  exact hh.congr fun i => by rw [Pi.div_apply,rpow_sub (J_pos i),div_div_div_comm]

theorem Power.limit (h : Power f 0) : Tendsto f atTop (𝓝 1) := by simpa using h.2

theorem Power.upper (h : Power f a) : ∃ C : ℝ, 0 < C ∧ ∀ i, f i ≤ C * J i ^ a := by
  obtain ⟨C,hC⟩ := h.2.bddAbove_range
  have hu (i : ℕ) : f i / J i ^ a ≤ C := hC (mem_range_self i)
  exact ⟨C,(div_pos (h.pos 0) (rpow_pos_of_pos (J_pos _) _)).trans_le (hu 0),
    fun i => (div_le_iff₀ (rpow_pos_of_pos (J_pos _) _)).mp (hu i)⟩

theorem Power.lower (h : Power f a) : ∃ C : ℝ, 0 < C ∧ ∀ i, J i ^ a ≤ C * f i := by
  obtain ⟨C,hC⟩ := (h.2.inv₀ one_ne_zero).bddAbove_range
  have hu (i : ℕ) : J i ^ a / f i ≤ C := by
    rw [← inv_div]
    exact hC (mem_range_self i)
  exact ⟨C,(div_pos (rpow_pos_of_pos (J_pos _) _) (h.pos 0)).trans_le (hu 0),
    fun i => (div_le_iff₀ (h.pos i)).mp (hu i)⟩

theorem summable_J (ha : a < -1) : Summable (fun i => J i ^ a) := by
  simpa [J, Function.comp_def] using (summable_nat_rpow.mpr ha).comp_injective Nat.succ_injective

theorem Power.sum (h : Power f a) (ha : a < -1) : Summable f := by
  obtain ⟨C,_,hc⟩ := h.upper
  exact Summable.of_nonneg_of_le (fun i => (h.pos i).le) hc ((summable_J ha).mul_left C)

theorem Power.decay (h : Power f a) (ha : a < 0) : Tendsto f atTop (𝓝 0) := by
  have hh := h.2.mul ((tendsto_rpow_neg_atTop (by linarith : 0 < -a)).comp J_tendsto)
  rw [mul_zero,neg_neg] at hh
  exact hh.congr fun i => div_mul_cancel₀ _ (rpow_pos_of_pos (J_pos i) _).ne'

theorem power_add (ha : 0 < a) : Power (fun i : ℕ => (i:ℝ)+a) 1 := by
  have h := (tendsto_natCast_div_add_atTop (1:ℝ)).div
    (tendsto_natCast_div_add_atTop a) one_ne_zero
  rw [div_one] at h
  refine ⟨fun i => by positivity,h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  rw [Pi.div_apply,J,rpow_one]
  field_simp

theorem power_J (a : ℝ) : Power (fun i => J i ^ a) a :=
  ⟨fun i => rpow_pos_of_pos (J_pos i) _,tendsto_const_nhds.congr
    fun i => (div_self (rpow_pos_of_pos (J_pos i) a).ne').symm⟩

end Quench.Tower
end
