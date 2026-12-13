module

public import Quench.Protocol.ClockCriterion

/-!
# A scalar criterion at each size

Average the mean square discrepancies over label lists, with a
geometric weight on the order. The order cutoff and clock
resolution may both diverge arbitrarily slowly. A single
nonnegative real number, computed by finite sums at each index,
then detects agreement of every separated equilibrium trace.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ : Type*} [Fintype κ] {l : Filter ι} {T : ℝ}

def orderWeight (κ : Type*) [Fintype κ] (m : ℕ) :=
  (1/2:ℝ)^(m+1) / (max (Fintype.card κ:ℝ) 1)^m

theorem orderWeight_pos (κ : Type*) [Fintype κ] (m : ℕ) : 0 < orderWeight κ m := by
  unfold orderWeight; positivity

theorem State.echo_le_one {J H : Type*} [Fintype J] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : State J H) (V : H ≃ₗᵢ[ℂ] H) :
    ‖ρ.echo V‖ ≤ 1 := by
  rw [← ρ.purify_echo]
  exact (norm_inner_le_norm _ _).trans_eq (by simp [ρ.purify_norm])

namespace Family

variable (A B : Family ι κ) {N M : ι → ℕ}

def orderError (T : ℝ) (N : ι → ℕ) (i : ι) (m : ℕ) :=
  orderWeight κ m * ∑ a : Fin m → κ, A.discrepancy B T N a i

def clockError (T : ℝ) (N M : ι → ℕ) (i : ι) :=
  ∑ m ∈ Finset.range (M i), A.orderError B T N i m

theorem discrepancy_nonneg {m : ℕ} (a : Fin m → κ) (i : ι) :
    0 ≤ A.discrepancy B T N a i := Menu.nonneg _ _ _

theorem discrepancy_le {m : ℕ} (a : Fin m → κ) (i : ι) :
    A.discrepancy B T N a i ≤ 4 := by
  apply Menu.mean_le
  intro j
  have hh (u : Angles (2*m)) : ‖A.clock T a i u - B.clock T a i u‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add ((A.ref i).echo_le_one _) ((B.ref i).echo_le_one _)).trans_eq
      (by norm_num))
  exact (pow_le_pow_left₀ (norm_nonneg _) (hh _) 2).trans_eq (by norm_num)

theorem orderError_nonneg (i : ι) (m : ℕ) : 0 ≤ A.orderError B T N i m :=
  mul_nonneg (orderWeight_pos κ m).le
    (Finset.sum_nonneg fun a _ => A.discrepancy_nonneg B a i)

theorem orderError_le (i : ι) (m : ℕ) :
    A.orderError B T N i m ≤ (1/2:ℝ)^m * 2 := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => A.discrepancy_le B (T := T) (N := N) (m := m) a i))
    (orderWeight_pos κ m).le).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card κ)) (le_max_left _ (1:ℝ)) m)
    (by norm_num : (0:ℝ) ≤ 4)) (orderWeight_pos κ m).le).trans_eq
  rw [orderWeight,← mul_assoc,div_mul_cancel₀ _ (by positivity),pow_succ]
  ring

theorem discrepancy_le_error {i : ι} {m : ℕ} (hm : m < M i) (a : Fin m → κ) :
    A.discrepancy B T N a i ≤ A.clockError B T N M i / orderWeight κ m := by
  rw [le_div_iff₀ (orderWeight_pos _ _),mul_comm]
  refine (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun b _ => A.discrepancy_nonneg B b i) (Finset.mem_univ a))
    (orderWeight_pos κ m).le).trans ?_
  exact Finset.single_le_sum (fun r _ => A.orderError_nonneg B i r) (Finset.mem_range.mpr hm)

theorem clockError_converges (hm : Tendsto M l atTop)
    (h : ∀ (m : ℕ) (a : Fin m → κ), Tendsto (A.discrepancy B T N a) l (𝓝 0)) :
    Tendsto (A.clockError B T N M) l (𝓝 0) := by
  let f := fun i m => if m < M i then A.orderError B T N i m else 0
  have he (i : ι) : ∑' m, f i m = A.clockError B T N M i := by
    rw [tsum_eq_sum (s := Finset.range (M i)) (by
      intro m hm'; exact ite_eq_right (fun h' => hm' (Finset.mem_range.mpr h')))]
    exact Finset.sum_congr rfl fun m hm' => ite_eq_left (Finset.mem_range.mp hm')
  have ht (m : ℕ) : Tendsto (fun i => f i m) l (𝓝 0) := by
    have hh : Tendsto (fun i => A.orderError B T N i m) l (𝓝 0) := by
      simpa [orderError] using
        (tendsto_finsetSum Finset.univ (fun a _ => h m a)).const_mul (orderWeight κ m)
    exact hh.congr' ((hm.eventually (eventually_gt_atTop m)).mono fun _ hi => (ite_eq_left hi).symm)
  have hb : ∀ᶠ i in l, ∀ m, ‖f i m‖ ≤ (1/2:ℝ)^m * 2 := by
    refine .of_forall fun i m => ?_
    unfold f
    split
    · rw [Real.norm_of_nonneg (A.orderError_nonneg B i m)]
      exact A.orderError_le B i m
    rw [norm_zero]
    positivity
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right 2
  simpa only [he,tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := f) (g := fun _ => 0) hs ht hb

variable [l.NeBot] [l.IsCountablyGenerated]

theorem clockError_iff (hT : 0 < T) (hn : Tendsto N l atTop) (hm : Tendsto M l atTop) :
    Tendsto (A.clockError B T N M) l (𝓝 0) ↔
    Words l (fun i => A.data i - B.data i) := by
  rw [← A.mean_square_iff B hT hn]
  refine ⟨fun he m a => ?_,A.clockError_converges B hm⟩
  have ht := he.div_const (orderWeight κ m)
  rw [zero_div] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall (A.discrepancy_nonneg B a))
    ((hm.eventually (eventually_gt_atTop m)).mono fun _ hi => A.discrepancy_le_error B hi a)

theorem clockError_limits_iff {N M : ι × ι → ℕ} (hT : 0 < T)
    (hn : Tendsto N (l ×ˢ l) atTop) (hm : Tendsto M (l ×ˢ l) atTop) :
    Tendsto ((A.reindex Prod.fst).clockError (A.reindex Prod.snd) T N M)
      (l ×ˢ l) (𝓝 0) ↔ WordLimits l A.data := by
  rw [wordLimits_iff]
  exact (A.reindex Prod.fst).clockError_iff (A.reindex Prod.snd) hT hn hm

end Family

end Quench.Protocol
end
