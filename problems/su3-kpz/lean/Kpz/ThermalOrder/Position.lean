import Mathlib

/-!
# Weighted sums along a filtration

A skew-adjoint generator moves the steps of a filtration by at most one, and its component transverse to each step is bounded. Multiplying the components of a vector by slowly varying weights then almost
commutes with the generator. We use this to compare the time integral of a weighted sum of sources with the time integral of the sum without weights.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Type*} [Fintype Y]

/-- The norm of a finite family of vectors. -/
def tot {E : Type*} [NormedAddCommGroup E] (v : Y → E) : ℝ := √(∑ y, ‖v y‖^2)

section Tot
variable {E : Type*} [NormedAddCommGroup E] (v w : Y → E)

theorem tot_nonneg : 0 ≤ tot v := Real.sqrt_nonneg _

theorem tot_sq : tot v^2 = ∑ y, ‖v y‖^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem tot_norm : tot v = ‖(WithLp.toLp 2 v : PiLp 2 fun _ : Y => E)‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem tot_add : tot (fun y => v y+w y) ≤ tot v+tot w := by
  rw [tot_norm,tot_norm,tot_norm]
  exact norm_add_le (WithLp.toLp 2 v : PiLp 2 fun _ : Y => E) (WithLp.toLp 2 w)

theorem tot_sum {J : Type*} (s : Finset J) (f : J → Y → E) : tot (fun y => ∑ j ∈ s, f j y) ≤ ∑ j ∈ s, tot (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tot]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (tot_add _ _).trans (add_le_add le_rfl ih)

theorem tot_mono {F : Type*} [NormedAddCommGroup F] {v : Y → E} {w : Y → F} (h : ∀ y, ‖v y‖ ≤ ‖w y‖) : tot v ≤ tot w :=
  Real.sqrt_le_sqrt (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (h y) 2)

theorem tot_le {a : ℝ} (ha : 0 ≤ a) (h : ∑ y, ‖v y‖^2 ≤ a^2) : tot v ≤ a := (Real.sqrt_le_left ha).mpr h

end Tot

variable [FiniteDimensional ℂ E]

/-- A filtration by subspaces and a skew-adjoint generator that moves each step by at most one. -/
structure Tower (S : ℕ → Submodule ℂ E) (A : E →ₗ[ℂ] E) (N : ℕ) (b : ℝ) : Prop where
  mono : Monotone S
  full : S N = ⊤
  skew : ∀ u v, ⟪A u,v⟫_ℂ = -⟪u,A v⟫_ℂ
  step : ∀ n, ∀ u ∈ S n, A u ∈ S (n+1)
  nonneg : 0 ≤ b
  bound : ∀ n, ∀ u ∈ S n, ‖A u-(S n).starProjection (A u)‖ ≤ b*‖u‖

variable {S : ℕ → Submodule ℂ E} {A : E →ₗ[ℂ] E} {N : ℕ} {b : ℝ}

/-- The component of a vector at the step `n`. -/
def comp (S : ℕ → Submodule ℂ E) (n : ℕ) : E →ₗ[ℂ] E := ((S n).starProjection : E →ₗ[ℂ] E)-(if n = 0 then 0 else ((S (n-1)).starProjection : E →ₗ[ℂ] E))

theorem comp_zero (u : E) : comp S 0 u = (S 0).starProjection u := by simp [comp]

theorem comp_succ (n : ℕ) (u : E) : comp S (n+1) u = (S (n+1)).starProjection u-(S n).starProjection u := by simp [comp]

theorem comp_mem (hS : Monotone S) (n : ℕ) (u : E) : comp S n u ∈ S n := by
  cases n with
  | zero => rw [comp_zero]; exact Submodule.starProjection_apply_mem _ _
  | succ n => rw [comp_succ]; exact (S (n+1)).sub_mem (Submodule.starProjection_apply_mem _ _) (hS (Nat.le_succ n) (Submodule.starProjection_apply_mem _ _))

/-- The component at `n` is orthogonal to the previous steps. -/
theorem comp_orth (hS : Monotone S) {m n : ℕ} (h : m < n) (u : E) {v : E} (hv : v ∈ S m) : ⟪v,comp S n u⟫_ℂ = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  have h₁ : v ∈ S k := hS (Nat.lt_succ_iff.mp h) hv
  have h₂ : v ∈ S (k+1) := hS (Nat.le_succ k) h₁
  have e (T : Submodule ℂ E) (hT : v ∈ T) : ⟪v,T.starProjection u⟫_ℂ = ⟪v,u⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hT]
  rw [comp_succ,inner_sub_right,e _ h₁,e _ h₂,sub_self]

theorem comp_self (hS : Monotone S) (n : ℕ) (u v : E) : ⟪comp S n u,comp S n v⟫_ℂ = ⟪comp S n u,v⟫_ℂ := by
  have h₁ : ⟪comp S n u,(S n).starProjection v⟫_ℂ = ⟪comp S n u,v⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (comp_mem hS n u)]
  cases n with
  | zero => rw [comp_zero v,h₁]
  | succ k =>
    rw [comp_succ k v,inner_sub_right,h₁,sub_eq_self]
    rw [← inner_conj_symm,comp_orth hS (Nat.lt_succ_self k) u (Submodule.starProjection_apply_mem _ _),map_zero]

theorem comp_sum (N : ℕ) (u : E) : ∑ n ∈ range (N+1), comp S n u = (S N).starProjection u := by
  induction N with
  | zero => rw [sum_range_one,comp_zero]
  | succ N ih => rw [sum_range_succ,ih,comp_succ,add_sub_cancel]

theorem comp_norm (n : ℕ) (hS : Monotone S) (u : E) : ‖comp S n u‖ ≤ ‖(S n).starProjection u‖ := by
  have h : ⟪comp S n u,comp S n u⟫_ℂ = ⟪comp S n u,(S n).starProjection u⟫_ℂ := by
    rw [comp_self hS,← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (comp_mem hS n u)]
  have h₁ : ‖comp S n u‖*‖comp S n u‖ ≤ ‖comp S n u‖*‖(S n).starProjection u‖ := by
    have h₂ : ‖⟪comp S n u,comp S n u⟫_ℂ‖ = ‖comp S n u‖*‖comp S n u‖ := by
      rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm]
    rw [← h₂,h]
    exact norm_inner_le_norm _ _
  rcases (norm_nonneg (comp S n u)).eq_or_lt with h₀ | h₀
  · rw [← h₀]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h₁ h₀

/-- The square norm of a sum of vectors at different steps. -/
theorem comp_pythagoras (hS : Monotone S) {J : Type*} (s : Finset J) (g : J → ℕ) (hg : Set.InjOn g s) (f : J → E) : ‖∑ i ∈ s, comp S (g i) (f i)‖^2 = ∑ i ∈ s, ‖comp S (g i) (f i)‖^2 := by
  have h : ⟪∑ i ∈ s, comp S (g i) (f i),∑ i ∈ s, comp S (g i) (f i)⟫_ℂ = ∑ i ∈ s, ⟪comp S (g i) (f i),comp S (g i) (f i)⟫_ℂ := by
    rw [sum_inner]
    refine sum_congr rfl fun m hm => ?_
    rw [inner_sum,sum_eq_single m]
    · intro n hn hne
      rcases lt_or_gt_of_ne fun h => hne (hg hn hm h) with h | h
      · rw [← inner_conj_symm,comp_orth hS h _ (comp_mem hS (g n) _),map_zero]
      · exact comp_orth hS h _ (comp_mem hS (g m) _)
    · exact fun h => (h hm).elim
  have h₁ := congrArg Complex.re h
  rw [Complex.re_sum] at h₁
  simpa only [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq] using h₁

/-- Higher components of a vector in a step vanish. -/
theorem comp_high (hS : Monotone S) {m n : ℕ} (h : m < n) {u : E} (hu : u ∈ S m) : comp S n u = 0 := by
  rw [← inner_self_eq_zero (𝕜:=ℂ),comp_self hS,← inner_conj_symm,comp_orth hS h _ hu,map_zero]

theorem comp_comp (hS : Monotone S) (m n : ℕ) (u : E) : comp S m (comp S n u) = if m = n then comp S n u else 0 := by
  rcases lt_trichotomy m n with h | rfl | h
  · rw [ite_eq_right h.ne,← inner_self_eq_zero (𝕜:=ℂ),comp_self hS,comp_orth hS h _ (comp_mem hS m _)]
  · rw [ite_eq_left rfl]
    rw [← sub_eq_zero,← map_sub,← inner_self_eq_zero (𝕜:=ℂ),comp_self hS,inner_sub_right,comp_self hS,sub_self]
  · rw [ite_eq_right h.ne',comp_high hS h (comp_mem hS n u)]

namespace Tower
variable (T : Tower S A N b)
include T

theorem total (u : E) : ∑ n ∈ range (N+1), comp S n u = u := by
  rw [comp_sum,Submodule.starProjection_eq_self_iff,T.full]
  exact Submodule.mem_top

theorem norm_sq (u : E) : ‖u‖^2 = ∑ n ∈ range (N+1), ‖comp S n u‖^2 := by
  have h := comp_pythagoras T.mono (range (N+1)) id Function.injective_id.injOn fun _ => u
  simp only [id_eq,T.total] at h
  exact h

end Tower

/-- Multiplication of the components by weights. -/
def modulate (S : ℕ → Submodule ℂ E) (N : ℕ) (c : ℕ → ℝ) : E →ₗ[ℂ] E := ∑ n ∈ range (N+1), (c n:ℂ)•comp S n

theorem modulate_apply (c : ℕ → ℝ) (u : E) : modulate S N c u = ∑ n ∈ range (N+1), comp S n ((c n:ℂ)•u) := by
  simp only [modulate,LinearMap.sum_apply,LinearMap.smul_apply,map_smul]

theorem Tower.modulate_size (T : Tower S A N b) (c : Y → ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m) (hc : ∀ n, ∑ y, c y n^2 ≤ m^2) (u : E) : tot (fun y => modulate S N (c y) u) ≤ m*‖u‖ := by
  refine tot_le _ (by positivity) ?_
  have e (y : Y) : ‖modulate S N (c y) u‖^2 = ∑ n ∈ range (N+1), ‖comp S n ((c y n:ℂ)•u)‖^2 := by
    rw [modulate_apply]
    exact comp_pythagoras T.mono _ id Function.injective_id.injOn _
  simp only [e]
  rw [sum_comm,mul_pow,T.norm_sq u,mul_sum]
  refine sum_le_sum fun n _ => ?_
  simp only [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (sq_nonneg _)

theorem modulate_comp (hS : Monotone S) (c : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) (u : E) : modulate S N c (comp S n u) = (c n:ℂ)•comp S n u := by
  rw [modulate_apply,sum_eq_single n]
  · rw [map_smul,comp_comp hS,ite_eq_left rfl]
  · intro m _ hm
    rw [map_smul,comp_comp hS,ite_eq_right hm,smul_zero]
  · exact fun h => (h (mem_range.mpr (by omega))).elim

namespace Tower
variable (T : Tower S A N b)
include T

theorem beyond {n : ℕ} (hn : N < n) (u : E) : comp S n u = 0 :=
  comp_high T.mono hn (by rw [T.full]; exact Submodule.mem_top)

/-- The part of the generator that raises the step. -/
theorem raise (n : ℕ) (u : E) : ‖comp S (n+1) (A (comp S n u))‖ ≤ b*‖comp S n u‖ := by
  have h := comp_mem T.mono n u
  rw [comp_succ,Submodule.starProjection_eq_self_iff.mpr (T.step n _ h)]
  exact T.bound n _ h

/-- The generator lowers the step by at most one. -/
theorem low {m n : ℕ} (h : m+1 < n) (u : E) : comp S m (A (comp S n u)) = 0 := by
  rw [← inner_self_eq_zero (𝕜:=ℂ),comp_self T.mono,← neg_eq_zero,← T.skew]
  exact comp_orth T.mono h _ (T.step m _ (comp_mem T.mono m _))

/-- The part of the generator that lowers the step. -/
theorem lower (n : ℕ) (u : E) : ‖comp S n (A (comp S (n+1) u))‖ ≤ b*‖comp S (n+1) u‖ := by
  let x := comp S n (A (comp S (n+1) u))
  have h₁ : ⟪x,x⟫_ℂ = -⟪comp S (n+1) (A x),comp S (n+1) u⟫_ℂ := by
    have e₁ : ⟪x,x⟫_ℂ = ⟪x,A (comp S (n+1) u)⟫_ℂ := comp_self T.mono n _ _
    have e₂ : ⟪comp S (n+1) (A x),comp S (n+1) u⟫_ℂ = ⟪A x,comp S (n+1) u⟫_ℂ := by
      have h₁ := comp_self T.mono (n+1) u (A x)
      rw [← inner_conj_symm,h₁,inner_conj_symm]
    rw [e₁,e₂,T.skew,neg_neg]
  have h₂ : ‖x‖*‖x‖ ≤ (b*‖comp S (n+1) u‖)*‖x‖ := by
    have h₃ : ‖⟪x,x⟫_ℂ‖ = ‖x‖*‖x‖ := by rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm]
    have h₄ := T.raise n (A (comp S (n+1) u))
    rw [← h₃,h₁,norm_neg]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)).trans_eq ?_)
    ring
  rcases (norm_nonneg x).eq_or_lt with h₀ | h₀
  · change ‖x‖ ≤ _
    rw [← h₀]
    exact mul_nonneg T.nonneg (norm_nonneg _)
  · exact le_of_mul_le_mul_right h₂ h₀

/-- The generator applied to one component. -/
theorem three (c : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) (u : E) : (c n:ℂ)•A (comp S n u)-modulate S N c (A (comp S n u)) =
    comp S (n+1) (((c n-c (n+1):ℝ):ℂ)•A (comp S n u))+(if n = 0 then 0 else comp S (n-1) (((c n-c (n-1):ℝ):ℂ)•A (comp S n u))) := by
  let x := A (comp S n u)
  have hx : x ∈ S (n+1) := T.step n _ (comp_mem T.mono n u)
  have h₁ : (c n:ℂ)•x-modulate S N c x = ∑ m ∈ range (N+1), ((c n-c m:ℝ):ℂ)•comp S m x := by
    conv_lhs => rw [← T.total x]
    simp only [modulate_apply,map_sum,smul_sum,map_smul,comp_comp T.mono,Complex.ofReal_sub,sub_smul,sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun m hm => ?_
    simp [hm]
  have h₂ : ∑ m ∈ range (N+1), ((c n-c m:ℝ):ℂ)•comp S m x = ∑ m ∈ range (n+2), ((c n-c m:ℝ):ℂ)•comp S m x := by
    rcases le_total (N+1) (n+2) with h | h
    · refine sum_subset (range_mono h) fun m _ hm => ?_
      rw [T.beyond (by simpa using hm),smul_zero]
    · refine (sum_subset (range_mono h) fun m _ hm => ?_).symm
      rw [comp_high T.mono (Nat.lt_of_succ_le (not_lt.mp fun h => hm (mem_range.mpr h))) hx,smul_zero]
  change (c n:ℂ)•x-modulate S N c x = comp S (n+1) (((c n-c (n+1):ℝ):ℂ)•x)+(if n = 0 then 0 else comp S (n-1) (((c n-c (n-1):ℝ):ℂ)•x))
  rw [h₁,h₂,sum_range_succ,sum_range_succ,sub_self,Complex.ofReal_zero,zero_smul,add_zero,map_smul,add_comm]
  congr 1
  cases n with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k),sum_range_succ,sum_eq_zero fun m hm => ?_,zero_add,map_smul]
    · rfl
    · have h₃ : comp S m x = 0 := T.low (by have := mem_range.mp hm; omega) u
      rw [h₃,smul_zero]

/-- Slowly varying weights almost commute with the generator. -/
theorem commutator (c : Y → ℕ → ℝ) {k : ℝ} (hk : 0 ≤ k) (hc : ∀ n, ∑ y, (c y (n+1)-c y n)^2 ≤ k^2) (u : E) :
    tot (fun y => A (modulate S N (c y) u)-modulate S N (c y) (A u)) ≤ 2*b*k*‖u‖ := by
  have hb := T.nonneg
  let up (y : Y) : E := ∑ n ∈ range (N+1), comp S (n+1) (((c y n-c y (n+1):ℝ):ℂ)•A (comp S n u))
  let down (y : Y) : E := ∑ n ∈ range N, comp S n (((c y (n+1)-c y n:ℝ):ℂ)•A (comp S (n+1) u))
  have e (y : Y) : A (modulate S N (c y) u)-modulate S N (c y) (A u) = up y+down y := by
    have h₁ : A (modulate S N (c y) u) = ∑ n ∈ range (N+1), (c y n:ℂ)•A (comp S n u) := by
      simp only [modulate_apply,map_sum,map_smul]
    have h₂ : modulate S N (c y) (A u) = ∑ n ∈ range (N+1), modulate S N (c y) (A (comp S n u)) := by
      conv_lhs => rw [← T.total u,map_sum,map_sum]
    rw [h₁,h₂,← sum_sub_distrib,sum_congr rfl fun n hn => T.three (c y) (Nat.lt_succ_iff.mp (mem_range.mp hn)) u,sum_add_distrib]
    congr 1
    rw [sum_range_succ',ite_eq_left rfl,add_zero]
    exact sum_congr rfl fun n _ => ite_eq_right (Nat.succ_ne_zero n)
  have parts {J : Finset ℕ} (g : ℕ → ℕ) (hg : Function.Injective g) (a : Y → ℕ → ℝ) (ha : ∀ n, ∑ y, a y n^2 ≤ k^2) (v : ℕ → E) (hv : ∑ n ∈ J, ‖comp S (g n) (v n)‖^2 ≤ (b*‖u‖)^2) :
      tot (fun y => ∑ n ∈ J, comp S (g n) (((a y n:ℝ):ℂ)•v n)) ≤ k*(b*‖u‖) := by
    refine tot_le _ (by positivity) ?_
    simp only [comp_pythagoras T.mono J g hg.injOn]
    rw [sum_comm,mul_pow]
    refine (sum_le_sum fun n _ => ?_).trans ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg k)))
    simp only [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha n) (sq_nonneg _)
  have h₁ : tot up ≤ k*(b*‖u‖) := by
    refine parts (· + 1) (add_left_injective 1) (fun y n => c y n-c y (n+1)) (fun n => ?_) (fun n => A (comp S n u)) ?_
    · refine (sum_le_sum fun y _ => ?_).trans (hc n)
      rw [← neg_sub,neg_sq]
    · rw [mul_pow,T.norm_sq u,mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.raise n u) 2
  have h₂ : tot down ≤ k*(b*‖u‖) := by
    refine parts id Function.injective_id (fun y n => c y (n+1)-c y n) hc (fun n => A (comp S (n+1) u)) ?_
    rw [mul_pow,T.norm_sq u,mul_sum,sum_range_succ']
    refine (sum_le_sum fun n _ => ?_).trans (le_add_of_nonneg_right (by positivity))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.lower n u) 2
  calc _ = tot (fun y => up y+down y) := by simp only [e]
    _ ≤ _ := (tot_add _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Sources near their positions are multiplied by the weights at these positions, up to a small error. -/
theorem sources (c : Y → ℕ → ℝ) {k : ℝ} (hk : 0 ≤ k) (hc : ∀ n, ∑ y, (c y (n+1)-c y n)^2 ≤ k^2) (v : ℕ → E) (hv : ∀ n, v n ∈ S n) {C θ Θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hd : ∀ n m, m ≤ n → ‖(S (n-m)).starProjection (v n)‖ ≤ C*θ^m) (hΘ : ∀ K : ℕ, ∑ m ∈ range K, (m:ℝ)*θ^m ≤ Θ) {B : Finset ℕ} (hB : B ⊆ range (N+1)) :
    tot (fun y => ∑ n ∈ B, (c y n:ℂ)•v n-modulate S N (c y) (∑ n ∈ B, v n)) ≤ k*(C*Θ)*√(B.card:ℝ) := by
  have hdiff (l m : ℕ) : tot (fun y => c y (l+m)-c y l) ≤ m*k := by
    induction m with
    | zero => simp [tot]
    | succ m ih =>
      have h₁ : tot (fun y => c y (l+m+1)-c y (l+m)) ≤ k := tot_le _ hk (by simpa only [Real.norm_eq_abs,sq_abs] using hc (l+m))
      have h₂ := tot_add (fun y => c y (l+m)-c y l) (fun y => c y (l+m+1)-c y (l+m))
      calc _ = tot (fun y => (c y (l+m)-c y l)+(c y (l+m+1)-c y (l+m))) := by
            congr 1
            funext y
            rw [← add_assoc l m 1]
            ring
        _ ≤ _ := h₂.trans ((add_le_add ih h₁).trans_eq (by push_cast; ring))
  let F (m : ℕ) (y : Y) : E := ∑ n ∈ B.filter (m ≤ ·), comp S (n-m) (((c y n-c y (n-m):ℝ):ℂ)•v n)
  have e (y : Y) : ∑ n ∈ B, (c y n:ℂ)•v n-modulate S N (c y) (∑ n ∈ B, v n) = ∑ m ∈ range (N+1), F m y := by
    simp only [F]
    rw [map_sum,← sum_sub_distrib]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (hB hn))
    have h₁ : (c y n:ℂ)•v n-modulate S N (c y) (v n) = ∑ l ∈ range (N+1), ((c y n-c y l:ℝ):ℂ)•comp S l (v n) := by
      conv_lhs => enter [1]; rw [← T.total (v n)]
      simp only [modulate_apply,smul_sum,map_smul,Complex.ofReal_sub,sub_smul,sum_sub_distrib]
    rw [h₁,← sum_subset (range_mono (Nat.succ_le_succ hn')) fun l _ hl => by
      rw [comp_high T.mono (Nat.lt_of_succ_le (not_lt.mp fun h => hl (mem_range.mpr h))) (hv n),smul_zero],
      ← sum_subset (range_mono (Nat.succ_le_succ hn')) fun m _ hm => ite_eq_right fun h => hm (mem_range.mpr (Nat.lt_succ_of_le h)),
      ← sum_range_reflect]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [ite_eq_left hm',map_smul,show n+1-1-m = n-m by omega]
  have hF (m : ℕ) : tot (F m) ≤ (m*θ^m)*(k*C*√(B.card:ℝ)) := by
    refine tot_le _ (by positivity) ?_
    have hg : Set.InjOn (fun n => n-m) (B.filter (m ≤ ·) : Finset ℕ) := fun a ha b hb h => by
      have h₁ := (mem_filter.mp (mem_coe.mp ha)).2
      have h₂ := (mem_filter.mp (mem_coe.mp hb)).2
      simp only at h
      omega
    simp only [F,comp_pythagoras T.mono _ (fun n => n-m) hg]
    rw [sum_comm]
    have h₁ (n : ℕ) (hn : n ∈ B.filter (m ≤ ·)) : ∑ y, ‖comp S (n-m) (((c y n-c y (n-m):ℝ):ℂ)•v n)‖^2 ≤ (m*k)^2*(C*θ^m)^2 := by
      have hm := (mem_filter.mp hn).2
      simp only [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow (|_|),sq_abs]
      rw [← sum_mul]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) ((comp_norm _ T.mono _).trans (hd n m hm)) 2) (sq_nonneg _) (sq_nonneg _)
      have h₂ := pow_le_pow_left₀ (tot_nonneg _) (hdiff (n-m) m) 2
      rw [tot_sq,Nat.sub_add_cancel hm] at h₂
      simpa only [Real.norm_eq_abs,sq_abs] using h₂
    refine (sum_le_sum h₁).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have h₂ : ((B.filter (m ≤ ·)).card:ℝ) ≤ B.card := by exact_mod_cast card_filter_le _ _
    calc _ ≤ (B.card:ℝ)*((m*k)^2*(C*θ^m)^2) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = (m*θ^m)^2*(k^2*C^2*(B.card:ℝ)) := by ring
      _ = (m*θ^m)^2*(k^2*C^2*√(B.card:ℝ)^2) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = _ := by ring
  calc _ = tot (fun y => ∑ m ∈ range (N+1), F m y) := by simp only [e]
    _ ≤ ∑ m ∈ range (N+1), (m*θ^m)*(k*C*√(B.card:ℝ)) := (tot_sum _ _).trans (sum_le_sum fun m _ => hF m)
    _ ≤ Θ*(k*C*√(B.card:ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hΘ _) (by positivity)
    _ = _ := by ring

/-- A solution of a linear equation with a skew-adjoint generator grows at most linearly. -/
theorem growth {Z G : Y → ℝ → E} (hZ : ∀ y s, HasDerivAt (Z y) (A (Z y s)+G y s) s) (h₀ : ∀ y, Z y 0 = 0) {K t : ℝ} (ht : 0 ≤ t) (hG : ∀ s, 0 ≤ s → s ≤ t → tot (fun y => G y s) ≤ K) :
    tot (fun y => Z y t) ≤ K*t := by
  have hK : 0 ≤ K := (tot_nonneg _).trans (hG 0 le_rfl ht)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let g (s : ℝ) : ℝ := ∑ y, ‖Z y s‖^2
  let g' (s : ℝ) : ℝ := ∑ y, 2*(⟪Z y s,G y s⟫_ℂ).re
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    refine HasDerivAt.fun_sum fun y _ => ?_
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hZ y s).inner ℂ (hZ y s))
    have e₁ : (fun r => ‖Z y r‖^2) = Complex.reCLM ∘ fun r => ⟪Z y r,Z y r⟫_ℂ := by
      funext r
      exact (inner_self_eq_norm_sq (𝕜:=ℂ) (Z y r)).symm
    rw [e₁]
    convert h using 1
    have h₁ : (⟪Z y s,A (Z y s)⟫_ℂ).re+(⟪A (Z y s),Z y s⟫_ℂ).re = 0 := by
      rw [T.skew,Complex.neg_re,add_neg_cancel]
    have h₂ : (⟪G y s,Z y s⟫_ℂ).re = (⟪Z y s,G y s⟫_ℂ).re := by rw [← inner_conj_symm,Complex.conj_re]
    simp only [Complex.reCLM_apply,Complex.add_re,inner_add_left,inner_add_right,h₂]
    linarith
  have hb (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ t) : g' s ≤ 2*(K*√(g s)) := by
    have h₁ : g' s ≤ 2*∑ y, ‖Z y s‖*‖G y s‖ := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) two_pos.le
    have h₂ := Real.sum_mul_le_sqrt_mul_sqrt univ (fun y => ‖Z y s‖) (fun y => ‖G y s‖)
    have h₃ : √(∑ y, ‖G y s‖^2) ≤ K := hG s hs hs'
    have h₄ : √(g s)*√(∑ y, ‖G y s‖^2) ≤ √(g s)*K := mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)
    calc _ ≤ 2*∑ y, ‖Z y s‖*‖G y s‖ := h₁
      _ ≤ 2*(√(g s)*K) := by linarith [h₂.trans h₄]
      _ = _ := by ring
  have hg₀ (s : ℝ) : 0 ≤ g s := sum_nonneg fun _ _ => sq_nonneg _
  let f (s : ℝ) : ℝ := √(g s+ε^2)
  have hf (s : ℝ) : HasDerivAt f (g' s/(2*√(g s+ε^2))) s := ((hg s).add_const (ε^2)).sqrt (by have := hg₀ s; positivity)
  have h := (convex_Icc (0:ℝ) t).image_sub_le_mul_sub_of_deriv_le (f:=f) (C:=K) (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (fun s hs => by
    rw [interior_Icc] at hs
    rw [(hf s).deriv]
    have h₁ : 0 < √(g s+ε^2) := Real.sqrt_pos.mpr (by have := hg₀ s; positivity)
    rw [div_le_iff₀ (by positivity)]
    have h₂ : √(g s) ≤ √(g s+ε^2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have h₃ := mul_le_mul_of_nonneg_left h₂ hK
    linarith [hb s hs.1.le hs.2.le]) 0 ⟨le_rfl,ht⟩ t ⟨ht,le_rfl⟩ ht
  have h₁ : f 0 = ε := by simp [f,g,h₀,Real.sqrt_sq hε.le]
  have h₂ : tot (fun y => Z y t) ≤ f t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  rw [h₁,sub_zero] at h
  linarith

/-- The time integrals of weighted sources in terms of the integral of the sum without weights. -/
theorem compare (c : Y → ℕ → ℝ) {m k μ e t : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (ht : 0 ≤ t) (hc : ∀ n, ∑ y, c y n^2 ≤ m^2) (hc' : ∀ n, ∑ y, (c y (n+1)-c y n)^2 ≤ k^2) {J : E} {j : Y → E} {W : ℝ → E} {w : Y → ℝ → E}
    (hW : ∀ s, HasDerivAt W (A (W s)+J) s) (hw : ∀ y s, HasDerivAt (w y) (A (w y s)+j y) s) (hW₀ : W 0 = 0) (hw₀ : ∀ y, w y 0 = 0) (hμ : ∀ s, 0 ≤ s → s ≤ t → ‖W s‖ ≤ μ)
    (he : tot (fun y => j y-modulate S N (c y) J) ≤ e) : tot (fun y => w y t) ≤ m*μ+t*(2*b*k*μ+e) := by
  have hb := T.nonneg
  let M (y : Y) := modulate S N (c y)
  let Z (y : Y) (s : ℝ) := w y s-M y (W s)
  let G (y : Y) (s : ℝ) := (A (M y (W s))-M y (A (W s)))+(j y-M y J)
  have hZ (y : Y) (s : ℝ) : HasDerivAt (Z y) (A (Z y s)+G y s) s := by
    have h₁ : HasDerivAt (fun r => M y (W r)) (M y (A (W s)+J)) s := ((M y).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hW s)
    convert (hw y s).sub h₁ using 1
    simp only [Z,G,map_sub,map_add]
    abel
  have h := T.growth hZ (fun y => by simp only [Z,hw₀,hW₀,map_zero,sub_zero]) ht (K:=2*b*k*μ+e) fun s hs hs' => (tot_add _ _).trans (add_le_add ((T.commutator c hk hc' _).trans (mul_le_mul_of_nonneg_left (hμ s hs hs') (by positivity))) he)
  calc _ = tot (fun y => M y (W t)+Z y t) := by simp only [Z,add_sub_cancel]
    _ ≤ m*μ+(2*b*k*μ+e)*t := (tot_add _ _).trans (add_le_add ((T.modulate_size c hm hc _).trans (mul_le_mul_of_nonneg_left (hμ t ht le_rfl) hm)) h)
    _ = _ := by ring

end Tower
end Kpz.ThermalOrder
