module

public import Quench.Protocol.StepDrive

/-!
# Exact comparison on common refinements

Subdividing a constant interval preserves the propagator by the
group law. A mesh with a number of intervals divisible by two
coarser counts therefore compares their exact terminal vectors.
The integrated perturbation on this common mesh is the distance
between the original step functions.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped Interval

variable {E κ : Type*} {T R V : ℝ} {N M L K J i j : ℕ} {s : ℝ}

theorem node_strict (hT : 0 < T) (N : ℕ) : StrictMono (node T N) :=
  fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) (width_pos hT N)

theorem factor_pos (h : K+1 = (N+1)*L) : 0 < L := by
  by_contra! h'
  have : L = 0 := by omega
  rw [this,mul_zero] at h
  omega

theorem fine_width (T : ℝ) (h : K+1 = (N+1)*L) : node T K L = width T N := by
  have he : (K:ℝ)+1 = ((N:ℝ)+1)*L := by exact_mod_cast h
  have hl := factor_pos h
  rw [node,width,width,he]
  field

theorem fine_node (T : ℝ) (h : K+1 = (N+1)*L) (i : ℕ) :
    node T K (i*L) = node T N i := by
  have he := fine_width T h
  rw [node] at he
  rw [node,Nat.cast_mul,mul_assoc,he]
  rfl

theorem fine_interval (hT : 0 < T) (h : K+1 = (N+1)*L) (hi : i ≤ N) (hj : j < L) :
    i*L+j ≤ K ∧ Ico (node T K (i*L+j)) (node T K (i*L+j+1)) ⊆
      Ico (node T N i) (node T N (i+1)) := by
  have hu : i*L+j < (i+1)*L := by rw [Nat.succ_mul]; omega
  have he := Nat.mul_le_mul_right L (Nat.succ_le_succ hi)
  refine ⟨Nat.le_of_lt_succ ((hu.trans_le he).trans_eq h.symm),?_⟩
  rw [← fine_node T h i,← fine_node T h (i+1)]
  exact Ico_subset_Ico (node_mono hT K (Nat.le_add_right _ _)) (node_mono hT K hu)

theorem fine_sample (hT : 0 < T) (h : K+1 = (N+1)*L) (hi : i ≤ N) (hj : j < L)
    (f : ℝ → E) : sampled T N f (node T K (i*L+j)) = f (node T N i) :=
  sampled_on_interval hT (Nat.lt_succ_of_le hi) ((fine_interval hT h hi hj).2
    ⟨le_rfl,node_strict hT K (Nat.lt_succ_self _)⟩)

theorem sampled_refine (hT : 0 < T) (h : K+1 = (N+1)*L) (f : ℝ → E)
    (hs : s ∈ Ico 0 T) : sampled T K (sampled T N f) s = sampled T N f s := by
  let q := ⌊s/width T K⌋₊
  have hc : s ∈ Ico (node T K q) (node T K (q+1)) := floor_nodes hT K hs.1
  have hq : q < K+1 := (node_strict hT K).lt_iff_lt.mp
    (hc.1.trans_lt (hs.2.trans_eq (node_last _ _).symm))
  have hi := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (factor_pos h)).mpr (hq.trans_eq h))
  have hj := Nat.mod_lt q (factor_pos h)
  have he : q/L*L + q%L = q := by rw [Nat.mul_comm,Nat.div_add_mod]
  have hb := (fine_interval hT h hi hj).2
  have hh := fine_sample hT h hi hj f
  rw [he] at hb hh
  rw [sampled_on_interval hT hq hc,hh,sampled_on_interval hT (Nat.lt_succ_of_le hi) (hb hc)]

theorem integrated_refine [Fintype κ] (hT : 0 < T)
    (h₁ : K+1 = (N+1)*L) (h₂ : K+1 = (M+1)*J)
    {f g : ℝ → κ → ℝ} (hf : f ∈ drives (κ → ℝ) T R V) (hg : g ∈ drives (κ → ℝ) T R V)
    (a : κ → ℝ) :
    integratedChange (meshControls T K a (sampled T N f))
      (meshControls T K a (sampled T M g)) (meshTimes T K) (K+1) =
        driveDistance T (sampled T N f) (sampled T M g) := by
  rw [integrated_mesh hT (sampled_admissible hf hT _) (sampled_admissible hg hT _),
    driveDistance,driveDistance,intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le,← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun t ht => by
    rw [sampled_refine hT h₁ _ ht,sampled_refine hT h₂ _ ht]

section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype I] [Fintype κ] {X : κ → H →ₗ[ℂ] H}
    (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric) (a : κ → ℝ) (f : ℝ → κ → ℝ)
    (v : Columns I H)

theorem train_fine_block (hT : 0 < T) (h : K+1 = (N+1)*L) (hi : i ≤ N) (hj : j ≤ L) :
    train ρ hX (meshControls T K a (sampled T N f)) (meshTimes T K) v (i*L+j) =
      pulse ρ (field_symmetric hX (f (node T N i))) (node T K j)
        (train ρ hX (meshControls T K a (sampled T N f)) (meshTimes T K) v (i*L)) := by
  induction j with
  | zero => rw [node_zero,pulse_zero,Nat.add_zero]
  | succ j ih =>
    have hj' : j < L := hj
    have hc := (meshControls_step T a (sampled T N f) (fine_interval hT h hi hj').1).trans
      (fine_sample hT h hi hj' f)
    rw [← Nat.add_assoc,train,pulse_congr (field_symmetric hX _) (field_symmetric hX _)
      (congrArg (field X) hc),ih hj'.le,node_add T K j 1,add_comm (node T K j),pulse_add]
    simp [node,meshTimes]

theorem train_refine (hT : 0 < T) (h : K+1 = (N+1)*L) :
    train ρ hX (meshControls T K a (sampled T N f)) (meshTimes T K) v (K+1) =
      train ρ hX (meshControls T N a f) (meshTimes T N) v (N+1) := by
  have he (i) (hi : i ≤ N+1) :
      train ρ hX (meshControls T K a (sampled T N f)) (meshTimes T K) v (i*L) =
        train ρ hX (meshControls T N a f) (meshTimes T N) v i := by
    induction i with
    | zero => rw [Nat.zero_mul]; rfl
    | succ i ih =>
      have hi' : i ≤ N := Nat.le_of_succ_le_succ hi
      rw [Nat.succ_mul,train_fine_block ρ hX a f v hT h hi' le_rfl,fine_width T h,
        ih (by omega),train,pulse_congr (field_symmetric hX _) (field_symmetric hX _)
          (congrArg (field X) (meshControls_step T a f hi'))]
      rfl
  simpa only [← h] using he (N+1) le_rfl

end

end Quench.Protocol
end
