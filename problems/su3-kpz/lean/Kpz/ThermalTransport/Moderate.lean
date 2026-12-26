import Kpz.ThermalTransport.CurrentVariance
import Kpz.ThermalCells.Fourier

/-!
# First spatial moments of correlations of local vectors

Correlations of local vectors in an equilibrium state decay fast in the distance at every fixed time.
Here we consider pairs of vectors for which the first spatial moment grows at most as the square of
the time (`Equilibrium.Moderate`). This property is preserved by sums, by multiples, by translations
and by grouping the sites into cells. When it holds for a current, the variance of the integrated
current is a Lipschitz function of the momentum, with a constant that is polynomial in the time.
-/

noncomputable section

open Finset Filter
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport.Equilibrium
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : Equilibrium H)

/-- The first spatial moment of the time correlation of `a` and `b` grows at most as the square of the
time. -/
def Moderate (a b : H) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
  Summable (fun x : ℤ => (1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s b)⟫_ℂ‖) ∧
    ∑' x : ℤ, (1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s b)⟫_ℂ‖ ≤ C*(1+s)^2

variable {E} {a b c : H}

lemma Moderate.tempered (h : E.Moderate a a) : ∃ C : ℝ, 0 ≤ C ∧ E.Tempered a C 2 := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := h s hs
  have hle (x : ℤ) : |(x:ℝ)| *‖⟪a,E.T x (E.U s a)⟫_ℂ‖ ≤ (1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s a)⟫_ℂ‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h₃ := Summable.of_nonneg_of_le (fun x => by positivity) hle h₁
  exact ⟨h₃,(h₃.tsum_le_tsum hle h₁).trans h₂⟩

lemma moderate_zero_left (b : H) : E.Moderate 0 b := ⟨0,le_rfl,fun s _ => by simp⟩

lemma moderate_zero_right (a : H) : E.Moderate a 0 := ⟨0,le_rfl,fun s _ => by simp⟩

/-- A correlation that is bounded by the sum of two others. -/
private lemma of_add {a' b' a'' b'' : H} (h₁ : E.Moderate a b) (h₂ : E.Moderate a' b')
    (h : ∀ s x, ‖⟪a'',E.T x (E.U s b'')⟫_ℂ‖ ≤
      ‖⟪a,E.T x (E.U s b)⟫_ℂ‖ + ‖⟪a',E.T x (E.U s b')⟫_ℂ‖) : E.Moderate a'' b'' := by
  obtain ⟨C,hC,h₁⟩ := h₁
  obtain ⟨D,hD,h₂⟩ := h₂
  refine ⟨C+D,by positivity,fun s hs => ?_⟩
  obtain ⟨h₃,h₄⟩ := h₁ s hs
  obtain ⟨h₅,h₆⟩ := h₂ s hs
  have hle (x : ℤ) : (1+|(x:ℝ)|)*‖⟪a'',E.T x (E.U s b'')⟫_ℂ‖ ≤
      (1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s b)⟫_ℂ‖ + (1+|(x:ℝ)|)*‖⟪a',E.T x (E.U s b')⟫_ℂ‖ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h s x) (by positivity)
  have h₇ := Summable.of_nonneg_of_le (fun x => by positivity) hle (h₃.add h₅)
  refine ⟨h₇,(h₇.tsum_le_tsum hle (h₃.add h₅)).trans ?_⟩
  rw [h₃.tsum_add h₅,add_mul]
  exact add_le_add h₄ h₆

lemma Moderate.add_left (h₁ : E.Moderate a c) (h₂ : E.Moderate b c) : E.Moderate (a+b) c :=
  of_add h₁ h₂ fun s x => by rw [inner_add_left]; exact norm_add_le _ _

lemma Moderate.add_right (h₁ : E.Moderate c a) (h₂ : E.Moderate c b) : E.Moderate c (a+b) :=
  of_add h₁ h₂ fun s x => by rw [map_add,map_add,inner_add_right]; exact norm_add_le _ _

lemma Moderate.smul_left (z : ℂ) (h : E.Moderate a b) : E.Moderate (z • a) b := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖z‖*C,by positivity,fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := h s hs
  have he (x : ℤ) : (1+|(x:ℝ)|)*‖⟪z • a,E.T x (E.U s b)⟫_ℂ‖ =
      ‖z‖*((1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s b)⟫_ℂ‖) := by
    rw [inner_smul_left,norm_mul,RCLike.norm_conj]; ring
  simp only [he]
  refine ⟨h₁.mul_left _,?_⟩
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)

lemma Moderate.smul_right (z : ℂ) (h : E.Moderate a b) : E.Moderate a (z • b) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖z‖*C,by positivity,fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := h s hs
  have he (x : ℤ) : (1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s (z • b))⟫_ℂ‖ =
      ‖z‖*((1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s b)⟫_ℂ‖) := by
    rw [map_smul,map_smul,inner_smul_right,norm_mul]; ring
  simp only [he]
  refine ⟨h₁.mul_left _,?_⟩
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)

lemma Moderate.sum_left {ι : Type*} (s : Finset ι) {f : ι → H} (h : ∀ i ∈ s, E.Moderate (f i) b) :
    E.Moderate (∑ i ∈ s, f i) b :=
  Finset.sum_induction f (E.Moderate · b) (fun _ _ => Moderate.add_left) (moderate_zero_left b) h

lemma Moderate.sum_right {ι : Type*} (s : Finset ι) {f : ι → H} (h : ∀ i ∈ s, E.Moderate a (f i)) :
    E.Moderate a (∑ i ∈ s, f i) :=
  Finset.sum_induction f (E.Moderate a ·) (fun _ _ => Moderate.add_right) (moderate_zero_right a) h

/-- A correlation that is a translate of another one. -/
private lemma of_shift {a' b' : H} (y : ℤ) (h : E.Moderate a b)
    (he : ∀ s x, ⟪a',E.T x (E.U s b')⟫_ℂ = ⟪a,E.T (x+y) (E.U s b)⟫_ℂ) : E.Moderate a' b' := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(1+|(y:ℝ)|)*C,by positivity,fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := h s hs
  have h₃ := ((Equiv.addRight y).summable_iff).mpr h₁
  have h₄ := (Equiv.addRight y).tsum_eq fun x : ℤ => (1+|(x:ℝ)|)*‖⟪a,E.T x (E.U s b)⟫_ℂ‖
  simp only [Function.comp_def,Equiv.coe_addRight] at h₃ h₄
  have hle (x : ℤ) : (1+|(x:ℝ)|)*‖⟪a',E.T x (E.U s b')⟫_ℂ‖ ≤
      (1+|(y:ℝ)|)*((1+|((x+y:ℤ):ℝ)|)*‖⟪a,E.T (x+y) (E.U s b)⟫_ℂ‖) := by
    rw [he,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h₅ : |(x:ℝ)| ≤ |((x+y:ℤ):ℝ)| + |(y:ℝ)| := by
      calc _ = |((x+y:ℤ):ℝ) - y| := by push_cast; congr 1; ring
        _ ≤ _ := abs_sub _ _
    nlinarith [abs_nonneg ((x+y:ℤ):ℝ),abs_nonneg (y:ℝ)]
  have h₅ := Summable.of_nonneg_of_le (fun x => by positivity) hle (h₃.mul_left _)
  refine ⟨h₅,(h₅.tsum_le_tsum hle (h₃.mul_left _)).trans ?_⟩
  rw [tsum_mul_left,h₄,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

lemma Moderate.shift_left (y : ℤ) (h : E.Moderate a b) : E.Moderate (E.T y a) b :=
  of_shift (-y) h fun s x => by rw [E.inner_T,E.add,add_comm]

lemma Moderate.shift_right (y : ℤ) (h : E.Moderate a b) : E.Moderate a (E.T y b) :=
  of_shift y h fun s x => by rw [← E.commute,E.add]

open Offset

/-- Grouping the sites into cells preserves the growth of the first moment. -/
theorem Moderate.induced {m : ℕ} [NeZero m] {a b : Fibres m H}
    (h : ∀ i j, E.Moderate (a i) (b j)) : (E.induced m).Moderate a b := by
  choose C hC h using h
  refine ⟨(1+2*(m:ℝ))*∑ i, ∑ j, C i j,
    mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => hC i j),fun s hs => ?_⟩
  obtain ⟨f,hf⟩ : ∃ f : Fin m → Fin m × ℤ → ℝ, f = fun i p =>
    (1+|(p.2:ℝ)|)*‖⟪a i,E.T p.2 (E.U s (b p.1))⟫_ℂ‖ := ⟨_,rfl⟩
  have hf₀ (i : Fin m) (p : Fin m × ℤ) : 0 ≤ f i p := by rw [hf]; positivity
  have hs₁ (i : Fin m) : Summable (f i) := by
    refine (summable_prod_of_nonneg (hf₀ i)).mpr ⟨fun j => ?_,(hasSum_fintype _).summable⟩
    rw [hf]; exact (h i j s hs).1
  have hs₂ (i : Fin m) : ∑' p, f i p ≤ (∑ j, C i j)*(1+s)^2 := by
    rw [(hs₁ i).tsum_prod,tsum_fintype,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hf]; exact (h i j s hs).2
  have hs₃ : Summable fun x : ℤ => ∑ i, f i (travel i x) :=
    summable_sum fun i _ => (travel i).summable_iff.mpr (hs₁ i)
  have hle (x : ℤ) : (1+|(x:ℝ)|)*‖⟪a,(E.induced m).T x ((E.induced m).U s b)⟫_ℂ‖ ≤
      (1+2*(m:ℝ))*∑ i, f i (travel i x) := by
    rw [E.induced_pair]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hf]
    change _ ≤ (1+2*(m:ℝ))*((1+|((carry i x:ℤ):ℝ)|)*
      ‖⟪a i,E.T (carry i x) (E.U s (b (slot i x)))⟫_ℂ‖)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h₁ : (((slot i x).val:ℤ):ℝ) + m*(carry i x:ℤ) = i.val + x := by
      exact_mod_cast balance i x
    have h₂ : ((slot i x).val:ℝ) ≤ m := by exact_mod_cast (slot i x).isLt.le
    have h₃ : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
    have h₄ : |(x:ℝ)| ≤ m + m*|((carry i x:ℤ):ℝ)| := by
      have h₅ : (x:ℝ) = ((slot i x).val - i.val) + m*(carry i x:ℤ) := by push_cast at h₁; linarith
      rw [h₅]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul,Nat.abs_cast]))
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val,
        Nat.cast_nonneg (α := ℝ) (slot i x).val]
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [abs_nonneg ((carry i x:ℤ):ℝ),mul_nonneg hm (abs_nonneg ((carry i x:ℤ):ℝ))]
  have h₁ := Summable.of_nonneg_of_le (fun x => by positivity) hle (hs₃.mul_left _)
  refine ⟨h₁,(h₁.tsum_le_tsum hle (hs₃.mul_left _)).trans ?_⟩
  rw [tsum_mul_left,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₂ := Summable.tsum_finsetSum (s := (univ : Finset (Fin m)))
    (f := fun i (x : ℤ) => f i (travel i x)) fun i _ => (travel i).summable_iff.mpr (hs₁ i)
  rw [h₂]
  exact Finset.sum_le_sum fun i _ => ((travel i).tsum_eq (f i)).trans_le (hs₂ i)

end Kpz.ThermalTransport.Equilibrium
