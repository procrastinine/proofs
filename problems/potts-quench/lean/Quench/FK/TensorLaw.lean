module

public import Quench.FK.NeutralTensor

/-!
# Independent averaging at all marks in a centred tensor

Each coordinate may use a different set of sites. The averaging
commutes with the physical spin expectation on every finite graph
and with every boundary identification.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {I J C V E : Type*} [Fintype I] [Fintype J]

def sampleTensor (F : (I → C) → ℝ) (x : I → J → C) :=
  (∑ t : I → J, F (fun i => x i (t i))) / Fintype.card (I → J)

theorem sampleTensor_sub (F G : (I → C) → ℝ) (x : I → J → C) :
    sampleTensor (fun y => F y - G y) x = sampleTensor F x - sampleTensor G x := by
  simp only [sampleTensor,sum_sub_distrib,sub_div]

theorem sampleTensor_prod (f : I → C → ℝ) (x : I → J → C) :
    sampleTensor (fun y => ∏ i, f i (y i)) x =
      ∏ i, ((∑ t, f i (x i t)) / Fintype.card J) := by
  rw [sampleTensor,prod_div_distrib,prod_const,card_univ,
    Fintype.prod_sum (fun i : I => fun t : J => f i (x i t)),Fintype.card_fun,Nat.cast_pow]

theorem sampleTensor_positive [AddCommGroup C] {F : (I → C) → ℝ} (h : PositiveFourier F) :
    PositiveFourier (fun x : I → J → C => sampleTensor F x) := by
  let φ (t : I → J) : (I → J → C) →+ (I → C) :=
    { toFun x i := x i (t i), map_zero' := rfl, map_add' _ _ := rfl }
  exact PositiveFourier.average (F := fun t x => F (φ t x)) (fun t => h.pull (φ t))

theorem sampleTensor_neutral [AddCommGroup C] {F : (I → C) → ℝ} (h : NeutralTensor F)
    (c : C) (x : I → J → C) :
    sampleTensor F (fun i t => x i t + c) = sampleTensor F x := by
  exact congrArg (· / (Fintype.card (I → J):ℝ)) (sum_congr rfl fun t _ =>
    h c (fun i => x i (t i)))

variable [Fintype C] [DecidableEq C]

theorem sampleTensor_project (F : (I → C) → ℝ) (x : I → J → C) :
    sampleTensor (projectTensor F) x =
      ∑ y, F y * ∏ i, ((∑ t, contrast (x i t) (y i)) / Fintype.card J) := by
  simp only [sampleTensor,projectTensor]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,mul_div_assoc]
  exact congrArg (F y * ·) (sampleTensor_prod (fun i c => contrast c (y i)) x)

namespace Model
variable [Fintype V] [DecidableEq V] (P : Model V E) (r : Setoid V) (T : Finset E)

theorem spin_sampleTensor (F : (I → C) → ℝ) (v : I → J → V) :
    P.spinMean r T (fun s => sampleTensor F (fun i t => s (v i t))) =
      (∑ t : I → J, P.spinMean r T (fun s => F (fun i => s (v i (t i))))) /
        Fintype.card (I → J) := by
  simp only [sampleTensor,div_eq_inv_mul,spin_mean_mul,spin_mean_sum]

theorem spin_sample_symTensor (f : I → C → ℝ) (v : I → J → V) :
    P.spinMean r T (fun s => sampleTensor (symTensor f) (fun i t => s (v i t))) =
      P.spinMean r T (fun s => ∏ i, ((∑ t, f i (s (v i t))) / Fintype.card J)) := by
  have h := P.spin_sampleTensor r T (fun y => ∏ i, f i (y i)) v
  simp only [sampleTensor_prod] at h
  rw [spin_sampleTensor,h]
  exact congrArg (· / (Fintype.card (I → J):ℝ)) (sum_congr rfl fun t _ =>
    P.spin_mean_symTensor r T (fun i => v i (t i)) f)

end Model

theorem sampleTensor_square [Nonempty I] [Nonempty C] (F : (I → C) → ℝ) (x : I → J → C) :
    sampleTensor (projectTensor F) x ^ 2 ≤
      (∑ y, |F y|)^2 * ∑ i, ∑ c, |(∑ t, contrast (x i t) c) / Fintype.card J|^(2*Fintype.card I) := by
  let b (i : I) (c : C) := |(∑ t, contrast (x i t) c) / Fintype.card J|
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun p : I × C => b p.1 p.2) univ_nonempty
  have h : |sampleTensor (projectTensor F) x| ≤ (∑ y, |F y|) * b p.1 p.2 ^ Fintype.card I := by
    rw [sampleTensor_project,Finset.sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul,Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [prod_const,card_univ] using prod_le_prod₀
      (s := (univ : Finset I)) (f := fun i => b i (y i)) (g := fun _ => b p.1 p.2)
      (fun _ _ => abs_nonneg _) (fun i _ => hp (i,y i) (mem_univ _))
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,← pow_mul,mul_comm (Fintype.card I)] at h'
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (single_le_sum (s := univ) (f := fun c => b p.1 c^(2*Fintype.card I))
    (fun _ _ => by unfold b;positivity) (mem_univ p.2)).trans
      (single_le_sum (s := univ) (f := fun i => ∑ c, b i c^(2*Fintype.card I))
        (fun _ _ => sum_nonneg fun _ _ => by unfold b;positivity) (mem_univ p.1))

end Quench.FK
