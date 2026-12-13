module

public import Squeezing.MixedLaw

@[expose] public section

/-!
# Tensorization of variance for independent signs
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open ThermalQuench
namespace Signs

def reduce (p : ℝ) (i : Fin N) (f : Config N → ℝ) (b : Config N) :=
  bias p true * f (Function.update b i true) + bias p false * f (Function.update b i false)

def cost (f : Config N → ℝ) (i : Fin N) (b : Config N) := (f b - f (flip i b))^2

def Supported (s : Finset (Fin N)) (f : Config N → ℝ) :=
  ∀ b c : Config N, (∀ i ∈ s, b i = c i) → f b = f c

theorem supported {s : Finset (Fin N)} {i : Fin N} (p : ℝ) {f : Config N → ℝ}
    (h : Supported (insert i s) f) : Supported s (reduce p i f) := by
  intro b c he
  have ht (v : Bool) : f (Function.update b i v) = f (Function.update c i v) := by
    apply h
    intro j hj
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact he j ((Finset.mem_insert.mp hj).resolve_left e)
  rw [reduce,reduce,ht,ht]

theorem flip_site (i : Fin N) (b : Config N) : flip i b i = !(b i) := by simp [ChainOperators.flip]

theorem flip_update (i : Fin N) (b : Config N) :
    flip i b = Function.update b i (!(b i)) := by
  funext j
  by_cases h : j = i <;> simp [ChainOperators.flip,h]

theorem flip_law (p : ℝ) (i : Fin N) (b : Config N) :
    law p b * bias p (!(b i)) = law p (flip i b) * bias p (b i) := by
  have h : ∏ j ∈ Finset.univ.erase i, bias p (flip i b j) =
           ∏ j ∈ Finset.univ.erase i, bias p (b j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flip_update,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [law,law,←Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ←Finset.prod_erase_mul _ (fun j => bias p (flip i b j)) (Finset.mem_univ i),
    h,flip_site]
  ring

theorem weighted (p : ℝ) (i : Fin N) (f : Config N → ℝ) (b : Config N) :
    law p b * reduce p i f b =
      law p b * bias p (b i) * f b +
      law p (flip i b) * bias p (!(flip i b i)) * f (flip i b) := by
  rw [flip_site,Bool.not_not,←flip_law,flip_update,reduce]
  have hb : Function.update b i (b i) = b := Function.update_eq_self i b
  cases h : b i <;> rw [h] at hb <;> simp [hb] <;> ring

theorem invariant (p : ℝ) (i : Fin N) (f : Config N → ℝ) :
    average (law p) (reduce p i f) = average (law p) f := by
  unfold average
  simp only [weighted,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (flip i) (fun b => law p b * bias p (!(b i)) * f b),
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases h : b i <;> simp [bias,sgn] <;> ring

theorem decomposition (p : ℝ) (i : Fin N) (f : Config N → ℝ) (b : Config N) :
    reduce p i (fun a => f a^2) b = (reduce p i f b)^2 +
      (bias p true*bias p false)*cost f i b := by
  have hb : Function.update b i (b i) = b := Function.update_eq_self i b
  rw [cost,flip_update,reduce,reduce]
  cases h : b i <;> rw [h] at hb <;> simp [hb,bias,sgn] <;> ring

theorem prob (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ bias p true * bias p false ∧
    bias p true * bias p false ≤ 1 := by
  simp [bias,sgn]
  constructor <;> nlinarith

theorem contract (h0 : 0 ≤ p) (h1 : p ≤ 1) (i j : Fin N) (h : j ≠ i) (f : Config N → ℝ) :
    average (law p) (cost (reduce p i f) j) ≤ average (law p) (cost f j) := by
  let g := fun b => f b - f (flip j b)
  have hc (b : Config N) (v : Bool) :
      flip j (Function.update b i v) = Function.update (flip j b) i v := by
    funext k
    by_cases e : k = i
    · subst k
      simp [ChainOperators.flip,h.symm]
    simp [ChainOperators.flip,Function.update_of_ne e]
  have hs (b : Config N) : reduce p i g b = reduce p i f b - reduce p i f (flip j b) := by
    simp only [reduce,g,hc]
    ring
  rw [←invariant p i (cost f j)]
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (law_nonnegative h0 h1 b)
  change (reduce p i f b - reduce p i f (flip j b))^2 ≤ reduce p i (fun a => g a^2) b
  rw [←hs,decomposition]
  exact le_add_of_nonneg_right (mul_nonneg (prob h0 h1).1 (sq_nonneg _))


theorem bounded (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : Finset (Fin N)}
    {f : Config N → ℝ} (h : Supported s f) :
    average (law p) (fun b => f b^2) - average (law p) f ^2 ≤
    ∑ i ∈ s, average (law p) (cost f i) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let c := f (fun _ => true)
    have e : f = fun _ => c := funext fun b => h b _ (by simp)
    rw [e,average_const (law_total N p),average_const (law_total N p)]
    simp
  | @insert i s hi ih =>
    have hv := ih (supported p h)
    have hd : average (law p) (fun b => f b^2) =
        average (law p) (fun b => (reduce p i f b)^2) +
        (bias p true*bias p false)*average (law p) (cost f i) := by
      rw [←invariant p i (fun b => f b^2)]
      rw [funext (decomposition p i f),average_add,average_scale]
    have ht : ∑ j ∈ s, average (law p) (cost (reduce p i f) j) ≤
        ∑ j ∈ s, average (law p) (cost f j) :=
      Finset.sum_le_sum fun j hj => contract h0 h1 i j (by rintro rfl;exact hi hj) f
    have hz : 0 ≤ average (law p) (cost f i) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (law_nonnegative h0 h1 b) (sq_nonneg _)
    rw [invariant] at hv
    rw [hd,Finset.sum_insert hi]
    linarith [mul_le_mul_of_nonneg_right (prob h0 h1).2 hz]

theorem variance (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Config N → ℝ) :
    average (law p) (fun b => f b^2) - average (law p) f ^2 ≤
      ∑ i, average (law p) (cost f i) := by
  exact bounded h0 h1 fun b c h => congrArg f (funext fun i => h i (Finset.mem_univ _))

end Signs

end Squeezing.DiffuseSpin
