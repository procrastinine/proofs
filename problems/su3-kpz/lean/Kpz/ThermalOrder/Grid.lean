import Mathlib

/-!
# Interpolation of functions of three integers

A function of three integers is interpolated from its values on a grid. In one of the three variables the interpolation is constant on each interval of the grid, and in the other two it is linear. The
interpolation on a coarse grid is reproduced by the interpolation on a finer grid.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Finset

/-- The position of an integer in its interval of the grid, or zero for the piecewise constant interpolation. -/
def part (u : Bool) (ρ : ℕ) (x : ℤ) : ℝ := if u then 0 else ((x%ρ:ℤ):ℝ)/ρ

/-- The weight of the grid point `a` in the interpolation at `x`. -/
def node (u : Bool) (ρ : ℕ) (a x : ℤ) : ℝ := (if a = x/ρ then 1-part u ρ x else 0)+if a = x/ρ+1 then part u ρ x else 0

variable {u : Bool} {ρ σ : ℕ} {a x : ℤ}

theorem part_mem (hρ : 0 < ρ) (x : ℤ) : 0 ≤ part u ρ x ∧ part u ρ x ≤ 1 := by
  unfold part
  split
  · norm_num
  · have h₁ := Int.emod_nonneg x (by omega : (ρ:ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos x (by omega : 0 < (ρ:ℤ))
    have h₃ : (0:ℝ) ≤ ((x%ρ:ℤ):ℝ) := by exact_mod_cast h₁
    have h₄ : ((x%ρ:ℤ):ℝ) ≤ ρ := by exact_mod_cast h₂.le
    exact ⟨by positivity,div_le_one_of_le₀ h₄ (Nat.cast_nonneg ρ)⟩

theorem node_nonneg (hρ : 0 < ρ) (a x : ℤ) : 0 ≤ node u ρ a x := by
  have := part_mem (u:=u) hρ x
  unfold node
  split <;> split <;> linarith

/-- The two grid points next to an integer. -/
def ends (ρ : ℕ) (x : ℤ) : Finset ℤ := {x/ρ,x/ρ+1}

theorem node_mem (h : node u ρ a x ≠ 0) : a ∈ ends ρ x := by
  by_contra hc
  simp only [ends,mem_insert,mem_singleton,not_or] at hc
  exact h (by rw [node,ite_eq_right hc.1,ite_eq_right hc.2,add_zero])

theorem ends_close (hρ : 0 < ρ) (h : a ∈ ends ρ x) : |ρ*a-x| ≤ ρ := by
  have h₁ := Int.emod_nonneg x (by omega : (ρ:ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos x (by omega : 0 < (ρ:ℤ))
  have h₃ := Int.emod_add_mul_ediv x ρ
  simp only [ends,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le,mul_add]
    constructor <;> linarith

theorem sum_ends (g : ℤ → ℂ) (x : ℤ) : ∑ a ∈ ends ρ x, (node u ρ a x:ℂ)*g a = (1-part u ρ x)*g (x/ρ)+part u ρ x*g (x/ρ+1) := by
  rw [ends,sum_insert (by simp),sum_singleton,node,node,ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  push_cast
  ring

theorem node_sum (x : ℤ) : ∑ a ∈ ends ρ x, (node u ρ a x:ℂ) = 1 := by
  have h := sum_ends (u:=u) (ρ:=ρ) (fun _ => 1) x
  simp only [mul_one] at h
  rw [h]
  ring

/-- The value of the weight at a position in a closed interval of the grid. -/
theorem node_at (hρ : 0 < ρ) (e s : ℤ) (hs : 0 ≤ s) (hs' : s < ρ ∨ u = false ∧ s ≤ ρ) (a : ℤ) :
    node u ρ a (ρ*e+s) = (if a = e then 1-(if u then 0 else (s:ℝ)/ρ) else 0)+if a = e+1 then (if u then 0 else (s:ℝ)/ρ) else 0 := by
  have hρ' : (ρ:ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  by_cases h : s < ρ
  · have h₁ : (ρ*e+s)/ρ = e := by
      rw [Int.mul_add_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt hs h,add_zero]
    have h₂ : (ρ*e+s)%ρ = s := by rw [Int.mul_add_emod_self_left,Int.emod_eq_of_lt hs h]
    simp only [node,part,h₁,h₂]
  · obtain ⟨rfl,h₀⟩ : u = false ∧ s ≤ ρ := hs'.resolve_left h
    obtain rfl : s = ρ := by omega
    have h₁ : (ρ*e+ρ)/(ρ:ℤ) = e+1 := by
      rw [show (ρ:ℤ)*e+ρ = ρ*(e+1) by ring,Int.mul_ediv_cancel_left _ (by omega)]
    have h₂ : (ρ*e+ρ)%(ρ:ℤ) = 0 := by rw [show (ρ:ℤ)*e+ρ = ρ*(e+1) by ring,Int.mul_emod_right]
    simp only [node,part,h₁,h₂]
    simp [hρ']

/-- The weights on a coarse grid are reproduced by a finer grid. -/
theorem node_refine {k : ℕ} (hσ : 0 < σ) (hk : 0 < k) (hρ : ρ = σ*k) (a x : ℤ) : ∑ b ∈ ends σ x, (node u σ b x:ℂ)*node u ρ a (σ*b) = node u ρ a x := by
  have hρ₀ : 0 < ρ := hρ ▸ Nat.mul_pos hσ hk
  have hσ' : (σ:ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hρc : (ρ:ℤ) = σ*k := by exact_mod_cast hρ
  have hρr : (ρ:ℝ) = σ*k := by exact_mod_cast hρ
  let e := x/ρ
  let i := (x/σ)%k
  let r := x%σ
  have hi₀ : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have hi₁ : i < k := Int.emod_lt_of_pos _ (by omega)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < σ := Int.emod_lt_of_pos _ (by omega)
  have he : x/σ = k*e+i := by
    have h₁ : e = x/σ/k := by simp only [e]; rw [hρc,Int.ediv_ediv,ite_eq_right (by omega),sub_zero]
    rw [h₁]
    exact (Int.mul_ediv_add_emod _ _).symm
  have hx₁ : (σ:ℤ)*(x/σ) = ρ*e+σ*i := by rw [he,hρc]; ring
  have hx : x = ρ*e+(σ*i+r) := by
    have := Int.mul_ediv_add_emod x σ
    rw [hx₁] at this
    linarith
  have hx₂ : (σ:ℤ)*(x/σ+1) = ρ*e+(σ*i+σ) := by rw [mul_add,hx₁]; ring
  have hb : (σ:ℤ)*i+σ ≤ ρ := by
    rw [hρc]
    calc _ = (σ:ℤ)*(i+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hp : (0:ℤ) ≤ σ*i := mul_nonneg (by omega) hi₀
  rw [sum_ends,hx₁,hx₂]
  conv_rhs => rw [hx,node_at hρ₀ e (σ*i+r) (by omega) (.inl (by omega)) a]
  rw [node_at hρ₀ e (σ*i) hp (.inl (by omega)) a]
  cases u
  · rw [node_at hρ₀ e (σ*i+σ) (by omega) (.inr ⟨rfl,hb⟩) a]
    have hr : part false σ x = (r:ℝ)/σ := by simp [part,r]
    rw [hr,hρr]
    have hσc : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [Bool.false_eq_true,ite_false]
    split <;> split <;> push_cast <;> field_simp <;> ring
  · simp [part]

/-- The weights in three variables. The variable `t` has a piecewise constant interpolation. -/
def weights (t : Fin 3) (ρ : ℕ) (b p : Fin 3 → ℤ) : ℂ := ∏ s, (node (decide (s = t)) ρ (b s) (p s):ℂ)

/-- The grid points next to a triple. -/
def corners (ρ : ℕ) (p : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun s => ends ρ (p s)

/-- The interpolation of a function of three integers. -/
def interpolate (t : Fin 3) (ρ : ℕ) (K : (Fin 3 → ℤ) → ℂ) (p : Fin 3 → ℤ) : ℂ := ∑ b ∈ corners ρ p, weights t ρ b p*K fun s => ρ*b s

variable {t : Fin 3} {K : (Fin 3 → ℤ) → ℂ} {p b : Fin 3 → ℤ}

theorem weights_mem (h : weights t ρ b p ≠ 0) : b ∈ corners ρ p :=
  Fintype.mem_piFinset.mpr fun s => node_mem (u:=decide (s = t)) fun h₀ => h (prod_eq_zero (mem_univ s) (by rw [h₀,Complex.ofReal_zero]))

theorem corners_close (hρ : 0 < ρ) (h : b ∈ corners ρ p) (s : Fin 3) : |ρ*b s-p s| ≤ ρ := ends_close hρ (Fintype.mem_piFinset.mp h s)

theorem weights_sum (t : Fin 3) (ρ : ℕ) (p : Fin 3 → ℤ) : ∑ b ∈ corners ρ p, weights t ρ b p = 1 := by
  have h := Finset.prod_univ_sum (fun s => ends ρ (p s)) fun s a => (node (decide (s = t)) ρ a (p s):ℂ)
  rw [corners]
  unfold weights
  rw [← h]
  exact prod_eq_one fun s _ => node_sum _

theorem weights_norm (hρ : 0 < ρ) (t : Fin 3) (b p : Fin 3 → ℤ) : ‖weights t ρ b p‖ = ∏ s, node (decide (s = t)) ρ (b s) (p s) := by
  rw [weights,norm_prod]
  exact prod_congr rfl fun s _ => by rw [Complex.norm_real,Real.norm_of_nonneg (node_nonneg hρ _ _)]

theorem weights_total (hρ : 0 < ρ) (t : Fin 3) (p : Fin 3 → ℤ) : ∑ b ∈ corners ρ p, ‖weights t ρ b p‖ = 1 := by
  have h := weights_sum t ρ p
  have e (b : Fin 3 → ℤ) : weights t ρ b p = (‖weights t ρ b p‖:ℂ) := by
    rw [weights_norm hρ,weights]
    push_cast
    rfl
  rw [sum_congr rfl fun b _ => e b] at h
  exact_mod_cast h

/-- The interpolation as a sum over any set of grid points that contains the support. -/
theorem interpolate_eq (T : Finset (Fin 3 → ℤ)) (hT : ∀ b, (K fun s => ρ*b s) ≠ 0 → b ∈ T) (p : Fin 3 → ℤ) : ∑ b ∈ T, weights t ρ b p*K (fun s => ρ*b s) = interpolate t ρ K p := by
  classical
  have h₁ : ∑ b ∈ T, weights t ρ b p*K (fun s => ρ*b s) = ∑ b ∈ T ∩ corners ρ p, weights t ρ b p*K (fun s => ρ*b s) := by
    refine (sum_subset inter_subset_left fun b hb hc => ?_).symm
    by_contra h₀
    exact hc (mem_inter.mpr ⟨hb,weights_mem (left_ne_zero_of_mul h₀)⟩)
  rw [h₁]
  refine sum_subset inter_subset_right fun b hb hc => ?_
  by_contra h₀
  exact hc (mem_inter.mpr ⟨hT b (right_ne_zero_of_mul h₀),hb⟩)

/-- A finer grid reproduces the interpolation. -/
theorem interpolate_refine {k : ℕ} (hσ : 0 < σ) (hk : 0 < k) (hρ : ρ = σ*k) (p : Fin 3 → ℤ) : interpolate t σ (interpolate t ρ K) p = interpolate t ρ K p := by
  classical
  let T := corners ρ p ∪ (corners σ p).biUnion fun b => corners ρ fun s => σ*b s
  have hT (q : Fin 3 → ℤ) (hq : corners ρ q ⊆ T) : interpolate t ρ K q = ∑ a ∈ T, weights t ρ a q*K fun s => ρ*a s := by
    refine sum_subset hq fun a _ hc => ?_
    by_contra h₀
    exact hc (weights_mem (left_ne_zero_of_mul h₀))
  have h₁ (b : Fin 3 → ℤ) (hb : b ∈ corners σ p) : weights t σ b p*interpolate t ρ K (fun s => σ*b s) = ∑ a ∈ T, weights t σ b p*(weights t ρ a (fun s => σ*b s)*K fun s => ρ*a s) := by
    have h₂ : corners ρ (fun s => σ*b s) ⊆ T := fun a ha => mem_union_right _ (mem_biUnion.mpr ⟨b,hb,ha⟩)
    rw [hT _ h₂,mul_sum]
  rw [hT p subset_union_left]
  refine (sum_congr rfl h₁).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul]
  congr 1
  simp only [weights,← prod_mul_distrib]
  rw [corners,← Finset.prod_univ_sum (fun s => ends σ (p s)) fun s b => (node (decide (s = t)) σ b (p s):ℂ)*node (decide (s = t)) ρ (a s) (σ*b)]
  exact prod_congr rfl fun s _ => node_refine hσ hk hρ _ _

theorem interpolate_sub (K K' : (Fin 3 → ℤ) → ℂ) (p : Fin 3 → ℤ) : interpolate t ρ (fun q => K q-K' q) p = interpolate t ρ K p-interpolate t ρ K' p := by
  simp only [interpolate,mul_sub,sum_sub_distrib]

/-- A function that changes slowly is close to its interpolation. -/
theorem interpolate_close (hρ : 0 < ρ) {ν : ℝ} (hν : 0 ≤ ν) (hK : ∀ p q, ‖K p-K q‖ ≤ ν*∑ s, |((p s-q s:ℤ):ℝ)|) (p : Fin 3 → ℤ) : ‖K p-interpolate t ρ K p‖ ≤ 3*ρ*ν := by
  have h₁ : K p-interpolate t ρ K p = ∑ b ∈ corners ρ p, weights t ρ b p*(K p-K fun s => ρ*b s) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,weights_sum,one_mul]
    rfl
  rw [h₁]
  refine (norm_sum_le_of_le (n:=fun b => ‖weights t ρ b p‖*(3*ρ*ν)) _ fun b hb => ?_).trans_eq (by rw [← sum_mul,weights_total hρ,one_mul])
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((hK _ _).trans ?_) (norm_nonneg _)
  have h₂ (s : Fin 3) : |((p s-ρ*b s:ℤ):ℝ)| ≤ ρ := by
    rw [← Int.cast_abs,abs_sub_comm]
    exact_mod_cast corners_close hρ hb s
  calc _ ≤ ν*∑ _s : Fin 3, (ρ:ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => h₂ s) hν
    _ = _ := by simp; ring

theorem interpolate_support (h : interpolate t ρ K p ≠ 0) : ∃ b ∈ corners ρ p, (K fun s => ρ*b s) ≠ 0 := by
  obtain ⟨b,hb,h₀⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨b,hb,right_ne_zero_of_mul h₀⟩

/-- The coefficients in the expansion of a function on a sequence of grids. -/
def detail (t : Fin 3) (ρ : ℕ → ℕ) (K : (Fin 3 → ℤ) → ℂ) : ℕ → (Fin 3 → ℤ) → ℂ
  | 0, b => K fun s => ρ 0*b s
  | i+1, b => K (fun s => ρ (i+1)*b s)-interpolate t (ρ i) K fun s => ρ (i+1)*b s

/-- The interpolation on the last grid is a sum over all grids. -/
theorem expansion {ρ : ℕ → ℕ} {k : ℕ → ℕ} (hρ : ∀ i, 0 < ρ i) (hk : ∀ i, 0 < k i) (h : ∀ i, ρ i = ρ (i+1)*k i) (T : ℕ → Finset (Fin 3 → ℤ)) (I : ℕ) (hT : ∀ i ≤ I, ∀ b, detail t ρ K i b ≠ 0 → b ∈ T i) (p : Fin 3 → ℤ) :
    ∑ i ∈ range (I+1), ∑ b ∈ T i, detail t ρ K i b*weights t (ρ i) b p = interpolate t (ρ I) K p := by
  induction I with
  | zero =>
    rw [zero_add,sum_range_one,← interpolate_eq (T 0) (hT 0 le_rfl)]
    exact sum_congr rfl fun b _ => mul_comm _ _
  | succ I ih =>
    rw [sum_range_succ,ih fun i hi => hT i (by omega)]
    have h₁ := interpolate_eq (t:=t) (ρ:=ρ (I+1)) (K:=fun q => K q-interpolate t (ρ I) K q) (T (I+1)) (hT (I+1) le_rfl) p
    rw [interpolate_sub,interpolate_refine (hρ _) (hk _) (h _)] at h₁
    have h₂ : ∑ b ∈ T (I+1), detail t ρ K (I+1) b*weights t (ρ (I+1)) b p = interpolate t (ρ (I+1)) K p-interpolate t (ρ I) K p := by
      rw [← h₁]
      exact sum_congr rfl fun b _ => mul_comm _ _
    rw [h₂]
    ring

end Kpz.ThermalOrder
