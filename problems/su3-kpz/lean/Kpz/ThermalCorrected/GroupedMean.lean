import Kpz.ThermalCorrected.GroupedRenewal
import Kpz.ThermalCorrected.PowerMoment

/-!
# Mean of an additive observable in a cell

Peeling off the first block gives the exact expectation of any
additive quantity. The change in mean length is the reciprocal of
the probability of a long block, so the expectation per site is
unchanged by grouping.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

namespace Cell

def first (m : ℕ) : ℕ ⊕ (Fin m × Cell m) ≃ Cell m where
  toFun
    | .inl j => ([], j)
    | .inr (i,x) => (i::x.1, x.2)
  invFun
    | ([],j) => .inl j
    | (i::is,j) => .inr (i,(is,j))
  left_inv := by rintro (j | ⟨i,⟨is,j⟩⟩) <;> rfl
  right_inv := by rintro ⟨(_|⟨i,is⟩),j⟩ <;> rfl

variable (L : Law) {g : ℕ → ℝ} {f : Cell m → ℝ}

theorem cumulative (hg : HasSum (fun j => L.w j*g j) q)
    (hf : Summable (fun x => prob L x * f x))
    (ht : ∀ j, f ([],j) = g (j+m))
    (ha : ∀ i : Fin m, ∀ x : Cell m, f (i::x.1,x.2) = g i + f x) :
    HasSum (fun x => prob L x * f x) (q/L.survival m) := by
  let u := ∑' x, prob L x * f x
  have hi : HasSum (fun i : Fin m => L.w i.val*g i.val) (∑ i ∈ range m, L.w i*g i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  have hw : HasSum (fun i : Fin m => L.w i.val) (1-L.survival m) := by
    rw [Law.survival,sub_sub_cancel,← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  let F := (fun x => prob L x * f x) ∘ first m
  have hl : HasSum (F ∘ Sum.inl) (q-∑ i ∈ range m, L.w i*g i) := by
    refine ((hasSum_nat_add_iff' m).mpr hg).congr_fun fun j => ?_
    change prob L ([],j) * f ([],j) = _
    simp [ht,prob,blocks]
  have hr : HasSum (F ∘ Sum.inr)
      ((∑ i ∈ range m, L.w i*g i)*1 + (1-L.survival m)*u) := by
    have hn := normalized L m
    have h₁ := hi.mul hn (hi.summable.norm.mul_norm hn.summable.norm).of_norm
    have h₂ := hw.mul hf.hasSum (hw.summable.norm.mul_norm hf.norm).of_norm
    refine (h₁.add h₂).congr_fun ?_
    rintro ⟨i,x⟩
    change prob L (i::x.1,x.2) * f (i::x.1,x.2) = _
    rw [ha,show prob L (i::x.1,x.2) = L.w i.val * prob L x by simp [prob,blocks]]
    ring
  have he := hf.hasSum.unique ((first m).hasSum_iff.mp (HasSum.sum (f:=F) hl hr))
  have hp : 0 < L.survival m := by
    have hh := short_lt L m
    rw [short_one] at hh
    linarith only [hh]
  apply hf.hasSum_iff.mpr
  rw [eq_div_iff hp.ne']
  unfold u at he
  linarith only [he]

theorem mean (m : ℕ) :
    HasSum (fun x : Cell m => prob L x * size x) (intensity L m)⁻¹ := by
  have he : (intensity L m)⁻¹ = L.c⁻¹/L.survival m := by
    simp only [intensity,mul_inv,div_eq_mul_inv]
  rw [he]
  apply cumulative L (g:=fun i => ((i+1:ℕ):ℝ))
    (L.mean.congr_fun (fun j => mul_comm _ _))
  · simpa only [pow_one] using moment L m 1
  · intro j; simp [size_eq,duration]
  · intro i x
    simp only [size_eq,duration,List.map_cons,List.sum_cons,Nat.cast_add]
    ring

end Cell

end Kpz.ThermalTransport.FiniteRow.Renewal

