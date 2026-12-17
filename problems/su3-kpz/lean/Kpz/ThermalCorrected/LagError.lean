import Kpz.ThermalCells.RingError
import Kpz.ThermalTransport.EndLimit

/-!
# Error of a finite Fourier wave at arbitrary momentum

For a wave with N terms the lag weight differs from one by at most
the lag divided by N. At distances beyond the propagation cone the
full exponential tail can be used directly.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.Yangian.Periodic

lemma lag_bound (g : ℤ → ℂ) (hN : 0 < N) (n : ℕ)
    (hs : Summable g) (hb : ∀ x, ‖g x‖ ≤ B) (hc : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ht : ∀ x ∉ univ.map (separation n), ‖g x‖ ≤ C*ρ^x.natAbs) :
    ‖(∑ i ∈ range N, ∑ j ∈ range N, g ((j:ℤ)-i)) / (N:ℂ) - ∑' x, g x‖ ≤
      (n:ℝ)^2*B/N + C*geomMass ρ := by
  let f (x : ℤ) := g x - (cN N x:ℂ)*g x/(N:ℂ)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he (x : ℤ) : ‖f x‖ = (N-(cN N x:ℝ))*‖g x‖/N := by
    have h : f x = ((N:ℂ)-(cN N x:ℂ))*g x/N := by
      unfold f
      rw [sub_mul,sub_div,mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]
    rw [h,norm_div,norm_mul,Complex.norm_natCast,
      ← Complex.ofReal_natCast,← Complex.ofReal_natCast (cN N x),← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr (by exact_mod_cast cN_le N x))]
  have hl (x : ℤ) : ‖f x‖ ≤ ‖g x‖ := by
    rw [he,div_le_iff₀ hn,mul_comm ‖g x‖]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (norm_nonneg _)
  have hf := hs.norm.of_norm_bounded hl
  have h₁ : ‖(∑' m, f m) - ∑ m ∈ univ.map (separation n), f m‖ ≤ C*geomMass ρ :=
    Comparison.truncate_sum _ hf hc hρ hρ' (fun x hx => (hl x).trans (ht x hx))
  have h₂ : ‖∑ m ∈ univ.map (separation n), f m‖ ≤ (n:ℝ)^2*B/N := by
    refine (norm_sum_le_of_le _ (n:=fun _ => (n:ℝ)*B/N) ?_).trans_eq ?_
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      have hi : (separation n i).natAbs ≤ n := by
        change (if 2*i.val < n then (i.val:ℤ) else i.val - n).natAbs ≤ n
        split <;> omega
      have hh : (N:ℝ) - cN N (separation n i) ≤ n := by
        rw [sub_le_iff_le_add',← Nat.cast_add]
        exact_mod_cast (cN_ge N _).trans (Nat.add_le_add_left hi _)
      rw [he]
      exact div_le_div_of_nonneg_right (mul_le_mul hh (hb _) (norm_nonneg _)
        (by positivity)) hn.le
    · simp
      ring
  rw [Equilibrium.lag_sum,norm_sub_rev]
  have h : (∑' x, g x) - (∑' x, (cN N x:ℂ)*g x) / N = ∑' x, f x := by
    have hi : Summable (fun x => (cN N x:ℂ)*g x/N) := by
      simpa only [f,sub_sub_cancel] using hs.sub hf
    rw [div_eq_mul_inv,← tsum_mul_right]
    simpa only [f,div_eq_mul_inv] using (hs.tsum_sub hi).symm
  rw [h,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

end Kpz.ThermalTransport.FiniteRow
