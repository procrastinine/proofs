module

public import Quench.Massive.Harmonic

/-!
# Exact Fourier aliasing on the shifted midpoint grid
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

def offset (n : ℕ) (c : ℂ) : ℂ := (1 - (n:ℂ) + c)/2

/-- The Bethe grid is shifted by half the twist in turns. -/
def node (n : ℕ) (c : ℂ) (i : Fin n) := (i.val + offset n c)/(n:ℂ)

def average (n : ℕ) (c : ℂ) (f : ℂ → ℂ) := (n:ℂ)⁻¹ * ∑ i, f (node n c i)

theorem grid_multiple (hn : 0 < n) (c : ℂ) (k : ℤ) :
    average n c (harmonic (n*k)) = harmonic k (offset n c) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (i : Fin n) : harmonic (n*k) (node n c i) = harmonic k (offset n c) := by
    rw [harmonic_scale,node,Int.cast_mul,Int.cast_natCast]
    rw [show (n:ℂ)*k*((i.val + offset n c)/(n:ℂ)) = (k:ℂ)*(i.val + offset n c) by field_simp]
    rw [← harmonic_scale,harmonic_add,harmonic_nat,one_mul]
  rw [average]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn']

theorem grid_other (hn : 0 < n) (c : ℂ) (m : ℤ) (hm : ¬ (n:ℤ) ∣ m) :
    average n c (harmonic m) = 0 := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let z := harmonic 1 ((m:ℂ)/n)
  have hz : z ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := (harmonic_one_iff _).mp h
    rw [div_eq_iff hn',mul_comm] at hk
    exact hm ⟨k,by exact_mod_cast hk⟩
  have hz' : z^n = 1 := by
    unfold z
    rw [← harmonic_pos,harmonic_scale,Int.cast_natCast,
      mul_div_cancel₀ _ hn',harmonic_one_iff]
    exact ⟨m,rfl⟩
  have he (i : Fin n) : harmonic m (node n c i) =
      z^i.val * harmonic m (offset n c/n) := by
    rw [node,add_div,harmonic_add]
    congr 1
    unfold z
    rw [harmonic_scale,← harmonic_pos,harmonic_scale (i.val:ℤ),Int.cast_natCast]
    ring_nf
  rw [average]
  simp only [he,← sum_mul,Fin.sum_univ_eq_sum_range (fun j => z^j),geom_sum_eq hz,hz',
    sub_self,zero_div,zero_mul,mul_zero]

private theorem grid_hasSum {f : ℂ → ℂ} {h : ℤ → ℂ}
    (hs : ∀ i, HasSum (fun m => h m * harmonic m (node n c i)) (f (node n c i))) :
    HasSum (fun m => h m * average n c (harmonic m)) (average n c f) := by
  have hh : HasSum (fun m => ∑ i, h m * harmonic m (node n c i)) (∑ i, f (node n c i)) := by
    change Tendsto (fun s : Finset ℤ => ∑ m ∈ s, ∑ i, h m * harmonic m (node n c i))
      atTop (𝓝 _)
    simp_rw [Finset.sum_comm (t := univ)]
    exact tendsto_finsetSum _ fun i _ => hs i
  apply (hh.mul_left (n:ℂ)⁻¹).congr_fun
  intro m
  rw [average,mul_left_comm,mul_sum]

/-- No regularity away from the grid is necessary for the exact identity. -/
theorem aliasing (hn : 0 < n) {f : ℂ → ℂ} {h : ℤ → ℂ}
    (hs : ∀ i, HasSum (fun m => h m * harmonic m (node n c i)) (f (node n c i))) :
    HasSum (fun k : ℤ => h (n*k) * harmonic k (offset n c)) (average n c f) := by
  have hi := mul_right_injective₀ (Int.natCast_ne_zero.mpr hn.ne')
  have he (m : ℤ) (hm : m ∉ Set.range (fun k : ℤ => n*k)) :
      h m * average n c (harmonic m) = 0 := by
    rw [grid_other hn c m (fun ⟨k,hk⟩ => hm ⟨k,hk.symm⟩),mul_zero]
  apply ((hi.hasSum_iff he).mpr (grid_hasSum hs)).congr_fun
  intro k
  rw [Function.comp_apply,grid_multiple hn]

end Quench.Bethe.Massive
end
