import Kpz.YangianEnergy.Crossing

/-!
# A geometric bound on the change of the boundary observable

At scale n we use two adjacent intervals of 4n sites in a ring of
32n sites. In a larger ring we first discard the four added sites
on each side, then compare both windows to a common open-chain
limit. Both errors decay exponentially, including the growth of
the two extensive spins.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology
namespace Periodic

variable {d n : ℕ} [NeZero d] {K : ℝ} {h : Two d}

theorem UniformRing.increment (U : UniformRing d K) (hh : hᴴ = h) (hk : ‖h‖ ≤ K)
    (q : One d) [NeZero n] (hl : 4 ≤ n*32) (hr : 4 ≤ (n+1)*32)
    (h₀ : ∀ x y, gibbs (hamiltonian hr h) 1 (segmentSpin q x y) = 0) :
    ‖gibbs (hamiltonian hr h) 1 (crossing q ((n+1)*12) ((n+1)*16) ((n+1)*20)) -
      gibbs (hamiltonian hl h) 1 (crossing q (n*12) (n*16) (n*20))‖ ≤
      12*U.C * (‖q‖*64)^2 * ((n:ℝ)^2 * U.ρ^n) := by
  have hx := U.crossing_window hh hk q hl
    (by omega : 3*n+2 ≤ n*12) (by omega)
  have hy := U.crossing_window hh hk q hr
    (by omega : 3*n+2 ≤ n*12+16) (by omega)
  rw [show n*12+n*4 = n*16 by omega, show n*12+n*8=n*20 by omega] at hx
  rw [show n*12+16+n*4=(n+1)*16 by omega, show n*12+16+n*8=n*20+16 by omega] at hy
  have hz := U.crossing_extend hh hk q hr h₀ (by omega : n ≤ (n+1)*12)
    (by omega : (n+1)*20+n ≤ (n+1)*32) (by omega : (n+1)*12 ≤ n*12+16)
    (by omega : n*12+16+2*n+1 ≤ (n+1)*16) (by omega : (n+1)*16+2*n+1 ≤ n*20+16)
    (by omega)
  rw [norm_sub_rev] at hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hz
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hy hx)) |>.trans ?_)
  have h₁ := U.pos
  have h₂ := U.rate
  have hu : (((n+1)*32:ℕ):ℝ) ≤ 64*n := by exact_mod_cast (by omega : (n+1)*32 ≤ 64*n)
  have hv : ((n*8+1:ℕ):ℝ) ≤ 64*n := by exact_mod_cast (by omega : n*8+1 ≤ 64*n)
  calc
    _ ≤ 8*U.C * U.ρ^n * (‖q‖*(64*n))^2 +
        (2*U.C * U.ρ^n * (‖q‖*(64*n))^2 + 2*U.C * U.ρ^n * (‖q‖*(64*n))^2) := by gcongr
    _ = _ := by ring

theorem Geometric.polynomial {ι : Type*} {f : ℕ → ι → ℝ} {S : Set ι}
    {C ρ : ℝ} (hc : 0 ≤ C) (hp : 0 < ρ) (hr : ρ < 1) (k : ℕ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      |f (n+1) x - f n x| ≤ C * ((n:ℝ)^k * ρ^n)) : Geometric S f := by
  obtain ⟨σ,hs,hs'⟩ := exists_between hr
  have h := hp.trans hs
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hp.le h.le) ((div_lt_one h).mpr hs)
  refine ⟨C,σ,hc,h,hs',?_⟩
  filter_upwards [ht.eventually_le_const one_pos, he] with n hn ha
  intro x hx
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at hn
  exact (ha x hx).trans (mul_le_mul_of_nonneg_left hn hc)

theorem crossing_geometric {ι : Type*} {f : ℕ → ι → ℝ} {S : Set ι}
    (q : One d) (H : ι → Two d) (hK : 0 ≤ K)
    (hh : ∀ x ∈ S, (H x)ᴴ = H x) (hk : ∀ x ∈ S, ‖H x‖ ≤ K)
    (h₀ : ∀ x ∈ S, ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n*32) a b,
      gibbs (hamiltonian hL (H x)) 1 (segmentSpin q a b) = 0)
    (he : ∀ x ∈ S, ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n*32),
      f n x = (gibbs (hamiltonian hL (H x)) 1 (crossing q (n*12) (n*16) (n*20))).re) :
    Geometric S f := by
  obtain ⟨U⟩ := UniformRing.exists_uniform d hK
  have := U.pos
  refine Geometric.polynomial (C := 12*U.C * (‖q‖*64)^2) (by positivity)
    U.rate U.decay 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : NeZero n := ⟨by omega⟩
  have hl : 4 ≤ n*32 := by omega
  have hr : 4 ≤ (n+1)*32 := by omega
  intro x hx
  rw [he x hx hr, he x hx hl, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (U.increment (hh x hx) (hk x hx) q hl hr (h₀ x hx hr))

end Periodic
end Kpz.Yangian
