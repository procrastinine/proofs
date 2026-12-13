module

public import Quench.Three.Spin.TraceLimit

/-!
# Convergence with one spin index in the vacuum window

Keeping just the lowest incoming window gives a restricted positive
spectral measure on the second state. For a square the first transfer
factor cancels the vacuum adjustment in the second, leaving one
Laplace transform of the vacuum spin weights.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} {n m s t : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {x y r : ℝ} {w : Weights}

theorem arc_sub_limit (hm : Tendsto (fun i => (m i:ℝ)/n i) l (𝓝 x))
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 y)) (hy : y < x) :
    Tendsto (fun i => ((m i - t i:ℕ):ℝ)/n i) l (𝓝 (x-y)) := by
  refine (hm.sub ht).congr' ?_
  obtain ⟨z,hl,hu⟩ := exists_between hy
  filter_upwards [ht.eventually (gt_mem_nhds hl),hm.eventually (lt_mem_nhds hu)] with i h1 h2
  have hi := h1.trans h2
  have hp : 0 < (n i:ℝ) := by exact_mod_cast NeZero.pos _
  have h : t i ≤ m i := by exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp hi |>.le
  rw [Nat.cast_sub h,sub_div]

def groundCharge {N : ℕ} [NeZero N] (T : RowSpectrum Colour N)
    (f : Colour → ℝ) (A : ℝ) (s t : ℕ) (q : PairIndex N) :=
  if q.1 ∈ Modular.window T origin then charge T f A s t q else 0

theorem groundCharge_sum {N : ℕ} [NeZero N] (T : RowSpectrum Colour N)
    (f : Colour → ℝ) (A : ℝ) (s t : ℕ) :
    ∑ q, groundCharge T f A s t q =
      (∑ i ∈ Modular.window T origin, ∑ j, T.strength normalization f t s i j) / A := by
  rw [Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [groundCharge,charge,Finset.sum_ite_mem,univ_inter,Finset.sum_div]

theorem groundCharge_cell {N : ℕ} [NeZero N] (T : RowSpectrum Colour N)
    (f : Colour → ℝ) (A : ℝ) (s t : ℕ) (p : Label × Label) :
    ∑ q ∈ cell T p, groundCharge T f A s t q =
      if p.1 = origin then ∑ q ∈ cell T p, charge T f A s t q else 0 := by
  rw [Finset.ite_sum_zero]
  refine sum_congr rfl fun q hq => ?_
  unfold groundCharge
  have h := (mem_product.mp hq).1
  simp only [show q.1 ∈ Modular.window T origin ↔ p.1 = origin from
    ⟨fun h' => ((mem_window _ _ _).mp h).unique ((mem_window _ _ _).mp h'),
    fun he => he ▸ h⟩]

variable [l.NeBot]

theorem HasTable.vacuum_limit (h : HasTable l S f A w) (hn : Tendsto n l atTop)
    (ho : ∀ i, (S i).Orthonormal) (hA : ∀ᶠ i in l, 0 < A i)
    (ha : AxisBound l normalization f n A)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 (r/(2*π))))
    (hr : 0 < r) (hr' : r < 2*π) :
    Tendsto (fun i =>
      (∑ a ∈ Modular.window (S i) origin, ∑ b,
        (S i).strength normalization f (t i) (n i-t i) a b) / A i) l
      (𝓝 (exp (2*π/15) * ∑' b, w (origin,b) * exp (-r * energy b))) := by
  have hₙ : Tendsto (fun i => (n i:ℝ)/n i) l (𝓝 1) := by
    exact tendsto_const_nhds.congr fun i => (div_self (by exact_mod_cast NeZero.ne (n i))).symm
  have h₀ : r/(2*π) < 1 := (div_lt_one (by positivity)).mpr hr'
  have hs := arc_sub_limit hₙ ht h₀
  have hx := sub_pos.mpr h₀
  have hy : 0 < r/(2*π) := by positivity
  let u := fun p : Label × Label => if p.1 = origin then
    w p * (exp (-((1-r/(2*π))*p.1.rate)) * exp (-(r/(2*π)*p.2.rate))) else 0
  let g := fun i => groundCharge (S i) f (A i) (n i-t i) (t i)
  have hg : ∀ᶠ i in l, ∀ p, ‖g i p‖ ≤ charge (S i) f (A i) (n i-t i) (t i) p := by
    filter_upwards [hA] with i hi
    intro p
    have hp := charge_nonneg (S i) f hi (n i-t i) (t i) p
    simp only [g,groundCharge,apply_ite norm,norm_zero,Real.norm_of_nonneg hp]
    split
    · exact le_rfl
    exact hp
  have hu (p) : Tendsto (fun i => ∑ q ∈ cell (S i) p, g i q) l (𝓝 (u p)) := by
    by_cases hp : p.1 = origin
    · simpa only [g,u,groundCharge_cell,ite_eq_left hp] using h.charge_limit hA hn hs hx ht hy p
    simp only [g,u,groundCharge_cell,ite_eq_right hp]
    exact tendsto_const_nhds
  obtain ⟨hu',hv⟩ := packed_limit hn ho hA ha hs hx ht hy g u hg hu
  simp only [g, groundCharge_sum] at hv
  rw [hu'.tsum_prod,tsum_eq_single origin] at hv
  · rw [← tsum_mul_left]
    have he : (∑' b, u (origin,b)) =
        ∑' b, exp (2*π/15) * (w (origin,b) * exp (-r * energy b)) := by
      apply tsum_congr
      intro b
      simp only [u,ite_true,origin_rate,bare_exponential b r]
      have ht' : -((1-r/(2*π)) * -(2*π/15)) = 2*π/15 - r/15 := by
        have hπ := Real.pi_pos
        field_simp
      rw [ht',Real.exp_sub]
      field_simp
    rw [← he]
    exact hv
  · intro a ha
    simp [u,ha]

end Quench.Potts.Three.Magnetic
