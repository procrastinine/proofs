module

public import Quench.Three.Contact.Weights

/-!
# The lower contact estimate for the vacuum contribution

Each fixed finite set of slow angular frequencies has a positive
weight inside a spatial block. The temporal average retains enough
of its Laplace sum to give the lower power bound.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ z L d : ℝ}
variable {ι : Type*} {l : Filter ι} {N J : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)}

variable {w : ℕ → Weights} {A : ι → ℝ} {u a : ℝ}

theorem block_table_lower (S : ∀ i, RowSpectrum Colour (N i))
    (hn : Tendsto N l atTop) (hj : Tendsto (fun i => (J i:ℝ)/N i) l (𝓝 z))
    (hA : ∀ᶠ i in l, 0 < A i) (hz : 0 < z)
    (F : Finset Label) (hF : ∀ a ∈ F, z * |a.momentum| < 1/2) :
    ∀ᶠ i in l, 1/8*(∑ a ∈ F, timeTerm (table (S i) f (A i)) (2*(8*π*z)) a)
      ≤ vacuumBlock (S i) f (J i) / A i := by
  filter_upwards [hA,(eventually_all_finset F).mpr fun a ha =>
    window_marked (f := f) S hn hj hz a (hF a ha)] with i hp hi
  simp only [timeTerm,table,div_mul_eq_mul_div _ (A i),← Finset.sum_div]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hp]
  let W := Modular.window (S i)
  let b := fun x y => (S i).pairBlock normalization f (J i) (N i) x y
  have hb (x y) : 0 ≤ b x y := (S i).pairBlock_nonneg _ _ _ _ _ _
  have he :
      (∑ a ∈ F, ∑ x ∈ W origin, ∑ y ∈ W a, b x y) ≤ vacuumBlock (S i) f (J i) := by
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_biUnion (disjoint_windows (S i) (F:Set Label))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hb _ _
  refine le_trans ?_ he
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun a ha => ?_
  refine sum_le_sum fun x hx => ?_
  refine sum_le_sum fun y hy => ?_
  exact le_trans (by apply le_of_eq;ring) (hi a ha x hx y hy)

theorem Control.block_lower (h : Control w u) (ht : HasTable l S f A (w 0))
    (hp : HasProfile (w 0) a) (ha : 0 < a) (hA : ∀ᶠ i in l, 0 < A i)
    (hn : Tendsto N l atTop) (hj : Tendsto (fun i => (J i:ℝ)/N i) l (𝓝 z))
    (hz : z ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ i in l, lowScale/32*a*z^(-(4/15:ℝ)) * A i ≤ vacuumBlock (S i) f (J i) := by
  obtain ⟨F,hF,he⟩ := h.low_modes hp ha hz
  have ht' := (tendsto_finsetSum F fun b _ =>
    (ht (origin,b)).mul_const (exp (-(2*(8*π*z))*energy b))).const_mul (1/8)
  have hh : lowScale/32*a*z^(-(4/15:ℝ)) <
      1/8*(∑ b ∈ F, timeTerm (w 0) (2*(8*π*z)) b) := by linarith
  filter_upwards [ht'.eventually (lt_mem_nhds hh),hA,
    block_table_lower (f := f) S hn hj hA hz.1 F (fun b hb => (hF b hb).2)] with i hi hi' he'
  exact (le_div_iff₀ hi').mp (hi.le.trans he')

end Quench.Potts.Three.Magnetic
end
