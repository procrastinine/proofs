module

public import Quench.Three.Fusion.Offsets
public import Quench.Potts.RowMagnet
public import Quench.Potts.RowPair

/-!
# The vacuum Casimir term on three-state rings

The positive Perron line has zero momentum and is invariant under
the cyclic colour permutation. The pressure bounds confine its
scaled rate to an interval on which the neutral congruence has a
unique solution.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
  {r a b d : ℝ} {j : ℤ} {s : Prop}

theorem offset_nonnegative (ha : Offset s a) (hd : -1 ≤ d) (he : d = 4*π*(a+j)) :
    0 ≤ j := by
  by_contra hj
  have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
  have h₀ : a+(j:ℝ) ≤ -1/3 := by linarith [(offset_bounds ha).2]
  have h₁ := mul_le_mul_of_nonneg_left h₀ pi_pos.le
  linarith [pi_gt_three]

theorem vacuum_offset (hr : r ∈ Set.Icc (-1) 0) (ha : Offset True a)
    (he : r+0+2*π/15 = 4*π*(a+j)) : r = -(2*π/15) := by
  have hj := offset_nonnegative ha (by linarith [hr.1,pi_pos]) he
  have hj₀ : j = 0 := by
    by_contra hj'
    have h₁ : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ a+(j:ℝ) by
      linarith [(offset_bounds ha).1]) pi_pos.le
    linarith [hr.2,pi_pos]
  rw [hj₀,Int.cast_zero,add_zero] at he
  rcases ha with ⟨_,rfl|rfl⟩ | ⟨h,_⟩
  · linarith
  · linarith [hr.2,pi_pos]
  exact (h trivial).elim

theorem ground_action (Ω : Vacuum (finRotate n) Colour) :
    colourShift n 1 *ᵥ Ω.line.v = (1:ℂ) • Ω.line.v := by
  let e := finRotate 3
  have he : relabel (Fin n) e *ᵥ Ω.x = (1:ℝ) • Ω.x := by
    rw [one_smul]
    funext a
    let b := e.symm ∘ a
    have hb : e ∘ b = a := by ext; simp [b]
    rw [← hb]
    exact (Ω.relabel_action e b).trans (Ω.colour_invariant e b).symm
  rw [← relabel_three,← Complex.ofReal_one]
  exact Ω.map_eigen he

def ground (Ω : Vacuum (finRotate n) Colour) : Level n :=
  ⟨Ω.line,by rw [Ω.line.value_eq (ground_action Ω)];exact ground_action Ω⟩

theorem ground_neutral (Ω : Vacuum (finRotate n) Colour) : (ground Ω).Neutral :=
  Ω.line.value_eq (ground_action Ω)

theorem ground_interval (Ω : Vacuum (finRotate n) Colour) (β : Bulk ell) (hn : 0 < n) :
    (n:ℝ)*Ω.line.rate β ∈ Set.Icc (-1) 0 := by
  have he := Ω.energy_estimate β hn ell_three ell_pos.le ell_upper
  rw [show q Colour = 3 by norm_num [q,Colour],le_div_iff₀ (by positivity)] at he
  rw [RowLine.rate,← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ pi_pos]
    linarith [he.2]
  rw [div_le_iff₀ pi_pos,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [he.1])

theorem compact_real {f : Ultrafilter ι} {u : ι → ℝ} (h : ∀ᶠ i in f, u i ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, Tendsto u f (𝓝 x) := by
  have hu : (↑(f.map u) : Filter ℝ) ≤ 𝓟 (Set.Icc a b) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact h
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hu
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,hx,ht⟩

theorem casimir (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    (hn : Tendsto N l atTop) :
    Tendsto (fun i => -(N i : ℝ) * (Ω i).line.rate (Factor.normalization ell_pos.le ell_upper))
      l (𝓝 (2*π/15)) := by
  let β := Factor.normalization ell_pos.le ell_upper
  rw [tendsto_iff_ultrafilter]
  intro f hf
  have ht : ∀ᶠ i in f, (N i:ℝ) * (Ω i).line.rate β ∈ Set.Icc (-1) 0 := by
    filter_upwards [(hn.mono_left hf).eventually (eventually_gt_atTop 0)] with i hi
    exact ground_interval (Ω i) β hi
  obtain ⟨r,hr,hu⟩ := compact_real ht
  have hv : Scaling β f (fun i => ground (Ω i)) r 0 := by
    refine ⟨Factor.normalization_wide _ _,hn.mono_left hf,hu,?_⟩
    simpa only [ground,RowLine.vacuum_momentum,mul_zero] using
      (tendsto_const_nhds (f := (f:Filter ι)) (x := (0:ℝ)))
  obtain ⟨a,ha,j,hj⟩ := hv.offset (Factor.normalization_quadratic _ _) (s := True)
    (.of_forall fun i => iff_true_intro (ground_neutral (Ω i)))
  rw [vacuum_offset hr ha hj] at hu
  simpa only [neg_neg,neg_mul] using hu.neg

end Quench.Potts.Three.Spectral
end
