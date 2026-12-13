module

public import Quench.Three.Fusion.Tower

/-!
# Uniform consequences of the spectral offsets

Compactness on bounded energy windows turns restrictions on limits
into estimates for every line on all sufficiently large rings.
In particular no charged gap can remain below the lowest offset.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {ι : Type*} {l : Filter ι} {f : Ultrafilter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {d : ℝ} {s : Prop}

theorem bounded_tower (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    (hn : Tendsto N f atTop)
    (hd : ∀ᶠ i in f, (N i:ℝ)*(L i).gap (Ω i) ell ≤ d)
    (hs : ∀ᶠ i in f, (L i).Neutral ↔ s) :
    ∃ x ∈ Set.Icc 0 d, ∃ p, InTower s x p ∧
      Tendsto (fun i => (N i:ℝ)*(L i).gap (Ω i) ell) f (𝓝 x) ∧
      Tendsto (fun i => (N i:ℝ)*(L i).momentum) f (𝓝 p) := by
  have hx : ∀ᶠ i in f, (N i:ℝ)*(L i).gap (Ω i) ell ∈ Set.Icc 0 d :=
    hd.mono fun i hi => ⟨mul_nonneg (Nat.cast_nonneg _)
      ((L i).gap_nonneg (Ω i) ell_pos.le ell_upper),hi⟩
  have hp : ∀ᶠ i in f, (N i:ℝ)*(L i).momentum ∈ Set.Icc (-(π/2*(d+1))) (π/2*(d+1)) := by
    filter_upwards [hd,hn.eventually (eventually_gt_atTop 0)] with i hi h₀
    have hv := (L i).momentum_bound (Ω i) h₀ ell_three ell_pos.le ell_upper
    rw [show (q Colour-1)/2 = 1 by norm_num [q,Colour]] at hv
    exact abs_le.mp (hv.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  obtain ⟨x,hx,hx'⟩ := compact_real hx
  obtain ⟨p,_,hp'⟩ := compact_real hp
  exact ⟨x,hx,p,tower Ω hn hx' hp' hs,hx',hp'⟩

theorem frequent_level (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    {P : ∀ i, Level (N i) → Prop}
    (h : ∃ᶠ i in l, ∃ L : Level (N i), P i L) :
    ∃ f : Ultrafilter ι, (f : Filter ι) ≤ l ∧
      ∃ L : ∀ i, Level (N i), ∀ᶠ i in f, P i (L i) := by
  classical
  obtain ⟨f,hf⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp h)
  let L := fun i => if hi : ∃ L, P i L then hi.choose else ground (Ω i)
  refine ⟨f,(le_inf_iff.mp hf).1,L,?_⟩
  have hh : ∀ᶠ i in f, ∃ L, P i L := le_principal_iff.mp (le_inf_iff.mp hf).2
  filter_upwards [hh] with i hi
  rw [show L i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec

theorem charged_lower (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    (hn : Tendsto N l atTop)
    {d : ℝ} (hd : d < 4*π/15) :
    ∀ᶠ i in l, ∀ L : Level (N i), ¬L.Neutral → d ≤ (N i : ℝ)*L.gap (Ω i) ell := by
  by_contra h
  have hb : ∃ᶠ i in l, ∃ L : Level (N i), ¬L.Neutral ∧ (N i:ℝ)*L.gap (Ω i) ell < d := by
    refine (not_eventually.mp h).mono fun i hi => ?_
    push Not at hi
    exact hi
  obtain ⟨f,hf,L,hL⟩ := frequent_level Ω hb
  obtain ⟨x,hx,p,ht,-,-⟩ := bounded_tower (L := L) (s := False) Ω
    (hn.mono_left hf) (hL.mono fun _ hi => hi.2.le)
    (hL.mono fun _ hi => iff_false_intro hi.1)
  linarith [ht.charged id,hx.2,abs_nonneg p]

end Quench.Potts.Three.Spectral
end
