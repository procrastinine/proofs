module

public import Quench.Three.Characters.Identify
public import Quench.Potts.Rectangles.TorusNear

/-!
# Stabilization of every joint multiplicity on periodic rings

Two sequences of asymptotically equal circumferences can be compared
against one common perpendicular side. The two limiting transforms
therefore agree, forcing eventual equality of each integer count.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

variable {ι : Type*} {N M : ι → ℕ} {f : Filter ι}

theorem counts_near (S : ∀ i, RowSpectrum Colour (N i)) (T : ∀ i, RowSpectrum Colour (M i))
    (hn : Tendsto N f atTop) (hm : Tendsto M f atTop)
    (hr : Tendsto (fun i => (M i:ℝ)/N i) f (𝓝 1)) (a : Label) :
    ∀ᶠ i in f, multiplicity (S i) a = multiplicity (T i) a := by
  by_contra h
  obtain ⟨u,hu⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp (not_eventually.mp h))
  have hf := (le_inf_iff.mp hu).1
  have hx : ∀ᶠ i in u, multiplicity (S i) a ≠ multiplicity (T i) a :=
    le_principal_iff.mp (le_inf_iff.mp hu).2
  have hn' := hn.mono_left hf
  have hm' := hm.mono_left hf
  obtain ⟨m,hs⟩ := compact_counts u S hn'
  obtain ⟨k,ht⟩ := compact_counts u T hm'
  obtain ⟨H⟩ := torus
  obtain ⟨w,h₀,hw,hi⟩ := separating H.positive
  have hmk := hs.eq_of_oblique ht hn' hm' hw hi
    (fun _ ha => H.oblique_near calibrated S T hn' hm' (hr.mono_left hf) ha h₀ hw)
  obtain ⟨i,hi',hs',ht'⟩ := (hx.and ((hs a).and (ht a))).exists
  exact hi' (hs'.trans ((congrFun hmk a).trans ht'.symm))

theorem counts_step (a : Label) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : RowSpectrum Colour n) (T : RowSpectrum Colour (n+1)),
      multiplicity S a = multiplicity T a := by
  classical
  let F := fun n => RowSpectrum Colour n × RowSpectrum Colour (n+1)
  let P := fun n (p : F n) => multiplicity p.1 a ≠ multiplicity p.2 a
  let pair (n : ℕ) := if h : ∃ p, P n p then h.choose else
    (Classical.choice (row_spectrum Colour n),Classical.choice (row_spectrum Colour (n+1)))
  have hn : Tendsto (@id ℕ) atTop atTop := tendsto_id
  have h := counts_near (N := id) (M := fun n => n+1) (fun n => (pair n).1)
    (fun n => (pair n).2) hn (tendsto_add_atTop_nat _) (ratio_next hn 1) a
  filter_upwards [h] with n hh
  intro S T
  by_contra hx
  have hy : ∃ p, P n p := ⟨(S,T),hx⟩
  have hp : P n (pair n) := by rw [show pair n = hy.choose from dite_eq_left hy];exact hy.choose_spec
  exact hp hh

theorem stable_count (a : Label) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, multiplicity S a = k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (counts_step a)
  let S := Classical.choice (row_spectrum Colour N)
  refine ⟨multiplicity S a,?_⟩
  have h (j : ℕ) : ∃ T : RowSpectrum Colour (N+j), multiplicity T a = multiplicity S a := by
    induction j with
    | zero => exact ⟨S,rfl⟩
    | succ j ih =>
      obtain ⟨T,hT⟩ := ih
      obtain ⟨U⟩ := row_spectrum Colour (N+j+1)
      exact ⟨U,(hN _ (by omega) T U).symm.trans hT⟩
  filter_upwards [eventually_gt_atTop N] with n hn
  intro U
  obtain ⟨j,rfl⟩ : ∃ j, n = N+j+1 := ⟨n-N-1,by omega⟩
  obtain ⟨T,hT⟩ := h j
  exact (hN _ (by omega) T U).symm.trans hT

/-- Number of levels with the specified limiting family and descendants. -/
def count (a : Label) : ℕ := (stable_count a).choose

theorem count_eventually (a : Label) :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, multiplicity S a = count a :=
  (stable_count a).choose_spec

theorem agrees_count (S : ∀ i, RowSpectrum Colour (N i)) (hn : Tendsto N f atTop) : Agrees f S count :=
  fun a => (hn.eventually (count_eventually a)).mono fun i hi => hi (S i)

end Quench.Potts.Three.Modular
end
