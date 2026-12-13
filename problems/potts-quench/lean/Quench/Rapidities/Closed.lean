module

public import Quench.Rapidities.NearStep

/-!
# Closedness of the filled root graph
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {γ : ℝ} {p : ℝ × ℝ}
  {G X : ι → ℝ} {P : ι → ℝ × ℝ} {U : ι → Fin n → ℝ}

theorem deviation_limit (hp : p ∈ region) (ht : Tendsto P l (𝓝 p))
    (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l (𝓝 x)) (he : x ∉ Set.range u) :
    Tendsto (fun i => deviation (U i) (ray (P i).1 (U i)) (P i).2 (X i))
      l (𝓝 (deviation u (ray p.1 u) p.2 x)) := by
  have hc : Tendsto (fun i => count (U i) (X i)) l (𝓝 (count u x)) :=
    tendsto_const_nhds.congr' ((moving_count hu hx he).mono fun _ hi => hi.symm)
  exact ((ray_limit ht.fst_nhds hu hx hp.1).sub hc).sub ht.snd_nhds

theorem Good.closed [l.NeBot] (hp : p ∈ region) (ht : Tendsto P l (𝓝 p))
    (hu : Tendsto U l (𝓝 u)) (hs : ∀ᶠ i in l, Good (P i) (U i)) : Good p u := by
  have he (j : Fin n) : ray p.1 u (u j) = quantum j + p.2 :=
    tendsto_nhds_unique_of_eventuallyEq
      (ray_limit ht.fst_nhds hu (tendsto_pi_nhds.mp hu j) hp.1)
      (ht.snd_nhds.const_add (quantum j)) (hs.mono fun _ hi => hi.root j)
  have hm : Monotone u := fun i j hij =>
    le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hu i) (tendsto_pi_nhds.mp hu j)
      (hs.mono fun _ hi => hi.ordered.monotone hij)
  have ho : StrictMono u := by
    refine hm.strictMono_of_injective fun i j hij => quantum_injective n ?_
    have h := he i
    rw [hij,he j] at h
    exact (add_right_cancel h).symm
  refine ⟨ho,he,fun x => ?_⟩
  by_cases hx : x ∈ Set.range u
  · obtain ⟨j,rfl⟩ := hx
    rw [deviation,discrepancy,he,count_at_root ho]
    ring_nf;norm_num
  exact le_of_tendsto (deviation_limit hp ht hu tendsto_const_nhds hx).abs
    (hs.mono fun _ hi => hi.bound _)

theorem ordered_eventually (hu : Tendsto U l (𝓝 u)) (ho : StrictMono u) :
    ∀ᶠ i in l, StrictMono (U i) := by
  have ht : ∀ᶠ i in l, ∀ j k, j < k → U i j < U i k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j < k
    · exact ((tendsto_pi_nhds.mp hu j).eventually_lt (tendsto_pi_nhds.mp hu k)
        (ho h)).mono fun _ he _ => he
    exact .of_forall fun _ h' => (h h').elim
  exact ht.mono fun _ h => fun _ _ => h _ _

theorem moving_top (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l atTop) :
    ∀ᶠ i in l, count (U i) (X i) = (n:ℝ)/2 := by
  have ht : ∀ᶠ i in l, ∀ j, U i j ≤ X i := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(tendsto_pi_nhds.mp hu j).eventually_lt_const (lt_add_one (u j)),
      hx.eventually (eventually_ge_atTop (u j+1))] with i hi hi'
    exact hi.le.trans hi'
  filter_upwards [ht] with i hi
  simp [count,hi]
  ring

theorem moving_bot (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l atBot) :
    ∀ᶠ i in l, count (U i) (X i) = -(n:ℝ)/2 := by
  have ht : ∀ᶠ i in l, ∀ j, ¬ U i j ≤ X i := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(tendsto_pi_nhds.mp hu j).eventually_const_lt (sub_one_lt (u j)),
      hx.eventually (eventually_le_atBot (u j-1))] with i hi hi'
    exact (hi'.trans_lt hi).not_ge
  filter_upwards [ht] with i hi
  simp [count,hi]
  ring

theorem extreme_bound {Z : ι → ℝ} (ht : Tendsto P l (𝓝 p)) (hp : p ∈ region)
    (hz : Tendsto Z l (𝓝 x)) (hc : ∀ᶠ i in l, count (U i) (X i) = x) :
    ∀ᶠ i in l, |Z i - count (U i) (X i) - (P i).2| ≤ 1/2 := by
  have h₁ := ((hz.sub_const x).sub ht.snd_nhds).abs
  rw [sub_self,zero_sub,abs_neg] at h₁
  filter_upwards [h₁.eventually_lt_const (region_twist hp),hc] with i hi hi'
  rw [hi']
  exact hi.le

end Quench.Bethe
end
