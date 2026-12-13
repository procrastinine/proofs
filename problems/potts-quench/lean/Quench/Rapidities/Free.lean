module

public import Quench.Rapidities.Threshold
public import Quench.Rapidities.Joint

/-!
# Starting the continuation at the free-fermion angle
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem count_mono (u : Fin n → ℝ) : Monotone (count u) := by
  intro a b hab
  unfold count
  refine sub_le_sub ?_ le_rfl
  refine sum_le_sum fun i _ => ?_
  by_cases h : u i ≤ a
  · simp [h,h.trans hab]
  simp [h]
  split <;> norm_num

theorem count_le_before (hu : StrictMono u) (j : Fin n) (hx : x < u j) :
    count u x ≤ quantum j - 1/2 := by
  have ht := (count_left hu j).and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx) : ∀ᶠ y in 𝓝[<] (u j), x < y)
  obtain ⟨y,hy,hy'⟩ := ht.exists
  exact (count_mono u hy'.le).trans_eq hy

theorem bound_of_mono (hu : StrictMono u) (hm : Monotone z)
    (ht : Tendsto z atTop (𝓝 ((n:ℝ)/2))) (hb : Tendsto z atBot (𝓝 (-(n:ℝ)/2)))
    (he : ∀ j, z (u j) = quantum j) (x : ℝ) : |deviation u z 0 x| ≤ 1/2 := by
  obtain ⟨k,hk,hc⟩ := count_integer u x
  rw [abs_le,deviation,discrepancy,hc]
  constructor
  · cases k with
    | zero => push_cast; linarith [hm.le_of_tendsto hb x]
    | succ k =>
      let j : Fin n := ⟨k,by omega⟩
      have hj : quantum j = (k:ℝ)+1/2-n/2 := rfl
      have hx : u j ≤ x := by
        by_contra! hh
        have hh' := count_le_before hu j hh
        push_cast at hc
        linarith
      push_cast
      linarith [hm hx,he j]
  rcases hk.eq_or_lt with h|h
  · rw [h];linarith [hm.ge_of_tendsto ht x]
  let j : Fin n := ⟨k,h⟩
  have hj : quantum j = (k:ℝ)+1/2-n/2 := rfl
  have hx : x ≤ u j := by
    by_contra! hh
    linarith [count_mono u hh.le,count_at_root hu j]
  linarith [hm hx,he j]

def freeRay (n : ℕ) (x : ℝ) := 2*(n:ℝ)*phaseAngle (π/2) (1/2) x

theorem ray_free (u : Fin n → ℝ) : ray (π/2) u = freeRay n := by
  have h (y : ℝ) : phaseAngle (π/2) 1 y = 0 := by
    simp [phaseAngle,show π/2 ≠ 0 by positivity]
  ext x
  simp [ray,counting,h,freeRay]

theorem free_top (n : ℕ) : Tendsto (freeRay n) atTop (𝓝 ((n:ℝ)/2)) := by
  rw [← ray_free (0 : Fin n → ℝ)]
  exact ray_top ⟨by positivity,le_rfl⟩ _

theorem free_bot (n : ℕ) : Tendsto (freeRay n) atBot (𝓝 (-(n:ℝ)/2)) := by
  rw [← ray_free (0 : Fin n → ℝ)]
  exact ray_bot ⟨by positivity,le_rfl⟩ _

theorem free_strict (hn : 0 < n) : StrictMono (freeRay n) := by
  refine strictMono_of_deriv_pos fun x => ?_
  have h := (phaseAngle_deriv (by positivity : 0 ≤ π/2) (show (0:ℝ) < 1/2 by norm_num)
    (by linarith [pi_pos]) x).const_mul (2*(n:ℝ))
  change 0 < deriv (fun t => 2*(n:ℝ)*phaseAngle (π/2) (1/2) t) x
  rw [h.deriv]
  refine mul_pos (by positivity) ?_
  have hp := angle_gap (show 0 < π/2 by positivity) (show (0:ℝ) < 1/2 by norm_num)
    (by linarith [pi_pos]) x
  rw [phaseDensity,ite_eq_right (show π/2 ≠ 0 by positivity)]
  refine div_pos (mul_pos (by positivity) ?_) (mul_pos pi_pos hp)
  exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

theorem free_inverse (j : Fin n) : ∃ x, freeRay n x = quantum j := by
  have hp : 0 < n := j.pos
  obtain ⟨hl,hr⟩ := quantum_interval j
  obtain ⟨a,ha⟩ := ((free_bot n).eventually_lt_const (show -(n:ℝ)/2 < quantum j by
    linarith)).exists
  obtain ⟨b,hb⟩ := ((free_top n).eventually_const_lt (show quantum j < n/2 by
    linarith)).exists
  have hc : Continuous (freeRay n) := by
    rw [← ray_free (0 : Fin n → ℝ)]
    exact (ray_diff ⟨by positivity,le_rfl⟩ _).continuous
  obtain ⟨x,_,he⟩ := intermediate_value_Icc
    ((free_strict hp).lt_iff_lt.mp (ha.trans hb)).le hc.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨x,he⟩

theorem free_good (n : ℕ) : ∃! u : Fin n → ℝ, Good (π/2,0) u := by
  choose u hu using fun j : Fin n => free_inverse j
  have ho : StrictMono u := by
    intro i j hij
    apply (free_strict i.pos).lt_iff_lt.mp
    rw [hu,hu]
    exact quantum_mono n hij
  have hm : Monotone (freeRay n) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (angle_mono (by positivity) (by norm_num)
      (by linarith [pi_pos]) hxy) (by positivity)
  refine ⟨u,⟨ho,?_,?_⟩,?_⟩
  · simp [ray_free,hu]
  · simp only [ray_free]
    exact bound_of_mono ho hm (free_top n) (free_bot n) hu
  intro v hv
  ext j
  apply (free_strict j.pos).injective
  simpa only [ray_free,hu,add_zero] using hv.root j

end Quench.Bethe
end
