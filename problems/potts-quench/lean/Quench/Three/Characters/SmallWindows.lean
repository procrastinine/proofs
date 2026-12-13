module

public import Quench.Three.Characters.Descendants

/-!
# Stabilization in arbitrarily small energy and momentum neighbourhoods
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}


def pointAt (S : RowSpectrum Colour n) (i : Fin n → Colour) : ℝ × ℝ :=
  (S.scaled normalization i, n*(S.line i).momentum)

def position (a : Label) : ℝ × ℝ := (a.rate,a.momentum)

def coefficientAt (x : ℝ × ℝ) :=
  if h : ∃ a, position a = x then count h.choose else 0

theorem coefficient_label (a : Label) : coefficientAt (position a) = count a := by
  have h : ∃ b, position b = position a := ⟨a,rfl⟩
  rw [coefficientAt,dite_eq_left h]
  obtain ⟨hr,hp⟩ := Prod.mk.inj h.choose_spec
  rw [Label.isolated _ a (by rw [hr,sub_self,abs_zero];norm_num) hp]

theorem gap_at (x : ℝ × ℝ) :
    ∃ d : ℝ, 0 < d ∧ d < 1/20 ∧ ∀ a, dist (position a) x < 2*d → position a = x := by
  let F := (Label.finite_below (x.1+1)).toFinset
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a ∈ F, dist (position a) x < 2*d → position a = x := by
    rw [Finset.eventually_all]
    intro a _
    by_cases he : position a = x
    · exact .of_forall fun _ _ => he
    have hp : 0 < dist (position a) x / 2 := half_pos (dist_pos.mpr he)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with d hd
    intro hlt
    linarith
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hm : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1/20 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨d,hd,h₁,h₂⟩ := (hp.and (hm.and h)).exists
  refine ⟨d,hd,h₁,fun a ha => h₂ a ?_ ha⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq] at ha
  have he : a.rate ≤ x.1+1 := by
    have he' : |a.rate-x.1| < 2*d := ha.1
    linarith [(abs_lt.mp he').2]
  simpa [F] using he

def inside (S : RowSpectrum Colour n) (U : Set (ℝ × ℝ)) :=
  univ.filter fun i => pointAt S i ∈ U

theorem small_windows (x : ℝ × ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ U ∈ 𝓝 x, U ⊆ Metric.ball x d →
      ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, #(inside S U) = coefficientAt x := by
  obtain ⟨d,hd,h₁,h₂⟩ := gap_at x
  refine ⟨d,hd,fun U hU hsub => ?_⟩
  have hh : ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, ∀ i ∈ inside S U,
      ∃ a, position a = x ∧ i ∈ window S a := by
    filter_upwards [uniform_site (x.1 + 1) (half_pos hd)] with n hn
    intro S i hi
    have hix := Metric.mem_ball.mp (hsub (mem_filter.mp hi).2)
    have hle : S.scaled normalization i ≤ x.1+1 := by
      rw [Prod.dist_eq,Real.dist_eq,max_lt_iff] at hix
      have h : |S.scaled normalization i - x.1| < d := hix.1
      linarith [(abs_lt.mp h).2]
    obtain ⟨a,ha,hp⟩ := hn (S.line i) hle
    have he : dist (pointAt S i) (position a) < d := by
      rw [pointAt,position,Prod.dist_eq,max_lt_iff,hp,dist_self,Real.dist_eq]
      exact ⟨ha.trans_lt (half_lt_self hd),hd⟩
    rw [dist_comm] at he
    refine ⟨a,h₂ a ((dist_triangle _ _ _).trans_lt (by linarith)),?_⟩
    exact (mem_window S a i).mpr ⟨ha.trans (by linarith),hp⟩
  by_cases hx : ∃ a, position a = x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [hh,count_eventually a,a.matching_near (half_pos hε)] with n hn hc hl
    intro S
    rw [coefficient_label,← hc S,multiplicity]
    congr 1
    ext i
    constructor
    · intro hi
      obtain ⟨b,hb',hi'⟩ := hn S i hi
      obtain ⟨hr,hp⟩ := Prod.mk.inj hb'
      rwa [Label.isolated _ a (by rw [hr,sub_self,abs_zero];norm_num) hp] at hi'
    intro hi
    refine mem_filter.mpr ⟨mem_univ _, hb (Metric.mem_ball.mpr ?_)⟩
    have he := (mem_window S a i).mp hi
    rw [pointAt,position,Prod.dist_eq,max_lt_iff,he.2,dist_self,Real.dist_eq]
    exact ⟨(hl _ he).trans_lt (half_lt_self hε),hε⟩
  filter_upwards [hh] with n hn
  intro S
  rw [coefficientAt,dite_eq_right hx,card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun i hi => hx
    (let ⟨a,ha,_⟩ := hn S i hi; ⟨a,ha⟩)

end Quench.Potts.Three.Modular
end
