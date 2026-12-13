module

public import Mbl.Heisenberg.Collar.Exact
public import Mbl.Heisenberg.Collar.Sampling
public import Mbl.Heisenberg.Collar.Bounds

/-!
# Clean reduction for the Heisenberg chain

The explicit matrices on the two overlapping sides and the remainder
are extended by zero off the clean domain. On this domain they satisfy
the exact change of coordinates, the spin constraints and the analytic
bounds of the local reduction theorem.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

open MeasureTheory Mbl.Probability.Front Mbl.Intervals

structure Scale (u : ℝ) (c : Cut) : Prop extends Large u where
  width : 1 ≤ c.m
  dimension : (2:ℝ)^(3*c.m+2) ≤ u

namespace Scale

variable {u : ℝ} {c : Cut} {ω v : Sample} {Λ : Finset ℤ} (s : Scale u c)

include s in
lemma valid (hω : ω ∈ c.domain u) (hv : ∀ i ∈ c.sites, |v i| ≤ 1) :
    Valid ⟨u,ω,v⟩ c.sites := by
  refine ⟨s.toLarge,?_,hω.1,hv,hω.2⟩
  rw [c.sites_size]
  exact (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)).trans s.dimension

include s in
lemma at_origin (hω : ω ∈ c.domain u) : Valid (origin u ω) c.sites :=
  s.valid hω (by simp)

include s in
lemma coincide {ω' : Sample} (hω : ω ∈ c.domain u) (hω' : ω' ∈ c.domain u)
    (k : Λ ⊆ c.sites) (he : ∀ i ∈ Λ, ω i = ω' i) :
    Coincide (origin u ω) (origin u ω') 0 Λ := by
  refine ⟨(s.at_origin hω).subset k,(s.at_origin hω').subset k,rfl,?_,?_⟩
  · simp only [origin,abs_zero]
    have := s.toLarge.pos
    positivity
  · simpa only [origin,zero_smul,add_zero] using he

def terms (s : Scale u c) (F : Base → Point → Op Λ) (d : ℤ) (L : ℝ → ℝ)
    (hm : Measurable[localSpace field c.sites] (fun ω => F (origin u ω) (physical 0)))
    (ho : ∀ {p x}, Valid p c.sites → Allowed p.u x → RealPoint x → Observable (F p x))
    (hr : ∀ {p}, Valid p c.sites → Regular p.u (F p) d)
    (hb : ∀ {p z}, Valid p c.sites → ‖z‖ ≤ p.u^(-128:ℤ) → ‖F p (physical z)‖ ≤ L p.u)
    (he : ∀ {p q t}, Coincide p q t c.sites → F p (physical t) = F q (physical 0)) :
    c.Terms u Λ (L u) := by
  let f := (c.domain u).indicator (fun ω => F (origin u ω) (physical 0))
  have hf (ω : Sample) : Observable (f ω) := by
    by_cases hω : ω ∈ c.domain u
    · rw [show f ω = _ from Set.indicator_of_mem hω _]
      exact ho (s.at_origin hω) s.toLarge.zero_allowed real_origin
    · simp only [f,Set.indicator_of_notMem hω]
      exact Observable.zero _
  refine ⟨f,?_,fun ω hω => Set.indicator_of_notMem hω _,
    fun ω => (hf ω).adjoint,fun ω => (hf ω).conserve,?_⟩
  · let _ : MeasurableSpace Sample := localSpace field c.sites
    exact hm.indicator (measurable_domain u c)
  · intro ω hω v hv
    have hp := s.valid hω hv
    refine ⟨fun z => F ⟨u,ω,v⟩ (physical z),(hr hp).physical_diff s.toLarge,
      fun z hz => hb hp (disc_norm hz),?_⟩
    intro t ht ht'
    simp only [f,Set.indicator_of_mem ht']
    exact he ⟨hp,s.at_origin ht',rfl,ht.le,fun _ _ => rfl⟩

def west (s : Scale u c) : c.Terms u c.west (u^1000)⁻¹ :=
  s.terms (westPiece c) 9 (fun a => (a^1000)⁻¹) (measurable_west u c)
    (fun h => h.west_observable) (fun h => h.west_regular) (fun h => h.west_bound)
    (fun h => (h.subset c.westSites_sub).west)

def east (s : Scale u c) : c.Terms u c.east (u^1000)⁻¹ :=
  s.terms (eastPiece c) 10 (fun a => (a^1000)⁻¹) (measurable_east u c)
    (fun h => h.east_observable) (fun h => h.east_regular) (fun h => h.east_bound)
    (fun h => (h.subset c.eastSites_sub).east)

def error (s : Scale u c) : c.Terms u c.strip (u^(1000*c.m))⁻¹ :=
  s.terms (remainder c) 12 (fun a => (a^(1000*c.m))⁻¹) (measurable_remainder u c)
    (fun h => h.remainder_observable) (fun h => h.remainder_regular)
    (fun h => h.remainder_bound s.width) (fun h => h.remainder_eq)

include s

lemma west_active (hω : ω ∈ c.domain u) :
    s.west.op ω = westPiece c (origin u ω) (physical 0) :=
  Set.indicator_of_mem hω (fun η => westPiece c (origin u η) (physical 0))

lemma east_active (hω : ω ∈ c.domain u) :
    s.east.op ω = eastPiece c (origin u ω) (physical 0) :=
  Set.indicator_of_mem hω (fun η => eastPiece c (origin u η) (physical 0))

lemma error_active (hω : ω ∈ c.domain u) :
    s.error.op ω = remainder c (origin u ω) (physical 0) :=
  Set.indicator_of_mem hω (fun η => remainder c (origin u η) (physical 0))

def reduction (s : Scale u c) : c.Reduction u where
  L := s.west
  R := s.east
  F := s.error
  L_congr := by
    intro ω hω ω' hω' he
    rw [s.west_active hω,s.west_active hω']
    simpa only [Complex.ofReal_zero] using
      (s.coincide hω hω' c.westSites_sub (fun _ hi => he _ (c.westSites_west hi))).west
  R_congr := by
    intro ω hω ω' hω' he
    rw [s.east_active hω,s.east_active hω']
    simpa only [Complex.ofReal_zero] using
      (s.coincide hω hω' c.eastSites_sub (fun _ hi => he _ (c.eastSites_east hi))).east
  L_control := by
    intro ω i hi
    by_cases hω : ω ∈ c.domain u
    · rw [s.west_active hω]
      exact (s.at_origin hω).west_control s.toLarge.zero_allowed real_origin hi
    · rw [s.west.zero ω hω]
      exact Commute.zero_left _
  R_control := by
    intro ω i hi
    by_cases hω : ω ∈ c.domain u
    · rw [s.east_active hω]
      exact (s.at_origin hω).east_control s.toLarge.zero_allowed real_origin hi
    · rw [s.east.zero ω hω]
      exact Commute.zero_left _
  exact := by
    intro ω hω
    have h := s.at_origin hω
    refine ⟨(origin u ω).forward c.sites (physical 0),
      h.forward_unitary s.toLarge.zero_allowed real_origin,h.forward_commute s.toLarge.zero_allowed,?_⟩
    rw [s.west_active hω,s.east_active hω,s.error_active hω]
    exact h.exact_identity s.width

end Scale

theorem clean_reduction : Rotation.CleanReduction := by
  intro u c hu hm hd
  exact ⟨Scale.reduction ⟨⟨hu⟩,hm,hd⟩⟩

end Mbl.Heisenberg.Collar
