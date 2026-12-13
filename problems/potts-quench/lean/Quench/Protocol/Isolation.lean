module

public import Quench.Protocol.Grid

/-!
# Isolating one labelled word at fixed pulse strength

Once all points have distinct cells, a surviving configuration has
precisely one mark in each arc. On the open simplex the chronological
order then selects a unique labelled word. Only one active interval
per target mark is needed in each experiment, at every refinement.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped Classical

variable {α ι : Type*} {m n : ℕ} {d : Finset ℚ}
    {A : Arcs m} {a : Fin m → α} {b : Fin n → α} {x : Angles n}
    {r : Fin m → Finset d}

def Arcs.box (A : Arcs m) : Set (Angles m) := {x | ∀ j, x j ∈ A.band j}

theorem Arcs.measurable_box (A : Arcs m) : MeasurableSet A.box := by
  rw [box,ofPred_forall]
  exact MeasurableSet.iInter fun j => (A.interval j).measurableSet.preimage (measurable_pi_apply j)

/-- Test just the indicated order, labels and times. -/
def isolate (A : Arcs m) (a : Fin m → α) : Marks α :=
  fun n b x => if h : n = m then
    if (h ▸ b : Fin m → α) = a ∧ (h ▸ x : Angles m) ∈ A.box then 1 else 0
    else 0

theorem isolate_same {b : Fin m → α} {x : Angles m} :
    isolate A a m b x = if b = a ∧ x ∈ A.box then 1 else 0 := by simp [isolate]

theorem isolate_ne (hn : n ≠ m) : isolate A a n b x = 0 := by simp [isolate,hn]

theorem isolate_controlled (A : Arcs m) (a : Fin m → α) : Controlled (isolate A a) 1 where
  nonneg := zero_le_one
  meas n b := by
    by_cases h : n = m
    · subst n
      change Measurable (fun x => isolate A a m b x)
      simp only [isolate_same]
      exact Measurable.ite ((MeasurableSet.const _).inter A.measurable_box)
        measurable_const measurable_const
    change Measurable (fun x => isolate A a n b x)
    simp only [isolate_ne h]
    exact measurable_const
  bound _ _ _ := by unfold isolate; split_ifs <;> simp

theorem Fits.order_eq (hf : Fits A a r b x) (hm : missing A x = ∅)
    (hd : Function.Injective (fun j => cell d (x j))) : n = m := by
  choose g hg using missing_empty.mp hm
  have hi : Function.Injective g := by
    intro j k h
    have he := hg j
    rw [h] at he
    exact A.unique he (hg k)
  have hs : Function.Surjective g := by
    intro k
    obtain ⟨j,hj,_⟩ := hf k
    exact ⟨j,hd ((hf.only (hg j)).1.trans (hf.only hj).1.symm)⟩
  simpa using Fintype.card_congr (Equiv.ofBijective g ⟨hi,hs⟩).symm

theorem grid_same {b : Fin m → α} {x : Angles m} (ho : Ordered x) :
    grid A a d m b x = isolate A a m b x := by
  rw [grid_eq,isolate_same]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨⟨r,hf⟩,hm⟩
    choose g hg using missing_empty.mp hm
    have hi : StrictMono g := fun _ _ h => ho.1.lt_iff_lt.mp (A.before h (hg _) (hg _))
    rw [hi.eq_id] at hg
    exact ⟨funext fun j => (hf.only (hg j)).2.symm,hg⟩
  rintro ⟨rfl,hx⟩
  exact ⟨⟨fun j => cell d (x j), fun k => ⟨k,hx k,rfl,rfl⟩⟩,
    missing_empty.mpr fun j => ⟨j,hx j⟩⟩

theorem grid_limit (A : Arcs m) (a : Fin m → α) (n : ℕ) (b : Fin n → α)
    (x : Angles n) (ho : Ordered x) :
    Tendsto (fun d : Finset ℚ => grid A a d n b x) atTop (𝓝 (isolate A a n b x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hn : n = m
  · subst n
    exact .of_forall fun _ => (grid_same ho).symm
  filter_upwards [ho.injective_cell] with d hd
  rw [grid_eq,isolate_ne hn]
  exact (ite_eq_right fun h => hn (h.1.choose_spec.order_eq h.2 hd)).symm

variable [Fintype α] {l : Filter ι} {W : ι → Marks α} {U : Majorant}

theorem pairing_isolate (V : Marks α) (A : Arcs m) (a : Fin m → α) :
    pairing V (isolate A a) = ∫ x in A.box, V m a x := by
  rw [pairing,tsum_eq_single m]
  · rw [orderTerm,Fintype.sum_eq_single a]
    · rw [← integral_indicator A.measurable_box]
      simp only [isolate_same,true_and,mul_ite,mul_one,mul_zero,indicator]
    intro b hb
    simp [isolate_same,hb]
  intro n hn
  simp [orderTerm,isolate_ne hn]

def PulseTests (l : Filter ι) (W : ι → Marks α) (m : ℕ) (a : Fin m → α) :=
  ∀ A : Arcs m, Tendsto (fun i => partition (W i) (pulses A a)) l (𝓝 0)

theorem PulseTests.integral (hp : PulseTests l W m a) (h : Dominated W U) (A : Arcs m) :
    Tendsto (fun i => ∫ x in A.box, W i m a x) l (𝓝 0) := by
  have hg : ∀ d : Finset ℚ, Compared l W (grid A a d) := fun d =>
    compared_combine h (sample_controlled A a d) (fun b => hp (A.cut b.1 b.2)) _
  simpa only [Compared,pairing_isolate] using compared_limit h (isolate_controlled A a)
    (grid_controlled A a) hg (grid_limit A a)

end Quench.Protocol
end
