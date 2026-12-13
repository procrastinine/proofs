module

public import Quench.Protocol.Readout

/-!
# Realizing all arc probes by switched fields

Each marked arc contributes a free gap followed by an interval
of unit source. Empty or singleton arcs have zero active duration.
Open and closed endpoint choices do not affect the program, and
its total duration is strictly less than one, as needed for an
imaginary ray passing through the unit dilation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped Classical

variable {κ : Type*} {n : ℕ} {r x y : ℝ}

namespace Arcs

def init (A : Arcs (n+1)) : Arcs n where
  band j := A.band j.castSucc
  interval j := A.interval j.castSucc
  inside j := A.inside j.castSucc
  margin j := A.margin j.castSucc
  before _ _ h := A.before (Fin.castSucc_lt_castSucc_iff.mpr h)

structure Terminal (A : Arcs n) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  margin : r < 1
  upper : ∀ j t, t ∈ A.band j → t ≤ r
  least : ∀ b, 0 ≤ b → (∀ j t, t ∈ A.band j → t ≤ b) → r ≤ b

variable {A : Arcs (n+1)}

theorem Terminal.extend (h : A.init.Terminal r) :
    ∃ x y : ℝ, r ≤ x ∧ x ≤ y ∧ Ioo x y ⊆ A.band (Fin.last n) ∧
      A.band (Fin.last n) ⊆ Icc x y ∧ A.Terminal y := by
  by_cases hu : (A.band (Fin.last n)).Nonempty
  · let S := A.band (Fin.last n)
    have h₁ (t) (ht : t ∈ S) : r ≤ t :=
      h.least _ (A.inside _ ht).1.le (fun j _ hj => (A.before j.castSucc_lt_last hj ht).le)
    obtain ⟨b,hb,ht⟩ := A.margin (Fin.last n)
    have hl : BddBelow S := ⟨r,fun _ => h₁ _⟩
    have hh : BddAbove S := ⟨b,fun _ => ht _⟩
    have hv : IsConnected S := ⟨hu,(A.interval _).isPreconnected⟩
    have hd := le_csInf hu h₁
    have he := csInf_le_csSup hu hl hh
    refine ⟨sInf S,sSup S,hd,he,hv.Ioo_csInf_csSup_subset hl hh,
      subset_Icc_csInf_csSup hl hh,h.nonneg.trans (hd.trans he),(csSup_le hu ht).trans_lt hb,?_,?_⟩
    · intro j t hj
      cases j using Fin.lastCases with
      | last => exact le_csSup hh hj
      | cast k => exact (h.upper k t hj).trans (hd.trans he)
    exact fun s _ hs => csSup_le hu (hs _)
  refine ⟨r,r,le_rfl,le_rfl,by simp,fun _ ht => (hu ⟨_,ht⟩).elim,
    h.nonneg,h.margin,?_,?_⟩
  · intro j t ht
    cases j using Fin.lastCases with
    | last => exact (hu ⟨_,ht⟩).elim
    | cast k => exact h.upper k t ht
  exact fun s hs hu' => h.least s hs (fun j => hu' j.castSucc)

theorem pulses_init (A : Arcs (n+1)) (a : Fin (n+1) → κ) {s : ℝ}
    (hs : s ∉ A.band (Fin.last n)) :
    pulses A.init (fun j => a j.castSucc) s = pulses A a s := by
  funext i
  have he : (∃ j, s ∈ A.init.band j ∧ a j.castSucc = i) ↔
      ∃ j, s ∈ A.band j ∧ a j = i := by
    constructor
    · exact fun ⟨j,hj,ha⟩ => ⟨j.castSucc,hj,ha⟩
    rintro ⟨j,hj,ha⟩
    cases j using Fin.lastCases with
    | last => exact (hs hj).elim
    | cast k => exact ⟨k,hj,ha⟩
  simp only [pulses,he]

theorem pulses_gap (a : Fin (n+1) → κ) (h : A.init.Terminal r)
    (hx : A.band (Fin.last n) ⊆ Icc x y) {s : ℝ} (hs : s ∈ Ioo r x) :
    pulses A a s = shiftSource 0 s := by
  have ht (j : Fin (n+1)) : s ∉ A.band j := by
    intro hj
    cases j using Fin.lastCases with
    | last => exact hs.2.not_ge (hx hj).1
    | cast k => exact hs.1.not_ge (h.upper k s hj)
  ext i
  simp [pulses,ht,shiftSource,staticSource]

end Arcs

def onField (j : κ) (i : κ) : ℝ := if j = i then -1 else 0

theorem pulses_on (A : Arcs n) (a : Fin n → κ) {j : Fin n} {s : ℝ} (hs : s ∈ A.band j) :
    pulses A a s = shiftSource (onField (a j)) s := by
  funext i
  have he : (∃ k, s ∈ A.band k ∧ a k = i) ↔ a j = i :=
    ⟨fun ⟨k,hk,ha⟩ => (congrArg a (A.unique hs hk)).trans ha,fun h => ⟨_,hs,h⟩⟩
  by_cases hi : a j = i <;> simp [pulses,he,onField,shiftSource,staticSource,hi]

def pulseControls : {m : ℕ} → (Fin m → κ) → ℕ → κ → ℝ
  | 0, _ => 0
  | m+1, a => Function.update
      (Function.update (pulseControls (fun j : Fin m => a j.castSucc)) (2*m+1) 0)
      (2*m+2) (onField (a (Fin.last m)))

theorem pulseControls_initial (a : Fin n → κ) : pulseControls a 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pulseControls,ih]

theorem Arcs.plan (A : Arcs n) (a : Fin n → κ) :
    ∃ u : Angles (2*n), Segments (pulses A a) (pulseControls a) u ∧ A.Terminal (∑ j, u j) := by
  induction n with
  | zero =>
    refine ⟨0,trivial,by simp,by simp,fun j => Fin.elim0 j,?_⟩
    exact fun _ hs _ => by simpa
  | succ n ih =>
    obtain ⟨u,hp,ht⟩ := ih A.init (fun j => a j.castSucc)
    obtain ⟨x,y,hx,hy,hin,hout,he⟩ := ht.extend
    have h₁ := hp.congr (q := pulses A a) (d := pulseControls (fun j : Fin n => a j.castSucc))
      (fun s hs => A.pulses_init a (fun hj => hs.2.not_ge (hx.trans (hout hj).1)))
      (fun _ => rfl)
    have h₂ := h₁.append (v := 0) (sub_nonneg.mpr hx) (fun s hs =>
      Arcs.pulses_gap a ht hout (by rwa [add_sub_cancel] at hs))
    have h₃ := h₂.append (v := onField (a (Fin.last n))) (sub_nonneg.mpr hy)
      (fun s hs => pulses_on A a (hin (by
        rw [duration_appendTime,add_sub_cancel,add_sub_cancel] at hs
        exact hs)))
    refine ⟨_,h₃,?_⟩
    change A.Terminal (∑ j : Fin (2*n+1+1),
      appendTime (appendTime u (x - ∑ j, u j)) (y-x) j)
    rw [duration_appendTime,duration_appendTime,add_sub_cancel,add_sub_cancel]
    exact he

end Quench.Protocol
end
