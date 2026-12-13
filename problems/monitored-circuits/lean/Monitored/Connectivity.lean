module

public import Monitored.Bonds

/-!
# Connections when some wires are deleted

A walk may use either orientation of a wire. The last exit from
a short-bond cluster leaves a fresh connection that uses neither the
exit bond nor any bond incident to the cluster.
-/

@[expose] public section
noncomputable section

open Finset Monitored.Bonds

namespace Monitored.Wiring

variable {V E : Type*} (G : Wiring V E)

abbrev Dart (E : Type*) := E × Bool

def src (d : Dart E) : V := if d.2 then G.a d.1 else G.b d.1
def dst (d : Dart E) : V := if d.2 then G.b d.1 else G.a d.1

def reverse (d : Dart E) : Dart E := (d.1, !d.2)

@[simp]
theorem src_rev (d : Dart E) : G.src (reverse d) = G.dst d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp]
theorem dst_rev (d : Dart E) : G.dst (reverse d) = G.src d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

inductive Reach (w : E → Prop) (A : Set V) : V → Prop where
  | start {v} (hv : v ∈ A) : Reach w A v
  | step (d : Dart E) (h : Reach w A (G.src d)) (he : w d.1) : Reach w A (G.dst d)

def Cross (w : E → Prop) (A B : Set V) : Prop := ∃ v ∈ B, G.Reach w A v

variable {G} {w w' : E → Prop} {A B : Set V} {v z : V}

theorem Reach.mono (h : G.Reach w A v) (hw : ∀ e, w e → w' e) : G.Reach w' A v := by
  induction h with
  | start h => exact .start h
  | step d _ he ih => exact .step d ih (hw _ he)

theorem Cross.mono (h : G.Cross w A B) (hw : ∀ e, w e → w' e) : G.Cross w' A B := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, h.mono hw⟩

theorem Reach.join (h : G.Reach w A v) (h' : G.Reach w {v} z) : G.Reach w A z := by
  induction h' with
  | start hv => exact (Set.mem_singleton_iff.mp hv).symm ▸ h
  | step d _ he ih => exact .step d ih he

theorem Reach.symm (h : G.Reach w {z} v) : G.Reach w {v} z := by
  induction h with
  | start h => exact .start (Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp h).symm)
  | step d _ he ih =>
    have h' : G.Reach w {G.dst d} (G.src d) := by
      rw [← G.dst_rev d]
      exact .step _ (.start (by simp)) he
    exact h'.join ih

theorem Reach.some_source (h : G.Reach w A v) : ∃ u ∈ A, G.Reach w {u} v := by
  induction h with
  | start hv => exact ⟨_, hv, .start (Set.mem_singleton _)⟩
  | step d _ he ih =>
    obtain ⟨u, hu, h'⟩ := ih
    exact ⟨u, hu, .step d h' he⟩

theorem Cross.symm (h : G.Cross w A B) : G.Cross w B A := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, h'⟩ := h.some_source
  exact ⟨u, hu, (Reach.start hv).join h'.symm⟩

variable (G)

theorem width_pos_iff [Fintype V] [DecidableEq V] [Fintype E] :
    0 < G.width ↔ G.Reach (fun _ => True) {G.input} G.output := by
  classical
  constructor
  · intro h
    by_contra hn
    let S := univ.filter (G.Reach (fun _ => True) {G.input})
    have hs (v : V) : v ∈ S ↔ G.Reach (fun _ => True) {G.input} v := by simp [S]
    have hS : G.IsCut S := ⟨(hs _).mpr (.start (Set.mem_singleton _)), mt (hs _).mp hn⟩
    have he (e : E) : G.a e ∈ S ↔ G.b e ∈ S := by
      rw [hs, hs]
      exact ⟨fun h => .step (e, true) h trivial, fun h => .step (e, false) h trivial⟩
    have hz : G.cut S = ∅ := by
      ext e
      simp [cut, he e]
    have := G.width_le hS
    rw [hz, card_empty] at this
    omega
  · intro h
    obtain ⟨S, hS, hs⟩ := G.exists_optimal_cut
    by_contra! hn
    have he (d : Dart E) : G.src d ∈ S → G.dst d ∈ S := by
      have hh : d.1 ∉ G.cut S := by
        rw [card_eq_zero.mp (hs.trans (Nat.eq_zero_of_le_zero hn))]
        simp
      rcases d with ⟨e, b⟩
      simp [cut] at hh
      cases b <;> simp [src, dst, hh]
    have hr (v : V) (hv : G.Reach (fun _ => True) {G.input} v) : v ∈ S := by
      induction hv with
      | start h => exact (Set.mem_singleton_iff.mp h).symm ▸ hS.1
      | step d _ _ ih => exact he d ih
    exact hS.2 (hr _ h)

def short (J : E → Prop) (x : Sample E) : E → Prop := fun e => x e = true ∧ ¬J e

def allOpen (x : Sample E) : E → Prop := fun e => x e = true

def Touch (S : V → Prop) (e : E) : Prop := S (G.a e) ∨ S (G.b e)

theorem touch_dart (S : V → Prop) (d : Dart E) :
    G.Touch S d.1 ↔ S (G.src d) ∨ S (G.dst d) := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [Touch, src, dst, or_comm]

def explored (J : E → Prop) (A : Set V) (x : Sample E) (e : E) : Prop :=
  ¬J e ∧ G.Touch (G.Reach (short J x) A) e

theorem cluster_fixed (J : E → Prop) (A : Set V) (x y : Sample E) :
    G.Reach (short J (keep (G.explored J A x) x y)) A = G.Reach (short J x) A := by
  funext v
  apply propext
  constructor
  · intro h
    induction h with
    | start h => exact .start h
    | step d _ he ih =>
      have hu := keep_of x y (e := d.1) (S := G.explored J A x)
        ⟨he.2, (G.touch_dart _ d).mpr (Or.inl ih)⟩
      exact .step d ih ⟨hu.symm.trans he.1, he.2⟩
  · intro h
    induction h with
    | start h => exact .start h
    | step d hv he ih =>
      have hu := keep_of x y (e := d.1) (S := G.explored J A x)
        ⟨he.2, (G.touch_dart _ d).mpr (Or.inl hv)⟩
      exact .step d ih ⟨hu.trans he.1, he.2⟩

theorem stable (J : E → Prop) (A : Set V) (x y : Sample E) :
    G.explored J A (keep (G.explored J A x) x y) = G.explored J A x := by
  funext e
  exact congrArg (fun S => ¬J e ∧ G.Touch S e) (G.cluster_fixed J A x y)

def without (e : E) (x : Sample E) : E → Prop := fun j => x j = true ∧ j ≠ e

theorem last_exit (J : E → Prop) (A : Set V) (x y : Sample E)
    {v : V} (h : G.Reach (allOpen x) A v) :
    G.Reach (short J x) A v ∨
      ∃ d : Dart E, J d.1 ∧ x d.1 = true ∧ G.Reach (short J x) A (G.src d) ∧
        G.Reach (without d.1 (keep (G.explored J A x) y x)) {G.dst d} v := by
  induction h with
  | start h => exact Or.inl (.start h)
  | step d h he ih =>
    by_cases ht : G.Reach (short J x) A (G.dst d)
    · exact Or.inl ht
    right
    by_cases hs : G.Reach (short J x) A (G.src d)
    · have hj : J d.1 := by
        by_contra hn
        exact ht (.step d hs ⟨he, hn⟩)
      exact ⟨d, hj, he, hs, .start (Set.mem_singleton _)⟩
    obtain ⟨e, hj, ho, ha, hv⟩ := ih.resolve_left hs
    have hf : ¬G.Touch (G.Reach (short J x) A) d.1 :=
      mt (G.touch_dart _ d).mp (not_or.mpr ⟨hs, ht⟩)
    have hne : d.1 ≠ e.1 := by
      intro hde
      apply hf
      rw [hde, G.touch_dart _ e]
      exact Or.inl ha
    exact ⟨e, hj, ho, ha, .step d hv
      ⟨(keep_of_not _ _ (fun h => hf h.2)).trans he, hne⟩⟩

theorem crossing_exit (J : E → Prop) (A B : Set V) (x y : Sample E)
    (h : G.Cross (allOpen x) A B ∧ ¬G.Cross (short J x) A B) :
    ∃ d : Dart E,
      (J d.1 ∧ G.Reach (short J (keep (G.explored J A x) x y)) A (G.src d)) ∧
      ((keep (G.explored J A x) y x d.1 = true) ∧
        G.Cross (without d.1 (keep (G.explored J A x) y x)) {G.dst d} B) := by
  obtain ⟨⟨v, hv, hx⟩, hn⟩ := h
  obtain ⟨d,hj,ho,ha,hb⟩ := (G.last_exit J A x y hx).resolve_left
    (fun hs => hn ⟨v,hv,hs⟩)
  exact ⟨d, ⟨hj, by rw [G.cluster_fixed]; exact ha⟩,
    (keep_of_not _ _ (fun h => h.1 hj)).trans ho, v, hv, hb⟩

theorem single_jump (J : E → Prop) (A B : Set V) (x : Sample E) (d : Dart E)
    (ha : G.Reach (short J x) A (G.src d))
    (hb : G.Cross (short J x) {G.dst d} B)
    (ho : x d.1 = true) : G.Cross (allOpen x) A B := by
  obtain ⟨v,hv,h⟩ := hb
  exact ⟨v, hv, (Reach.step d (ha.mono (fun _ h => h.1)) ho).join (h.mono (fun _ h => h.1))⟩

variable [Fintype E] [DecidableEq E] (P : Bonds E) (J : E → Prop)

def crossing (A B : Set V) := P.prob fun x => G.Cross (allOpen x) A B

def original (A B : Set V) := P.prob fun x => G.Cross (short J x) A B

def gain (A B : Set V) := G.crossing P A B - G.original P J A B

def arm (A : Set V) (z : V) := P.prob fun x => G.Reach (short J x) A z

def rate (P : Bonds E) (J : E → Prop) (e : E) : ℝ := flag (J e) * P.p e

theorem gain_eq (A B : Set V) : G.gain P J A B =
    P.prob (fun x => G.Cross (allOpen x) A B ∧ ¬G.Cross (short J x) A B) := by
  unfold gain crossing original Bonds.prob
  rw [← P.avg_sub]
  congr 1
  funext x
  by_cases h : G.Cross (short J x) A B
  · have h' : G.Cross (allOpen x) A B := h.mono (fun _ h => h.1)
    rw [flag_true h', flag_true h, flag_false (fun e => e.2 h), sub_self]
  · simp only [flag_false h, sub_zero, and_iff_left h]

theorem gain_nonneg (A B : Set V) : 0 ≤ G.gain P J A B := by
  rw [G.gain_eq]
  exact P.prob_nonneg _

theorem gain_le_one (A B : Set V) : G.gain P J A B ≤ 1 := by
  rw [G.gain_eq]
  exact P.prob_le_one _

theorem arm_symm (x y : V) : G.arm P J {x} y = G.arm P J {y} x := by
  unfold arm
  congr 1
  funext t
  exact propext ⟨Reach.symm, Reach.symm⟩

theorem original_singleton (B : Set V) (x : V) :
    G.original P J {x} B = G.arm P J B x := by
  unfold arm original
  congr 1
  funext t
  have h : G.Cross (short J t) {x} B ↔ G.Cross (short J t) B {x} :=
    ⟨Cross.symm, Cross.symm⟩
  simp [h, show G.Cross (short J t) B {x} = G.Reach (short J t) B x by simp [Cross]]

theorem last_bond (B : Set V) (d : Dart E) :
    P.prob (fun x => x d.1 = true ∧ G.Cross (without d.1 x) {G.dst d} B) ≤
       G.crossing P {G.dst d} B * P.p d.1 := by
  let F := fun x => G.Cross (without d.1 x) {G.dst d} B
  have hf (x y : Sample E) (he : ∀ e, e ≠ d.1 → x e = y e) :
      flag (F x) = flag (F y) := by
    have heq : without d.1 x = without d.1 y := by
      funext e
      by_cases h : e = d.1
      · simp [without, h]
      · simp [without, h, he e h]
    simp [F, heq]
  have hm : P.prob F ≤ G.crossing P {G.dst d} B :=
    P.prob_mono (fun _ h => h.mono (fun _ h => h.1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (P.nonneg _))
  apply le_of_eq
  rw [Bonds.prob, Bonds.prob, ← P.independent_bit _ _ hf]
  congr 1
  funext x
  rw [flag_and, mul_comm]

/-- A finite cluster exploration estimate including paths with arbitrarily
many long bonds. The last factor is for the enhanced graph. -/
theorem gain_bound (A B : Set V) :
    G.gain P J A B ≤ ∑ d : Dart E,
      rate P J d.1 * G.arm P J A (G.src d) * G.crossing P {G.dst d} B := by
  rw [G.gain_eq]
  let L := fun d : Dart E => fun x => J d.1 ∧ G.Reach (short J x) A (G.src d)
  let R := fun d : Dart E => fun x => x d.1 = true ∧ G.Cross (without d.1 x) {G.dst d} B
  apply (P.refresh_union (G.stable J A) _ L R (G.crossing_exit J A B)).trans
  refine sum_le_sum fun d _ => ?_
  apply (mul_le_mul_of_nonneg_left (G.last_bond P B d) (P.prob_nonneg (L d))).trans_eq
  have hl : P.prob (L d) = flag (J d.1) * G.arm P J A (G.src d) := by
    simp only [Bonds.prob, L, flag_and, Bonds.avg_const_mul, arm]
  rw [hl, rate]
  ring

end Monitored.Wiring
