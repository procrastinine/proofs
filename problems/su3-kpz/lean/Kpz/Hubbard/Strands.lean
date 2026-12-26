import Kpz.Hubbard.StrandStep

/-!
# The spin strand of the first site

A closed path of states of a Hubbard chain, in which one electron at a time moves to a neighbouring site, joins the spins of the sites at different times to strands. The strand that contains
the first site at the start of the path has a total spin at the start that is either zero or the spin of the first site. The reversal of its spins maps closed paths to closed paths.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset

variable {k n : ℕ}

/-- The states of a chain at successive times. -/
abbrev Path (k n : ℕ) := Fin (n+1) → State k
/-- A site and a time. -/
abbrev Point (k n : ℕ) := Fin (k+1) × Fin (n+1)

/-- The time before or after a step. -/
def time (i : Fin n) (s : Bool) : Fin (n+1) := if s then i.succ else i.castSucc

/-- Two spins at a step that are joined, or a spin at the end of the path and the same spin at the start. -/
inductive Link (c : Path k n) : Point k n → Point k n → Prop
  | step (i : Fin n) {p q : Fin (k+1) × Bool} (h : Joined (c i.castSucc) (c i.succ) p q) : Link c (p.1,time i p.2) (q.1,time i q.2)
  | close (y : Fin (k+1)) : Link c (y,0) (y,Fin.last n)

open Classical in
/-- The spins that are joined to the first site at the start. -/
def strand (c : Path k n) (p : Point k n) : Bool := decide (Relation.EqvGen (Link c) (0,0) p)

theorem strand_start (c : Path k n) : strand c (0,0) = true := by
  classical
  exact decide_eq_true (.refl _)

theorem strand_link {c : Path k n} {p q : Point k n} (h : Link c p q) : strand c p = strand c q := by
  classical
  exact decide_eq_decide.mpr ⟨fun hp => hp.trans _ _ _ (.rel _ _ h),fun hq => hq.trans _ _ _ ((Relation.EqvGen.rel _ _ h).symm _ _)⟩

/-- A property that two linked points share is valid on the strand if it is valid at the start. -/
theorem strand_induction {c : Path k n} {Q : Point k n → Prop} (h₀ : Q (0,0)) (h : ∀ p q, Link c p q → strand c p = true → (Q p ↔ Q q)) {p : Point k n} (hp : strand c p = true) : Q p := by
  classical
  have key : ∀ p q, Relation.EqvGen (Link c) p q → ((strand c p = true ∧ Q p) ↔ (strand c q = true ∧ Q q)) := by
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      have hs := strand_link hpq
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨hs ▸ h₁,(h p q hpq h₁).mp h₂⟩
      · rintro ⟨h₁,h₂⟩
        have h₃ := hs.trans h₁
        exact ⟨h₃,(h p q hpq h₃).mpr h₂⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ((key _ _ (of_decide_eq_true hp)).mp ⟨strand_start c,h₀⟩).2

theorem strand_closed (c : Path k n) (i : Fin n) : Closed (c i.castSucc) (c i.succ) fun p => strand c (p.1,time i p.2) := fun _ _ h => strand_link (.step i h)

/-- In every step the state is unchanged or one electron moves. -/
def Allowed (c : Path k n) : Prop := ∀ i : Fin n, c i.castSucc = c i.succ ∨ ∃ x, HopAt x (c i.castSucc) (c i.succ)

theorem beside_time (c : Path k n) (i : Fin n) (s : Bool) : beside (c i.castSucc) (c i.succ) s = c (time i s) := by cases s <;> rfl

/-- Twice the spin of the strand on the left of one of its points, plus the spin at this point, is the spin of the first site at the start. -/
theorem strand_middle {c : Path k n} (h : Allowed c) (hc : c 0 = c (Fin.last n)) {p : Point k n} (hp : strand c p = true) :
    middle (fun y => strand c (y,p.2)) (c p.2) p.1 = twiceSpin (c 0 0) := by
  refine strand_induction (c:=c) (Q:=fun p => middle (fun y => strand c (y,p.2)) (c p.2) p.1 = twiceSpin (c 0 0)) ?_ (fun p q hl hs => ?_) hp
  · have h₀ : leftSum (fun z => part (strand c (z,0)) (c 0 z)) 0 = 0 := sum_eq_zero fun z _ => ite_eq_right (Fin.not_lt_zero z)
    change 2*leftSum (fun z => part (strand c (z,0)) (c 0 z)) 0+_ = _
    rw [h₀,mul_zero,zero_add]
  · have e : middle (fun y => strand c (y,p.2)) (c p.2) p.1 = middle (fun y => strand c (y,q.2)) (c q.2) q.1 := by
      cases hl with
      | @step i p q hj =>
        have hF := strand_closed c i
        change middle (fun y => strand c (y,time i p.2)) (c (time i p.2)) p.1 = middle (fun y => strand c (y,time i q.2)) (c (time i q.2)) q.1
        rw [← beside_time c i p.2,← beside_time c i q.2]
        rcases h i with he | ⟨x,hx⟩
        · rw [← he] at hj hF ⊢
          exact middle_same hF hj
        · exact middle_hop hx hF hj hs
      | close y =>
        have hs' : (fun z => strand c (z,0)) = fun z => strand c (z,Fin.last n) := funext fun z => strand_link (.close z)
        change middle (fun z => strand c (z,0)) (c 0) y = middle (fun z => strand c (z,Fin.last n)) (c (Fin.last n)) y
        rw [hs',hc]
    rw [e]

/-- Twice the spin of the strand at the start. -/
def strandSpin (c : Path k n) : ℤ := ∑ y, part (strand c (y,0)) (c 0 y)

theorem sum_left (t : Fin (k+1) → ℤ) (y : Fin (k+1)) (h : ∀ z, y < z → t z = 0) : ∑ z, t z = leftSum t y+t y := by
  have hz : ∀ z, t z = (if z < y then t z else 0)+if z = y then t z else 0 := fun z => by
    rcases lt_trichotomy z y with hh | hh | hh
    · rw [ite_eq_left hh,ite_eq_right hh.ne,add_zero]
    · rw [ite_eq_right hh.not_lt,ite_eq_left hh,zero_add]
    · rw [ite_eq_right hh.not_gt,ite_eq_right hh.ne',h z hh,add_zero]
  rw [sum_congr rfl fun z _ => hz z,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  rfl

theorem single_spin {p : Fin 4} (h : Single p) : twiceSpin p = 1 ∨ twiceSpin p = -1 := by revert p; decide
theorem pair_spin {p : Fin 4} (h : ¬Single p) : twiceSpin p = 0 := by revert p; decide

/-- The spin of the strand is zero or has the sign of the spin of the first site. -/
theorem strand_nonneg {c : Path k n} (h : Allowed c) (hc : c 0 = c (Fin.last n)) : 0 ≤ twiceSpin (c 0 0)*strandSpin c := by
  by_cases h₀ : Single (c 0 0)
  · let A : Finset (Fin (k+1)) := univ.filter fun y => strand c (y,0) = true ∧ Single (c 0 y)
    have hA : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,strand_start c,h₀⟩⟩
    obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp (A.max'_mem hA)
    let y := A.max' hA
    have ht : ∀ z, y < z → part (strand c (z,0)) (c 0 z) = 0 := fun z hz => by
      by_cases hs : Single (c 0 z)
      · by_cases hg : strand c (z,0) = true
        · exact (hz.not_ge (A.le_max' z (mem_filter.mpr ⟨mem_univ _,hg,hs⟩))).elim
        · rw [part,ite_eq_right hg]
      · exact part_pair hs _
    have hm := strand_middle h hc hy₁
    have hp : part (strand c (y,0)) (c 0 y) = twiceSpin (c 0 y) := ite_eq_left hy₁
    change 2*leftSum (fun z => part (strand c (z,0)) (c 0 z)) y+twiceSpin (c 0 y) = _ at hm
    rw [strandSpin,sum_left _ y ht,hp]
    rcases single_spin h₀ with e₀ | e₀ <;> rcases single_spin (p:=c 0 y) hy₂ with e | e <;> rw [e₀,e] at hm <;> rw [e₀,e] <;> omega
  · rw [pair_spin h₀,zero_mul]

/-- If the first site does not change, the strand consists of this site alone. -/
theorem strand_first {c : Path k n} (h : ∀ i : Fin n, c i.castSucc 0 = c i.succ 0) {p : Point k n} (hp : strand c p = true) : p.1 = 0 := by
  refine strand_induction (c:=c) (Q:=fun p => p.1 = 0) rfl (fun p q hl _ => ?_) hp
  cases hl with
  | @step i p q hj =>
    have hi := h i
    cases hj with
    | stay y h₁ h₂ => exact Iff.rfl
    | right x h₁ h₂ h₃ h₄ => exact ⟨fun hx => (h₄ (by change x.castSucc = 0 at hx; rw [hx] at h₁ ⊢; rwa [← hi])).elim,fun hx => (Fin.succ_ne_zero x hx).elim⟩
    | left x h₁ h₂ h₃ h₄ => exact ⟨fun hx => (Fin.succ_ne_zero x hx).elim,fun hx => (h₃ (by change x.castSucc = 0 at hx; rw [hx] at h₂ ⊢; rwa [hi])).elim⟩
    | join x h₁ h₂ h₃ h₄ => exact ⟨fun hx => (h₃ (by change x.castSucc = 0 at hx; rw [hx] at h₁ ⊢; rwa [← hi])).elim,fun hx => (Fin.succ_ne_zero x hx).elim⟩
    | split x h₁ h₂ h₃ h₄ => exact ⟨fun hx => (h₁ (by change x.castSucc = 0 at hx; rw [hx] at h₃ ⊢; rwa [hi])).elim,fun hx => (Fin.succ_ne_zero x hx).elim⟩
  | close y => exact Iff.rfl

theorem strand_line {c : Path k n} (h : ∀ i : Fin n, c i.castSucc 0 = c i.succ 0) (h₀ : Single (c 0 0)) : twiceSpin (c 0 0)*strandSpin c = 1 := by
  have hs : strandSpin c = twiceSpin (c 0 0) := by
    rw [strandSpin,sum_eq_single 0 (fun y _ hy => ?_) (fun hh => (hh (mem_univ _)).elim),strand_start]
    · rfl
    · by_cases hg : strand c (y,0) = true
      · exact (hy (strand_first h hg)).elim
      · rw [part,ite_eq_right hg]
  rw [hs]
  rcases single_spin h₀ with e | e <;> rw [e] <;> rfl

/-- The path with the spins of the strand reversed. -/
def turnStrand (c : Path k n) : Path k n := fun i => reversed (fun y => strand c (y,i)) (c i)

theorem Joined.congr {a b a' b' : State k} (h : ∀ y, Single (a' y) ↔ Single (a y)) (h' : ∀ y, Single (b' y) ↔ Single (b y)) {p q : Fin (k+1) × Bool} (hj : Joined a b p q) : Joined a' b' p q := by
  cases hj with
  | stay y h₁ h₂ => exact .stay y ((h _).mpr h₁) ((h' _).mpr h₂)
  | right x h₁ h₂ h₃ h₄ => exact .right x ((h _).mpr h₁) ((h' _).mpr h₂) (mt (h _).mp h₃) (mt (h' _).mp h₄)
  | left x h₁ h₂ h₃ h₄ => exact .left x ((h _).mpr h₁) ((h' _).mpr h₂) (mt (h _).mp h₃) (mt (h' _).mp h₄)
  | join x h₁ h₂ h₃ h₄ => exact .join x ((h _).mpr h₁) ((h _).mpr h₂) (mt (h' _).mp h₃) (mt (h' _).mp h₄)
  | split x h₁ h₂ h₃ h₄ => exact .split x (mt (h _).mp h₁) (mt (h _).mp h₂) ((h' _).mpr h₃) ((h' _).mpr h₄)

theorem Link.congr {c c' : Path k n} (h : ∀ i y, Single (c' i y) ↔ Single (c i y)) {p q : Point k n} (hl : Link c p q) : Link c' p q := by
  cases hl with
  | step i hj => exact .step i (hj.congr (h _) (h _))
  | close y => exact .close y

theorem strand_turn (c : Path k n) : strand (turnStrand c) = strand c := by
  classical
  have h : ∀ i y, Single (turnStrand c i y) ↔ Single (c i y) := fun i y => turn_single _ _
  have hl : Link (turnStrand c) = Link c := funext fun p => funext fun q => propext ⟨fun hh => hh.congr fun i y => (h i y).symm,fun hh => hh.congr h⟩
  funext p
  rw [strand,strand,hl]

theorem turnStrand_involutive : Function.Involutive (turnStrand (k:=k) (n:=n)) := fun c => by
  funext i y
  change turnIf (strand (turnStrand c) (y,i)) (turnIf (strand c (y,i)) (c i y)) = c i y
  rw [strand_turn,turn_turn]

theorem turnStrand_closed {c : Path k n} (h : c 0 = c (Fin.last n)) : turnStrand c 0 = turnStrand c (Fin.last n) := by
  funext y
  change turnIf (strand c (y,0)) (c 0 y) = turnIf (strand c (y,Fin.last n)) (c (Fin.last n) y)
  rw [strand_link (.close y),h]

/-- Twice the spin of a state. -/
def stateSpin (a : State k) : ℤ := ∑ y, twiceSpin (a y)

theorem turn_total (c : Path k n) : stateSpin (turnStrand c 0) = stateSpin (c 0)-2*strandSpin c := by
  rw [stateSpin,stateSpin,strandSpin,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => turn_spin _ _

theorem turn_first (c : Path k n) : twiceSpin (turnStrand c 0 0) = -twiceSpin (c 0 0) := by
  change twiceSpin (turnIf (strand c (0,0)) (c 0 0)) = _
  rw [strand_start]
  generalize c 0 0 = p
  revert p
  decide

end Kpz.Hubbard
