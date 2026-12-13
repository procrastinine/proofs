import Gacs.Wiring

/-!
# Update discrepancies on intermediate basis labels

An update that has not yet been written is predicted from the live inputs.
An output that has not yet been sampled is read on the live register.
Once the corresponding record is sealed we use the recorded letter instead.
These functions are used to assign diagonal weights to the quantum state.
-/

noncomputable section

namespace Gacs.Hybrid.Wiring

variable {X S Ω : Type*} {F : ℕ → Step X S} (w : Wiring X S Ω F) (ξ : X → S)

/-- Output of a write, taken from a live register up to the capture. -/
def proxy (t : ℕ) (x : X) (i : ℕ) (a : Ω) :=
  if w.sample t x < i then w.record t x a else w.live (t+1) x a

def args : ℕ → ℕ → Ω → X → S
  | 0, _, _ => ξ
  | t+1, i, a => fun x => w.proxy t x i a

def predicted (t : ℕ) (x : X) (i : ℕ) (a : Ω) :=
  if w.write t x < i then w.proxy t x i a else F t (fun y => w.live t y a) x

/-- No test starts before its stage. -/
def flags (i : ℕ) (a : Ω) : Set (ℕ × X) :=
  {p | w.active p.1 p.2 ∧ w.start p.1 ≤ i ∧
    w.predicted p.1 p.2 i a ≠ F p.1 (w.args ξ p.1 i a) p.2}

theorem not_flag_at_start {t : ℕ} (ht : 0 < t) (x : X) (a : Ω) :
    (t,x) ∉ w.flags ξ (w.start t) a := by
  rintro ⟨h,_,hbad⟩
  apply hbad
  rw [predicted, ite_eq_right (not_lt.mpr (w.writer _ _ h).1)]
  apply w.depends
  intro y hy
  cases t with
  | zero => omega
  | succ t =>
    have hc := w.closed _ _ h y hy
    simp only [args, proxy, ite_eq_right (not_lt.mpr (w.capture _ _ hc).1)]

theorem flags_zero {a : Ω} (ha : w.Starts ξ a) : w.flags ξ 0 a = ∅ := by
  ext p
  obtain ⟨t,x⟩ := p
  refine iff_of_false ?_ (Set.notMem_empty _)
  by_cases ht : t = 0
  · subst t
    rintro ⟨h,_,hbad⟩
    apply hbad
    rw [predicted, ite_eq_right (Nat.not_lt_zero _), args]
    exact w.depends _ _ _ _ (ha x h)
  · intro h
    have he : w.start t = 0 := Nat.eq_zero_of_le_zero h.2.1
    apply w.not_flag_at_start ξ (Nat.pos_of_ne_zero ht) x a
    rwa [he]

theorem proxy_final {t : ℕ} {x : X} (h : w.active t x) (a : Ω) :
    w.proxy t x w.n a = w.record t x a := by
  unfold proxy
  split
  · rfl
  · rename_i hn
    have he : w.sample t x = w.n := (w.capture _ _ h).2.elim
      (fun hl => (hn (hl.trans_le (w.stop _))).elim) And.left
    rw [w.final _ _ h he]

theorem flags_final (a : Ω) : w.flags ξ w.n a = violSetT F (w.history ξ a) := by
  classical
  ext ⟨t,x⟩
  rw [mem_violSetT]
  change (w.active t x ∧ w.start t ≤ w.n ∧ w.predicted t x w.n a ≠ F t (w.args ξ t w.n a) x) ↔ _
  by_cases h : w.active t x
  case neg => simp [h, history_succ]
  have he : F t (w.args ξ t w.n a) x = F t (w.history ξ a t) x := by
    apply w.depends
    intro y hy
    cases t with
    | zero => rfl
    | succ t =>
      have hc := w.closed _ _ h y hy
      simp only [args, w.proxy_final hc, w.history_record _ _ hc]
  rw [w.history_record _ _ h, he, predicted,
    ite_eq_left ((w.writer _ _ h).2.trans_le (w.stop _)), w.proxy_final h]
  simp [h, w.stop]

/-- During the interval after a write, preserve the symbol as long as the gate
is ideal or misses that site. -/
theorem proxy_next {t : ℕ} {x : X} {i : ℕ} {a b : Ω} {good : Prop}
    (h : w.active t x) (hi : i < w.n) (hw : w.write t x < i)
    (hl : w.Legal i a b good)
    (hg : i < w.start (t+2) → good ∨ ¬w.touch i x) :
    w.proxy t x (i+1) b = w.proxy t x i a := by
  have hc := w.capture _ _ h
  unfold proxy
  rcases lt_trichotomy (w.sample t x) i with hx|hx|hx
  · rw [ite_eq_left (by omega : w.sample t x < i+1), ite_eq_left hx]
    exact hl.sealed _ _ h hx
  · have hx' : w.sample t x < w.n := hx.trans_lt hi
    have hu : i < w.start (t+2) := by
      rw [← hx]
      exact hc.2.resolve_right (fun hh => hx'.ne hh.1)
    have ht : w.touch i x := hx ▸ w.readsHere t x h hx'
    rw [ite_eq_left (by omega : w.sample t x < i+1), ite_eq_right (not_lt.mpr hx.ge)]
    exact hl.copy _ _ h hx.symm ((hg hu).resolve_right (fun hn => hn ht))
  · have hu : i < w.start (t+2) := hx.trans_le (hc.2.elim le_of_lt
      (fun he => le_of_eq (he.1.trans he.2.symm)))
    rw [ite_eq_right (by omega : ¬w.sample t x < i+1), ite_eq_right (not_lt.mpr hx.le)]
    by_cases hy : i < w.start (t+1)
    · exact hl.store t x h ⟨(w.writer _ _ h).1.trans hw.le,hy⟩ hw (hg hu)
    · exact hl.hold _ _ ⟨le_of_not_gt hy,hu⟩ (hg hu)

theorem predicted_next {t : ℕ} {x : X} {i : ℕ} {a b : Ω} {good : Prop}
    (h : w.active t x) (hi : i < w.n) (ht : w.start t ≤ i)
    (hl : w.Legal i a b good) (hg : good ∨ i ∉ w.relevant (t,x)) :
    w.predicted t x (i+1) b = w.predicted t x i a := by
  have hu := w.writer t x h
  have hn (hh : i < w.start (t+1)) (y) (hy : y ∈ w.inputs t x) :
      good ∨ ¬w.touch i y := by
    exact hg.imp_right fun h' hiy =>
      h' (w.mem_relevant.mpr ⟨h,Or.inl ⟨⟨ht,hh⟩,y,hy,hiy⟩⟩)
  unfold predicted
  rcases lt_trichotomy (w.write t x) i with hw|hw|hw
  · rw [ite_eq_left (by omega : w.write t x < i+1), ite_eq_left hw]
    apply w.proxy_next h hi hw hl
    intro hk
    by_cases hh : i < w.start (t+1)
    · exact hn hh _ (w.center _ _)
    · exact hg.imp_right fun h' hix =>
        h' (w.mem_relevant.mpr ⟨h,Or.inr ⟨⟨le_of_not_gt hh,hk⟩,hix⟩⟩)
  · have ht' : w.touch i x := hw ▸ w.writesHere t x h
    have hd := (hn (hw ▸ hu.2) _ (w.center _ _)).resolve_right fun h' => h' ht'
    rw [ite_eq_left (by omega : w.write t x < i+1), ite_eq_right (not_lt.mpr hw.ge),
      proxy, ite_eq_right (not_lt.mpr ((show i < w.start (t+1) by omega).trans_le
        (w.capture _ _ h).1))]
    exact hl.compute _ _ h hw.symm hd
  · rw [ite_eq_right (not_lt.mpr hw), ite_eq_right (not_lt.mpr hw.le)]
    apply w.depends
    intro y hy
    exact hl.hold t y ⟨ht,hw.trans hu.2⟩ (hn (hw.trans hu.2) y hy)


/-- Test bits can change only at the operations incident to them. -/
theorem flags_next {p : ℕ × X} {i : ℕ} {a b : Ω} {good : Prop}
    (hi : i < w.n) (hl : w.Legal i a b good) (hg : good ∨ i ∉ w.relevant p) :
    p ∈ w.flags ξ (i+1) b ↔ p ∈ w.flags ξ i a := by
  obtain ⟨t,x⟩ := p
  by_cases h : w.active t x
  case neg => simp [flags,h]
  by_cases ht : w.start t ≤ i
  case neg =>
    by_cases he : w.start t = i+1
    · have hh := w.not_flag_at_start ξ (t := t) (by
        by_contra! hh
        have h₀ : t = 0 := by omega
        rw [h₀, w.first] at he
        omega) x b
      rw [he] at hh
      exact iff_of_false hh fun h' => ht h'.2.1
    · have hh : ¬w.start t ≤ i+1 := by omega
      simp [flags, ht, hh]
  have he : F t (w.args ξ t (i+1) b) x = F t (w.args ξ t i a) x := by
    apply w.depends
    intro y hy
    cases t with
    | zero => rfl
    | succ t =>
      have hc := w.closed _ _ h y hy
      simp only [args]
      apply w.proxy_next hc hi ((w.writer _ _ hc).2.trans_le ht) hl
      intro hk
      exact hg.imp_right fun h' hiy =>
        h' (w.mem_relevant.mpr ⟨h,Or.inl ⟨⟨ht,hk⟩,y,hy,hiy⟩⟩)
  simp [flags,h,ht,Nat.le_succ_of_le ht,he,w.predicted_next h hi ht hl hg]

end Gacs.Hybrid.Wiring
