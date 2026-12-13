module

public import Mbl.Heisenberg.Trees.Scale

/-!
# Encoding the positions of attachments

For consecutive attachments with the same scale and residue we record
the distance between their principal left endpoints. At the start of
each such run we measure the distance from the right edge of the current
interval. The order of rotations makes all these distances nonnegative.

We charge a distance d at scale r an additional d/(r+1)³ units. This
covers the binary digits beyond a fixed multiple of the digits of r.
To bound the total charge, place all residues of scale r in the interval
between 100r/(r+1) and 100(r+1)/(r+2). Consecutive residues are separated
by 1/(r+1)³. Changing scale or residue pays for a new run, whereas within
one run the distances telescope.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

variable {b : Grid} {I J K : Span}

lemma Span.Valid.residue (h : I.Valid b) :
    0 ≤ I.residue ∧ I.residue < 84*(I.len : ℤ) := by
  have := h.len_pos
  have hp : (0 : ℤ) < (4 + 4*R) * I.len := by unfold R; omega
  exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

namespace Tree

variable {T X Y : Tree b}

def start : Span := ⟨0,-1⟩

def sameBand (I J : Span) : Prop := I.len = J.len ∧ I.residue = J.residue

instance (I J : Span) : Decidable (sameBand I J) := by
  unfold sameBand
  infer_instance

def anchor (prev I K : Span) := if sameBand I prev then prev.lo else K.hi

def distance (prev I K : Span) := (anchor prev I K - I.lo).toNat

lemma anchor_ge {prev : Span} (hi : I.Valid b) (hk : I.Within K)
    (hp : prev = start ∨ I.Precedes prev) :
    I.lo ≤ anchor prev I K := by
  by_cases hs : sameBand I prev
  · rw [anchor,ite_eq_left hs]
    rcases hs with ⟨hs,ht⟩
    rcases hp with rfl | hp
    · have := hi.len_pos
      have : start.len = 0 := rfl
      omega
    · unfold Span.Precedes at hp
      omega
  · rw [anchor,ite_eq_right hs]
    exact hi.2.1.trans hk.2

def baseRate (r : ℕ) : ℝ := 100 * r / ((r:ℝ)+1)

def stepRate (r : ℕ) : ℝ := 1 / ((r:ℝ)+1)^3

def rate (I : Span) := baseRate I.len + I.residue * stepRate I.len

def mass (T : Tree b) : ℝ := 121 * T.weight

lemma baseRate_nonneg (r : ℕ) : 0 ≤ baseRate r := by
  unfold baseRate
  positivity

lemma stepRate_pos (r : ℕ) : 0 < stepRate r := by
  unfold stepRate
  positivity

lemma baseRate_le (r : ℕ) : baseRate r ≤ 100 := by
  unfold baseRate
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma baseRate_mono {r s : ℕ} (hrs : r ≤ s) : baseRate r ≤ baseRate s := by
  unfold baseRate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (r:ℝ) ≤ s by exact_mod_cast hrs]

lemma baseRate_le_rate (hi : I.Valid b) : baseRate I.len ≤ rate I := by
  exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hi.residue.1) (stepRate_pos _).le)

lemma rate_nonneg (hi : I.Valid b) : 0 ≤ rate I :=
  (baseRate_nonneg _).trans (baseRate_le_rate hi)

lemma rate_succ (hi : I.Valid b) : rate I + stepRate I.len ≤ baseRate (I.len+1) := by
  have hh : (I.residue:ℝ) + 1 ≤ 84 * I.len := by
    exact_mod_cast (show I.residue + 1 ≤ 84*(I.len:ℤ) by have := hi.residue.2; omega)
  have h : I.residue * stepRate I.len + stepRate I.len ≤
      84 * I.len * stepRate I.len := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right hh (stepRate_pos _).le
  rw [rate,add_assoc]
  apply (add_le_add_right h _).trans
  unfold baseRate stepRate
  push_cast
  field_simp
  nlinarith

lemma rate_lt_scale (hi : I.Valid b) {r : ℕ} (h : I.len < r) :
    rate I + stepRate I.len ≤ baseRate r :=
  (rate_succ hi).trans (baseRate_mono h)

lemma rate_prev (hi : I.Valid b) (hj : J.Valid b)
    (hp : I.Precedes J) (hd : ¬ sameBand I J) :
    rate I + stepRate I.len ≤ rate J := by
  rcases hp with h | ⟨he,ho⟩
  · exact (rate_lt_scale hi h).trans (baseRate_le_rate hj)
  have hr : (I.residue:ℝ)+1 ≤ J.residue := by
    exact_mod_cast (show I.residue + 1 ≤ J.residue by unfold sameBand at hd; omega)
  unfold rate
  rw [he,add_assoc,← add_one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hr (stepRate_pos _).le) _

lemma Coded.mass_width (h : T.Coded) : (T.span.hi:ℝ) - T.span.lo ≤ T.mass := by
  have hw := h.width
  unfold Span.len R at hw
  have hw' : T.span.hi - T.span.lo ≤ 121 * (T.weight:ℤ) := by omega
  unfold mass
  exact_mod_cast hw'

lemma mass_nonneg (T : Tree b) : 0 ≤ T.mass := by unfold mass; positivity

def budget (prev : Span) (T : Tree b) : ℝ :=
  if T.isInv then baseRate T.principal.len * T.mass
  else if T.step.len = 0 then 0
  else rate T.step * T.mass +
       ((anchor prev T.step T.span : ℝ) - T.span.lo) * stepRate T.step.len

lemma Coded.step_valid (h : T.Coded) (hne : T.step.len ≠ 0) :
    T.step.Valid b ∧ T.step.Within T.span := by
  cases h with
  | @comm X Y _ hx =>
    exact ⟨hx.principal_valid,hx.principal.trans (X.span.within_join_left Y.span)⟩
  | _ => exact (hne rfl).elim

lemma Coded.budget_start (h : T.Coded) (hr : T.isInv = false) (hne : T.step.len ≠ 0) :
    budget start T ≤ (rate T.step + stepRate T.step.len) * T.mass := by
  have hd : ¬ sameBand T.step start := fun he => hne he.1
  rw [budget,ite_eq_right (by simp [hr]),ite_eq_right hne,anchor,ite_eq_right hd,add_mul]
  have hw := mul_le_mul_of_nonneg_right h.mass_width (stepRate_pos T.step.len).le
  linarith

lemma Coded.budget_before (h : T.Coded) (hr : T.isInv = false) {r : ℕ}
    (he : T.step.len < r) : budget start T ≤ baseRate r * T.mass := by
  by_cases hz : T.step.len = 0
  · rw [budget,ite_eq_right (by simp [hr]),ite_eq_left hz]
    exact mul_nonneg (baseRate_nonneg r) T.mass_nonneg
  exact (h.budget_start hr hz).trans
    (mul_le_mul_of_nonneg_right (rate_lt_scale (h.step_valid hz).1 he) T.mass_nonneg)

lemma Coded.budget_prev (h : T.Coded) (hr : T.isInv = false) (hi : I.Valid b)
    (hp : T.step.Precedes I) (ht : T.span.Within K) (hk : I.Within K) :
    budget I T ≤ rate I * T.mass + ((I.lo:ℝ) - K.lo) * stepRate I.len := by
  have hnon : 0 ≤ ((I.lo:ℝ) - K.lo) * stepRate I.len :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.1)) (stepRate_pos _).le
  by_cases hz : T.step.len = 0
  · rw [budget,ite_eq_right (by simp [hr]),ite_eq_left hz]
    exact add_nonneg (mul_nonneg (rate_nonneg hi) T.mass_nonneg) hnon
  by_cases hs : sameBand T.step I
  · have he : rate T.step = rate I := by rw [rate,rate,hs.1,hs.2]
    rw [budget,ite_eq_right (by simp [hr]),ite_eq_right hz,anchor,ite_eq_left hs,he,hs.1]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (by exact_mod_cast ht.1) _) (stepRate_pos _).le) _
  · have ht' : budget I T = budget start T := by
      have hd : ¬ sameBand T.step start := fun he => hz he.1
      simp only [budget,anchor,ite_eq_right hs,ite_eq_right hd]
    rw [ht']
    exact ((h.budget_start hr hz).trans (mul_le_mul_of_nonneg_right
      (rate_prev (h.step_valid hz).1 hi hp hs) T.mass_nonneg)).trans
      (le_add_of_nonneg_right hnon)

def travel (prev : Span) : Tree b → ℕ
  | leaf .. | stop .. => 0
  | comm X Y _ =>
    travel start X + travel X.principal Y +
      distance prev X.principal (X.span.join Y.span) / (X.principal.len+1)^3
  | inv0 X .. => travel start X
  | inv1 X Y .. => travel start X + travel start Y
  | inv2 X Y Z .. => travel start X + travel start Y + travel start Z

lemma distance_le {prev : Span} (hi : I.Valid b) (hk : I.Within K)
    (hp : prev = start ∨ I.Precedes prev) :
    ((distance prev I K / (I.len+1)^3 : ℕ) : ℝ) ≤
      ((anchor prev I K : ℝ) - I.lo) * stepRate I.len := by
  have hd : (distance prev I K : ℝ) = (anchor prev I K : ℝ) - I.lo := by
    unfold distance
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (anchor_ge hi hk hp))
  rw [← hd,stepRate,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self _ _

lemma Coded.travel_comm {prev : Span} {o : Bool} (hx : X.Coded) (hy : Y.Coded)
    (hi : X.isInv = true) (hr : Y.isInv = false) (ho : Y.step.Precedes X.principal)
    (hp : prev = start ∨ X.principal.Precedes prev)
    (ihx : (travel start X : ℝ) ≤ budget start X)
    (ihy : (travel X.principal Y : ℝ) ≤ budget X.principal Y) :
    (travel prev (X.comm Y o) : ℝ) ≤ budget prev (X.comm Y o) := by
  have hv := hx.principal_valid
  have hn : X.principal.len ≠ 0 := by have := hv.len_pos; omega
  have hw := hx.principal.trans (X.span.within_join_left Y.span)
  rw [budget,ite_eq_left hi] at ihx
  have ha := ihx.trans (mul_le_mul_of_nonneg_right (baseRate_le_rate hv) X.mass_nonneg)
  have hb := ihy.trans (hy.budget_prev hr hv ho (X.span.within_join_right Y.span) hw)
  have hc := distance_le hv hw hp
  have hsum : (X.comm Y o).mass = X.mass + Y.mass := by simp [mass,weight,mul_add]
  rw [travel,Nat.cast_add,Nat.cast_add,budget,ite_eq_right (show (X.comm Y o).isInv ≠ true by simp [isInv]),
    ite_eq_right (show (X.comm Y o).step.len ≠ 0 from hn),hsum]
  change _ ≤ rate X.principal * (X.mass + Y.mass) +
    ((anchor prev X.principal (X.span.join Y.span) : ℝ) - (X.span.join Y.span).lo) *
      stepRate X.principal.len
  linarith

lemma Coded.travel_bound_aux (h : T.Coded) (prev : Span)
    (hp : prev = start ∨ T.step.Precedes prev) :
    (travel prev T : ℝ) ≤ budget prev T := by
  induction h generalizing prev with
  | leaf => simp [budget,travel,isInv,step,Span.len]
  | @stop J P δ m _ _ _ _ _ =>
    cases m
    · simp [budget,travel,isInv,step,Span.len]
    · simp only [budget,travel,isInv,↓reduceIte,Nat.cast_zero]
      exact mul_nonneg (baseRate_nonneg _) (mass_nonneg _)
  | comm hx hy hi hr _ _ ho ihx ihy =>
    exact travel_comm hx hy hi hr ho hp (ihx _ (.inl rfl)) (ihy _ (.inr ho))
  | inv0 hx hm _ ihx =>
    exact (ihx _ (.inl rfl)).trans (hx.budget_before hm.regular hm.earlier)
  | inv1 hx hm hy ha _ ihx ihy =>
    have hx' := (ihx _ (.inl rfl)).trans (hx.budget_before hm.regular hm.earlier)
    have hy' := (ihy _ (.inl rfl)).trans
      (hy.budget_before ha.regular (hy.step_le.trans_lt ha.shorter))
    simp only [budget,isInv,Tree.principal,↓reduceIte,travel,Nat.cast_add,mass,weight,mul_add]
    simpa only [mass] using add_le_add hx' hy'
  | inv2 hx hm hy ha hz ha' _ ihx ihy ihz =>
    have hx' := (ihx _ (.inl rfl)).trans (hx.budget_before hm.regular hm.earlier)
    have hy' := (ihy _ (.inl rfl)).trans
      (hy.budget_before ha.regular (hy.step_le.trans_lt ha.shorter))
    have hz' := (ihz _ (.inl rfl)).trans
      (hz.budget_before ha'.regular (hz.step_le.trans_lt ha'.shorter))
    simp only [budget,isInv,Tree.principal,↓reduceIte,travel,Nat.cast_add,mass,weight,mul_add]
    simpa only [mass] using add_le_add (add_le_add hx' hy') hz'

theorem Coded.travel_bound (h : T.Coded) : travel start T ≤ 12100*T.weight := by
  have hd := h.travel_bound_aux start (.inl rfl)
  have hb : budget start T ≤ 100*T.mass := by
    cases hi : T.isInv with
    | true =>
      rw [budget,ite_eq_left hi]
      exact mul_le_mul_of_nonneg_right (baseRate_le _) T.mass_nonneg
    | false =>
      exact (h.budget_before hi (Nat.lt_succ_self _)).trans
        (mul_le_mul_of_nonneg_right (baseRate_le _) T.mass_nonneg)
  have hm : 100 * T.mass = ((12100*T.weight : ℕ) : ℝ) := by
    unfold mass
    push_cast
    ring
  exact_mod_cast (hd.trans hb).trans_eq hm

end Tree
end Mbl.Heisenberg.Rotation
