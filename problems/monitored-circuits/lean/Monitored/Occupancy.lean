module

public import Monitored.Counts

/-!
# Repeated draws reduce count fluctuations

With probability b per box, a draw selects that box. With the
remaining probability it does nothing. We compare occupied counts,
including repeated hits, in convex order with independent flags.
The probabilities may differ from one draw to the next.
-/

@[expose] public section
noncomputable section

namespace Monitored.Row

variable {n : ℕ} {p q b : ℝ} {P : Dist} {f : ℕ → ℝ}

/-- The distribution is smaller in convex order than Bin(n,p). -/
structure Concentrated (n : ℕ) (p : ℝ) (P : Dist) : Prop extends Law P n where
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  mean : P value = n * p
  convex : ∀ f, ConvexTest n f → P f ≤ bin p n f

theorem concentrated_bin (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Concentrated n p (bin p n) :=
  ⟨bin_law hp hp' _, hp, hp', bin_mean _ _, fun _ _ => le_rfl⟩

theorem ConvexTest.trial (h : ConvexTest (n+1) f) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ConvexTest n (Row.trial p f) := by
  intro k hk
  rw [trial_diff, trial_diff]
  have h₁ := h k (by omega)
  have h₂ := h (k+1) (by omega)
  unfold Row.trial step
  rw [show diff (diff (diff f)) k = diff (diff f) (k+1) - diff (diff f) k from rfl]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') h₁, mul_nonneg hp h₂]

/-- A support line for the Bernstein polynomial of a convex test. -/
theorem bin_tangent (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ConvexTest (n+1) f) :
    bin p (n+1) f + (n+1:ℝ)*(q-p)*bin p n (diff f) ≤ bin q (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [bin_step p, bin_step q]
    simp only [bin_zero, Nat.cast_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [bin_succ q]
    apply le_trans _ (ih (h.trial hq hq'))
    have he : trial q f = trial p f + (q-p) • diff f := by
      ext k
      simp [trial, step]
      ring
    have hd : diff (trial q f) = trial p (diff f) + (q-p) • diff (diff f) := by
      rw [trial_diff]
      ext k
      simp [trial, step]
      ring
    rw [hd, he, map_add, map_smul, smul_eq_mul, map_add, map_smul, smul_eq_mul,
      ← bin_succ, ← bin_succ]
    have hn := (bin_law hp hp' n).pos (diff (diff f)) (fun k hk => h k (by omega))
    push_cast
    nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1)
      (sq_nonneg (q-p))) hn]

def fresh (n : ℕ) (b : ℝ) (k : ℕ) := ((n:ℝ) - k) * b

theorem fresh_bounds (hb : 0 ≤ b) (hb' : n * b ≤ 1) (k : ℕ) (hk : k ≤ n) :
    0 ≤ fresh n b k ∧ fresh n b k ≤ 1 := by
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  exact ⟨mul_nonneg (sub_nonneg.mpr hk') hb,
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k)) hb).trans hb'⟩

theorem ConvexTest.fresh (h : ConvexTest n f) (hb : 0 ≤ b) (hb' : n * b ≤ 1) :
    ConvexTest n (step (Row.fresh n b) f) := by
  intro k hk
  have he : diff (diff (step (Row.fresh n b) f)) k =
      (1 - Row.fresh n b k) * diff (diff f) k +
      Row.fresh n b (k+2) * diff (diff f) (k+1) := by
    simp [diff, step, Row.fresh]
    ring
  rw [he]
  refine add_nonneg
    (mul_nonneg (sub_nonneg.mpr (fresh_bounds hb hb' k (by omega)).2) (h k hk)) ?_
  rcases Nat.eq_or_lt_of_le hk with e | e
  · simp [e, Row.fresh]
  · exact mul_nonneg (fresh_bounds hb hb' _ hk).1 (h (k+1) e)

theorem Concentrated.hit (h : Concentrated (n+1) p P) (hb : 0 ≤ b)
    (hb' : (n+1:ℝ)*b ≤ 1) :
    Concentrated (n+1) (p + (1-p)*b) (push P (fresh (n+1) b)) := by
  have hb₁ : ((n+1:ℕ):ℝ) * b ≤ 1 := by simpa
  have hp := h.nonneg
  have hp' := h.le_one
  have hq : 0 ≤ p + (1-p)*b := add_nonneg hp (mul_nonneg (sub_nonneg.mpr hp') hb)
  have hq' : p + (1-p)*b ≤ 1 := by
    have hb₂ : b ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg n) hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hb₂)]
  refine ⟨h.toLaw.push _ le_rfl (fresh_bounds hb hb₁) ?_, hq, hq', ?_, ?_⟩
  · intro k _ hk
    simp [fresh, hk]
  · change P (step _ value) = _
    have he : step (fresh (n+1) b) value =
        value + b • ((fun _ : ℕ => (n+1:ℝ)) - value) := by
      ext k
      simp [step, fresh, value, diff]
      ring
    rw [he, map_add, map_smul, smul_eq_mul, map_sub, h.mean, h.const]
    push_cast
    ring
  · intro f hf
    refine (h.convex _ (hf.fresh hb hb₁)).trans (le_trans ?_
      (bin_tangent hp hp' hq hq' hf))
    have he : step (fresh (n+1) b) f =
        f + b • (fun k : ℕ => (n+1-(k:ℝ)) * diff f k) := by
      ext k
      simp [step, fresh]
      ring
    rw [he, map_add, map_smul, smul_eq_mul, bin_failure]
    exact le_of_eq (by ring)

/-- The head of the list is the last draw performed. -/
def occupied (n : ℕ) : List ℝ → Dist
  | [] => fixed 0
  | b :: L => push (occupied n L) (fresh n b)

def density (L : List ℝ) : ℝ := 1 - (L.map (fun x => 1-x)).prod

@[simp] theorem bin_probability_zero (n : ℕ) (f : ℕ → ℝ) : bin 0 n f = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bin_step, ih]

theorem concentrated_occupied (L : List ℝ)
    (hb : ∀ b ∈ L, 0 ≤ b ∧ (n+1:ℝ) * b ≤ 1) :
    Concentrated (n+1) (density L) (occupied (n+1) L) := by
  induction L with
  | nil =>
    rw [occupied, show density [] = 0 by simp [density]]
    exact ⟨fixed_law (Nat.zero_le _), le_rfl, zero_le_one, by simp [value],
      fun f _ => by simp⟩
  | cons b L ih =>
    have h := hb b (by simp)
    rw [occupied, show density (b::L) = density L + (1-density L)*b by simp [density]; ring]
    exact (ih (fun x hx => hb x (by simp [hx]))).hit h.1 h.2

theorem concentrated_draws (m : ℕ) (hb : 0 ≤ b) (hb' : (n+1:ℝ)*b ≤ 1) :
    Concentrated (n+1) (1-(1-b)^m) (occupied (n+1) (List.replicate m b)) := by
  have h := concentrated_occupied (n := n) (List.replicate m b)
    (fun x hx => by rw [(List.eq_of_mem_replicate hx)]; exact ⟨hb, hb'⟩)
  simpa [density, List.map_replicate] using h

end Monitored.Row
