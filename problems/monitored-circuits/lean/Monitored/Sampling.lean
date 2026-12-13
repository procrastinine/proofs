module

public import Monitored.Cylinder

/-!
# The physical schedule of ordered gate draws

The order and all repetitions are retained until the crossing test
is applied. One layer draws k independent bonds, then a uniform
set of m unmeasured wires.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

variable {n k m t : ℕ}

def words (n : ℕ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => words n k fun u => ∑ i ∈ range n, (1/(n:ℝ)) * f (i::u)

theorem draws_words (hn : 0 < n) (k : ℕ) (f : Finset ℕ → ℝ) :
    drawings (range n) (List.replicate k (1/(n:ℝ))) f =
    words n k (fun u => f u.toFinset) := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  induction k generalizing f with
  | zero => simp [drawings,words]
  | succ k ih =>
    rw [List.replicate_succ, drawings, words, ih]
    simp [draw_mixture, hp]

theorem words_const (hn : 0 < n) (k : ℕ) (c : ℝ) :
    words n k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : (n:ℝ) ≠ 0 := by positivity
    have he : (n:ℝ) * (1/n * c) = c := by field_simp
    simp only [words, sum_const, card_range, nsmul_eq_mul, he, ih]

theorem words_mul (n k : ℕ) (c : ℝ) (f : List ℕ → ℝ) :
    words n k (fun u => c * f u) = c * words n k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [words,words, ← ih]
    congr 1
    funext u
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def Word (n k : ℕ) (u : List ℕ) := u.length = k ∧ ∀ i ∈ u, i < n

theorem words_mono (n k : ℕ) {f g : List ℕ → ℝ} (h : ∀ u, Word n k u → f u ≤ g u) :
    words n k f ≤ words n k g := by
  induction k generalizing f g with
  | zero => exact h [] (by simp [Word])
  | succ k ih =>
    rw [words,words]
    apply ih
    intro u hu
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)
    exact ⟨by simp [hu.1], List.forall_mem_cons.mpr ⟨mem_range.mp hi,hu.2⟩⟩

abbrev Round := List ℕ × Finset ℕ
abbrev Tape := List Round

def Allowed (n k m : ℕ) (r : Round) :=
  Word n k r.1 ∧ r.2 ⊆ range n ∧ r.2.card = m

def layer (n k m : ℕ) (f : Round → ℝ) :=
  words n k fun u => level (range n) (fun v => f (u,v)) m

def sample (n k m : ℕ) : ℕ → (Tape → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => layer n k m fun x => sample n k m t (fun z => f (x::z))

def rows : Tape → Config ℕ
  | [] => []
  | r::z => r.1.toFinset :: r.2 :: rows z

theorem rows_exact (hn : 0 < n) (k m t : ℕ) (f : Config ℕ → ℝ) :
    exactLaw n k m t f = sample n k m t (fun z => f (rows z)) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [exactLaw, draws_words hn, sample, layer]
    simp only [ih, rows]

theorem layer_const (hn : 0 < n) (hm : m ≤ n) (k : ℕ) (c : ℝ) :
    layer n k m (fun _ => c) = c := by
  have hp : (n.choose m:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  simp [layer, level, card_powersetCard, mul_div_cancel_left₀ _ hp, words_const hn]

theorem layer_mul (n k m : ℕ) (c : ℝ) (f : Round → ℝ) :
    layer n k m (fun r => c * f r) = c * layer n k m f := by
  simp only [layer, level, ← mul_sum, mul_div_assoc, words_mul]

theorem layer_mono {f g : Round → ℝ} (h : ∀ r, Allowed n k m r → f r ≤ g r) :
    layer n k m f ≤ layer n k m g := by
  unfold layer
  apply words_mono
  intro u hu
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun v hv => h (u,v) ⟨hu, mem_powersetCard.mp hv⟩

theorem sample_const (hn : 0 < n) (hm : m ≤ n) (k t : ℕ) (c : ℝ) :
    sample n k m t (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sample]; simp only [ih, layer_const hn hm]

theorem sample_mul (n k m t : ℕ) (c : ℝ) (f : Tape → ℝ) :
    sample n k m t (fun z => c * f z) = c * sample n k m t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => rw [sample,sample]; simp only [ih, layer_mul]

theorem sample_mono {f g : Tape → ℝ}
    (h : ∀ z, z.length = t → (∀ r ∈ z, Allowed n k m r) → f z ≤ g z) :
    sample n k m t f ≤ sample n k m t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl (by simp)
  | succ t ih =>
    rw [sample,sample]
    apply layer_mono
    intro r hr
    apply ih
    intro z hz ha
    exact h (r::z) (by simp [hz]) (List.forall_mem_cons.mpr ⟨hr,ha⟩)

theorem sample_append (n k m i j : ℕ) (f : Tape → ℝ) :
    sample n k m (i+j) f =
      sample n k m i (fun x => sample n k m j (fun y => f (x++y))) := by
  induction i generalizing f with
  | zero => simp [sample]
  | succ i ih =>
    rw [Nat.succ_add, sample, sample]
    simp only [ih, List.cons_append]

@[simp] theorem rows_length (z : Tape) : (rows z).length = 2*z.length := by
  induction z <;> simp [rows, *]
  omega

@[simp] theorem rows_append (x y : Tape) : rows (x++y) = rows x ++ rows y := by
  induction x <;> simp [rows, *]

end Cylinder

end Monitored.Row
