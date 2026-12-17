import Kpz.Yangian.BoundaryShift

/-!
# Reading off an endpoint contribution

Probe the shifted derivative with a two-site matrix P at the left
edge and a traceless spin T at a distant site y. If the partial
trace of P over the second site vanishes, only a term touching
both that site and y can be seen.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {d n : ℕ} [NeZero d]

/-- Sites at distance at least two from both endpoint bonds. -/
def Interior (y : Fin (n+2)) : Prop := 3 ≤ y.val ∧ y.val < n

def sample (P : Two d) (T : One d) (y : Fin (n+2)) : ChainOp d (n+2) :=
  place 0 P * loc y T

def reading (P : Two d) (T : One d) (y : Fin (n+2)) : Module.Dual ℂ (ChainOp d (n+2)) where
  toFun X := ntr ((sample P T y)ᴴ * X)
  map_add' X Y := by rw [mul_add, ntr_add]
  map_smul' z X := by rw [mul_smul_comm, ntr_smul]; rfl

lemma reading_apply (P : Two d) (T : One d) (y : Fin (n+2)) (X : ChainOp d (n+2)) :
    reading P T y X = ntr ((sample P T y)ᴴ * X) := rfl

variable {y : Fin (n+2)} {P : Two d} {T : One d}

omit [NeZero d] in
lemma Interior.ne_first (hy : Interior y) : y ≠ (0 : Fin (n+1)).castSucc := by
  intro he
  have h := hy.1
  rw [he] at h
  simp at h

omit [NeZero d] in
lemma Interior.ne_second (hy : Interior y) : y ≠ (0 : Fin (n+1)).succ := by
  intro he
  have h := hy.1
  rw [he] at h
  simp at h

omit [NeZero d] in
lemma Interior.ne_last (hy : Interior y) : y ≠ Fin.last (n+1) := by
  intro he
  have h := hy.2
  rw [he, Fin.val_last] at h
  omega

lemma Interior.away (hy : Interior y) (X : Two d) :
    (siteMU y).Comm (place 0 X) := place_away hy.ne_first hy.ne_second _

lemma Interior.skip_site (hy : Interior y) (P : Two d) (ht : ntr T = 0)
    {X : ChainOp d (n+2)} (hx : (siteMU y).Comm X) :
    reading P T y X = 0 := by
  refine ntr_orth (j := y) ?_ hx
  rw [ntr, Fintype.card_fin] at ht
  rw [sample, MU.ptr_mul_left _ (hy.away P), ptr_loc_self, ht, zero_smul, mul_zero]

lemma Interior.skip_second (hy : Interior y) (hp : trR P = 0) (T : One d)
    {X : ChainOp d (n+2)} (hx : (siteMU (0 : Fin (n+1)).succ).Comm X) :
    reading P T y X = 0 := by
  refine ntr_orth (j := (0 : Fin (n+1)).succ) ?_ hx
  rw [sample, MU.ptr_mul_right _ (comm_loc_of_ne hy.ne_second T),
    place_ptr_right, hp, loc_zero, zero_mul]

lemma Interior.hit (hy : Interior y) (P X : Two d) (T B : One d) :
    reading P T y (place 0 X * loc y B) = ntr (Pᴴ * X) * ntr (Tᴴ * B) := by
  rw [reading_apply, sample, conjTranspose_mul, conjTranspose_loc, place_star,
    mul_assoc, ntr_mul_comm (loc y _), ← mul_assoc, ← place_mul, mul_assoc,
    loc_mul_loc, ntr_at (hy.away _), ntr_place, ntr_mul_comm B]

lemma Interior.cross (hy : Interior y) (P X : Two d) (ht : ntr T = 0)
    {z : Fin (n+2)} (hz : z ≠ y) (B : One d) :
    reading P T y (place 0 X * loc z B) = 0 :=
  hy.skip_site P ht ((siteMU y).comm_mul (hy.away _) (comm_loc_of_ne hz B))

lemma Interior.last_pair (hy : Interior y) (hp : trR P = 0) (ht : ntr T = 0)
    (A : One d) (X : Two d) (x : Fin (n+2)) :
    reading P T y (loc x A * place (Fin.last n) X) = 0 := by
  have hs := hy.1
  have ht' := hy.2
  by_cases he : x = y
  · subst x
    apply hy.skip_second hp
    refine MU.comm_mul _ (comm_loc_of_ne hy.ne_second _) (place_away ?_ ?_ _)
    all_goals
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at this
      omega
  · apply hy.skip_site P ht
    refine MU.comm_mul _ (comm_loc_of_ne he _) (place_away ?_ ?_ _)
    all_goals
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at this
      omega

lemma Interior.left_tail (hy : Interior y) (hp : trR P = 0) (ht : ntr T = 0)
    (A : One d) (X : Two d) (j : Fin n) :
    reading P T y (loc 0 A * place j.succ X) = 0 := by
  have hs := hy.1
  by_cases he : j.val = 0
  · apply hy.skip_site P ht
    refine MU.comm_mul _ (comm_loc_of_ne ?_ _) (place_away ?_ ?_ _)
    all_goals
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at this
      omega
  · apply hy.skip_second hp
    refine MU.comm_mul _ (comm_loc_of_ne ?_ _) (place_away ?_ ?_ _)
    all_goals
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at this
      omega

lemma Interior.right_tail (hy : Interior y) (P : Two d) (T : One d)
    {B : One d} (hb : ntr B = 0) (X : Two d) (j : Fin n) :
    reading P T y (place j.castSucc X * loc (Fin.last (n+1)) B) = 0 := by
  rw [reading_apply, ← mul_assoc, sample, conjTranspose_mul, conjTranspose_loc, place_star]
  have hc : (siteMU (Fin.last (n+1))).Comm
      (loc y Tᴴ * place 0 Pᴴ * place j.castSucc X) := by
    have hs := hy.1
    have ht := hy.2
    refine MU.comm_mul _ (MU.comm_mul _ (comm_loc_of_ne hy.ne_last _) (place_away ?_ ?_ _))
      (place_away ?_ ?_ _)
    all_goals
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at this
      omega
  rw [ntr_at hc, hb, mul_zero]

lemma Interior.read_left (hy : Interior y) (P : Two d) (ht : ntr T = 0)
    (h : Two d) (A B : One d) :
    reading P T y (bondTerm h A B 0) = ntr (Pᴴ * leak h A) * ntr (Tᴴ * B) := by
  have hz : Iio (0 : Fin (n+1)).castSucc = ∅ := by ext; simp
  have hy' : y ∈ Ioi (0 : Fin (n+1)).succ := by
    rw [mem_Ioi, Fin.lt_def]
    have h' := hy.1
    simp
    omega
  rw [bondTerm, hz, Finset.sum_empty, zero_mul, add_zero, map_add,
    hy.skip_site P ht (hy.away _), zero_add, Finset.mul_sum, map_sum,
    Finset.sum_eq_single_of_mem y hy' (fun z _ hz => hy.cross P _ ht hz B), hy.hit]

lemma Interior.read_right (hy : Interior y) (hp : trR P = 0) (ht : ntr T = 0)
    (h : Two d) (A B : One d) :
    reading P T y (bondTerm h A B (Fin.last n)) = 0 := by
  have hz : Ioi (Fin.last n).succ = ∅ := by
    change Ioi (Fin.last (n+1)) = ∅
    ext x
    simp [not_lt.mpr (Fin.le_last x)]
  have hc : (siteMU (d := d) y).Comm (place (Fin.last n) (adM h (A ⊗ₖ B))) := by
    have ht' := hy.2
    refine place_away ?_ ?_ _
    all_goals
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at this
      omega
  rw [bondTerm, hz, Finset.sum_empty, mul_zero, add_zero, map_add,
    hy.skip_site P ht hc, zero_add, Finset.sum_mul, map_sum]
  exact Finset.sum_eq_zero fun x _ => hy.last_pair hp ht A _ x

lemma Interior.read_term (hy : Interior y) (hp : trR P = 0) (ht : ntr T = 0)
    (h : Two d) (A B : One d) (hb : ntr B = 0) :
    reading P T y (shiftedTerm h A B n) = ntr (Pᴴ * leak h A) * ntr (Tᴴ * B) := by
  rw [shiftedTerm, map_add, map_sub, hy.read_left P ht, hy.read_right hp ht,
    sub_zero, map_sum]
  simp only [map_sub, hy.left_tail hp ht, hy.right_tail P T hb, sub_zero,
    Finset.sum_const_zero, add_zero]

variable {N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {η : Bond d} {h : Two d}

theorem Interior.detect (hy : Interior y) (hp : trR P = 0) (he : η.h = toCfg h)
    (A : One d) (b : Fin N) :
    reading P (V.T b) y (shifted V η A n) =
      ntr (Pᴴ * leak h (adM (V.T b) A)) * (V.cT : ℂ) := by
  rw [shifted_eq V he, map_sum]
  simp only [fun a => hy.read_term hp (V.ntr_T b) h (adM (V.T a) A) (V.T a) (V.ntr_T a),
    V.herm, V.trace_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end Kpz.Yangian
