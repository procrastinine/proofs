import Kpz.Profile.ScatterGaugeRotor

/-!
# The gauge rotation of a finite word

An entry is conjugated by the product strictly to its right. The
logarithmic derivative of that product is the sum of the transformed
skew-Hermitian spins in the suffix.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]

def after (i : ι) : List ι → List ι
  | [] => []
  | j :: L => if i = j then L else after i L

lemma after_absent (i : ι) {L : List ι} (hi : i ∉ L) : after i L = [] := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.mem_cons,not_or] at hi
    rw [after,ite_eq_right hi.1,ih hi.2]

lemma after_mem {i j : ι} {L : List ι} (h : j ∈ after i L) : j ∈ L := by
  induction L with
  | nil => exact h
  | cons k L ih =>
    rw [after] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_of_mem _ (ih h)

lemma after_append {i : ι} {L : List ι} (hi : i ∈ L) (M : List ι) :
    after i (L++M) = after i L ++ M := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.cons_append,after,after]
    split
    · rfl
    · next h => exact ih ((List.mem_cons.mp hi).resolve_left h)

lemma after_skip {i : ι} {L : List ι} (hi : i ∉ L) (M : List ι) :
    after i (L++M) = after i M := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.mem_cons,not_or] at hi
    rw [List.cons_append,after,ite_eq_right hi.1,ih hi.2]

lemma after_nodup (i : ι) {L : List ι} (hl : L.Nodup) : (after i L).Nodup := by
  induction L with
  | nil => exact hl
  | cons j L ih =>
    rw [after]
    split
    · exact hl.of_cons
    · exact ih hl.of_cons

variable (a : ι → RowLabel)

def productU (L : List ι) (s : ℝ) (P : ι → Plane d) : unitaryGroup d ℂ :=
  (L.map (fun i => rotor (a i) s (P i))).prod

def twist (L : List ι) (s : ℝ) (P : ι → Plane d) (i : ι) :=
  rotatePlane (productU a (after i L) s P)⁻¹ (P i)

def angularSum (L : List ι) (s : ℝ) (P : ι → Plane d) :=
  (L.map (fun i => skew (moved (a i) s) (twist a L s P i))).sum

lemma productU_nil (s : ℝ) (P : ι → Plane d) : productU a [] s P = 1 := rfl

lemma productU_cons (i : ι) (L : List ι) (s : ℝ) (P : ι → Plane d) :
    productU a (i::L) s P = rotor (a i) s (P i) * productU a L s P := rfl

lemma productU_append (L M : List ι) (s : ℝ) (P : ι → Plane d) :
    productU a (L++M) s P = productU a L s P * productU a M s P := by
  rw [productU,List.map_append,List.prod_append]
  rfl

lemma twist_cons {i j : ι} (hj : j ≠ i) (L : List ι) (s : ℝ) (P : ι → Plane d) :
    twist a (i::L) s P j = twist a L s P j := by
  rw [twist,twist,after,ite_eq_right hj]

lemma twist_head (i : ι) (L : List ι) (s : ℝ) (P : ι → Plane d) :
    (twist a (i::L) s P i).val =
      (productU a L s P).valᴴ * (P i).val * (productU a L s P).val := by
  rw [twist,after,ite_eq_left rfl]
  change (productU a L s P).valᴴ * (P i).val * (productU a L s P).valᴴᴴ = _
  rw [conjTranspose_conjTranspose]

lemma angularSum_cons {i : ι} {L : List ι} (hi : i ∉ L) (s : ℝ) (P : ι → Plane d) :
    angularSum a (i::L) s P =
      (productU a L s P).valᴴ * skew (moved (a i) s) (P i) * (productU a L s P).val +
        angularSum a L s P := by
  rw [angularSum,List.map_cons,List.sum_cons,skew,twist_head,skew,Matrix.mul_smul,Matrix.smul_mul]
  have hm := List.map_congr_left (l := L)
    (f := fun j => skew (moved (a j) s) (twist a (i::L) s P j))
    (g := fun j => skew (moved (a j) s) (twist a L s P j))
    (fun j hj => by rw [twist_cons a (show j ≠ i from fun e => hi (e ▸ hj))])
  rw [hm]
  rfl

lemma angularSum_star (L : List ι) (s : ℝ) (P : ι → Plane d) :
    (angularSum a L s P)ᴴ = -angularSum a L s P := by
  have h (u : ι → Plane d) (M : List ι) :
      (M.map (fun i => skew (moved (a i) s) (u i))).sumᴴ =
       -(M.map (fun i => skew (moved (a i) s) (u i))).sum := by
    induction M with
    | nil => simp
    | cons i M ih => rw [List.map_cons,List.sum_cons,conjTranspose_add,skew_star,ih,neg_add]
  exact h _ _

lemma productU_deriv {L : List ι} (hl : L.Nodup) (s : ℝ) (P : ι → Plane d) :
    HasDerivAt (fun t => (productU a L t P).val)
      ((productU a L s P).val * angularSum a L s P) s := by
  induction L with
  | nil =>
    simp only [angularSum,List.map_nil,List.sum_nil,Matrix.mul_zero,productU_nil]
    exact hasDerivAt_const _ _
  | cons i L ih =>
    have hi := (List.nodup_cons.mp hl).1
    have h := (rotor_deriv (a i) s (P i)).mul (ih hl.of_cons)
    rw [angularSum_cons a hi]
    change HasDerivAt (fun t => (rotor (a i) t (P i)).val * (productU a L t P).val)
      (((rotor (a i) s (P i)).val*(productU a L s P).val)*_) _
    have hu : (productU a L s P).val * (productU a L s P).valᴴ = 1 := mul_eq_one_comm.mp (UnitaryGroup.star_mul_self (productU a L s P))
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ _ᴴ,hu]
    simp only [Matrix.mul_one,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (skew _ _)]
    exact h

lemma twist_deriv {L : List ι} (hl : L.Nodup) (s : ℝ) (P : ι → Plane d) (i : ι) :
    HasDerivAt (fun t => (twist a L t P i).val)
      (turn (twist a L s P i).val (angularSum a (after i L) s P)) s := by
  have h (t : ℝ) : (twist a L t P i).val =
      (productU a (after i L) t P).valᴴ*(P i).val*(productU a (after i L) t P).val := by
    change (productU a (after i L) t P).valᴴ*(P i).val*
      (productU a (after i L) t P).valᴴᴴ = _
    rw [conjTranspose_conjTranspose]
  simp_rw [h]
  exact conjugate_deriv (U := fun t => (productU a (after i L) t P).val) (productU_deriv a (after_nodup i hl) s P)
    (angularSum_star _ _ _ _) _

end Kpz.Profile.Gauge
