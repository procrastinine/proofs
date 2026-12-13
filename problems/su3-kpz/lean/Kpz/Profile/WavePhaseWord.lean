module

public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FieldSimp

/-!
# Mixed derivatives of ordered products

Each ordered word is divided by the successive differences of its
complex coordinates. Differentiating the letters by a commutator
inserts a new letter in every possible position. Summation over
permutations gives the same formula for an unordered finite set.
No commutativity or projection hypothesis on the letters is needed.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.PhaseWord

variable {ι E : Type*} [Ring E] [Algebra ℂ E]

def gap (z : ι → ℂ) (v : ι) : List ι → ℂ
  | [] => 1
  | u::_ => z u - z v

def denominator (z : ι → ℂ) : List ι → ℂ
  | [] => 1
  | v::l => gap z v l * denominator z l

def B (z : ι → ℂ) (R : ι → E) (l : List ι) : E :=
  (denominator z l)⁻¹ • (l.map R).prod

def letter (z : ι → ℂ) (R : ι → E) (w v : ι) : E :=
  (z v - z w)⁻¹ • (R w * R v - R v * R w)

def leibniz (R S : ι → E) : List ι → E
  | [] => 0
  | v::l => S v * (l.map R).prod + R v * leibniz R S l

def direction (z : ι → ℂ) (R S : ι → E) (l : List ι) : E :=
  (denominator z l)⁻¹ • leibniz R S l

def symm (z : ι → ℂ) (R : ι → E) (l : List ι) : E :=
  (l.permutations'.map (B z R)).sum

def symmDirection (z : ι → ℂ) (R S : ι → E) (l : List ι) : E :=
  (l.permutations'.map (direction z R S)).sum

variable (z : ι → ℂ) (R S : ι → E)

@[simp] lemma B_single (v : ι) : B z R [v] = R v := by simp [B,denominator,gap]

@[simp] lemma direction_single (v : ι) : direction z R S [v] = S v := by
  simp [direction,denominator,gap,leibniz]

theorem B_cons (v : ι) (l : List ι) :
    B z R (v::l) = (gap z v l)⁻¹ • (R v * B z R l) := by
  simp only [B,denominator,List.map_cons,List.prod_cons,mul_inv,mul_smul_comm,smul_smul]

theorem direction_cons (v : ι) (l : List ι) :
    direction z R S (v::l) =
      (gap z v l)⁻¹ • (S v * B z R l + R v * direction z R S l) := by
  simp only [direction,denominator,leibniz,B,mul_inv,mul_smul_comm,
    smul_add,smul_smul]

private lemma partial_fraction {x y t : ℂ} (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) :
    (y-x)⁻¹ * ((y-t)⁻¹ - (x-t)⁻¹) = (t-x)⁻¹ * (y-t)⁻¹ := by
  have hx := sub_ne_zero.mpr htx.symm
  have hy := sub_ne_zero.mpr hty.symm
  have ht := sub_ne_zero.mpr htx
  have hs := sub_ne_zero.mpr hxy.symm
  field_simp
  ring

private lemma insert_single (v w : ι) :
    letter z R w v = B z R [w,v] + B z R [v,w] := by
  simp only [B_cons z R _ [_],gap,B_single,letter,smul_sub]
  rw [← neg_sub (z v) (z w),inv_neg,neg_smul,sub_eq_add_neg]

private lemma insert_pair {v u w : ι} (hvu : z v ≠ z u) (hwv : z w ≠ z v)
    (hwu : z w ≠ z u) (l : List ι) :
    (z u - z v)⁻¹ • (letter z R w v * B z R (u::l) + R v * B z R (w::u::l)) =
      B z R (w::v::u::l) + B z R (v::w::u::l) := by
  rw [B_cons z R w (v::u::l),B_cons z R v (w::u::l),
    B_cons z R v (u::l),B_cons z R w (u::l)]
  simp only [gap,letter,smul_mul_assoc,mul_smul_comm,sub_mul,mul_assoc,smul_add,smul_sub,smul_smul]
  rw [show (z u-z v)⁻¹ * (z v-z w)⁻¹ = (z v-z w)⁻¹ * (z u-z v)⁻¹ by ring,
    sub_eq_add_neg,add_assoc,← neg_smul,← add_smul]
  rw [show -((z v-z w)⁻¹ * (z u-z v)⁻¹) + (z u-z v)⁻¹ * (z u-z w)⁻¹ =
      (z w-z v)⁻¹ * (z u-z w)⁻¹ by
    rw [← partial_fraction hvu hwv hwu]; ring]

private lemma insert_tail (v u w : ι) (l : List ι) :
    ((List.permutations'Aux w l).map (fun m => B z R (v::u::m))).sum =
      (z u - z v)⁻¹ • (R v * ((List.permutations'Aux w l).map
        (fun m => B z R (u::m))).sum) := by
  generalize List.permutations'Aux w l = L
  induction L with
  | nil => simp
  | cons m L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,B_cons z R v (u::m)]
    simp only [gap,mul_add,smul_add]

theorem insertions {w : ι} {l : List ι} (hl : l ≠ []) (hz : ((w::l).map z).Nodup) :
    direction z R (letter z R w) l = ((List.permutations'Aux w l).map (B z R)).sum := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    cases l with
    | nil =>
      simp only [List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,direction_single]
      exact insert_single z R v w
    | cons u l =>
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hz
      have ht : ((w::u::l).map z).Nodup := by
        simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or]
        exact ⟨hz.1.2,hz.2.2⟩
      rw [direction_cons,ih (by simp) ht,List.permutations'Aux.eq_2 w u l,
        List.map_cons,List.sum_cons,List.permutations'Aux.eq_2 w v (u::l),
        List.permutations'Aux.eq_2 w u l,List.map_cons,List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons]
      simp only [List.map_map,Function.comp_def,gap]
      rw [mul_add,← add_assoc,smul_add,
        insert_pair z R hz.2.1.1 hz.1.1 hz.1.2.1 l,insert_tail,add_assoc]

theorem insert_positions {w : ι} {l : List ι} (hl : l ≠ []) (hz : ((w::l).map z).Nodup) :
    direction z R (letter z R w) l =
      ∑ k : Fin (l.length + 1), B z R (l.insertIdx k.val w) := by
  have he : List.permutations'Aux w l =
      List.ofFn (fun i : Fin (l.length + 1) => l.insertIdx i.val w) := by
    apply List.ext_getElem
    · simp
    intro n hn _
    rw [List.getElem_permutations'Aux,List.getElem_ofFn]
  rw [insertions z R hl hz,he,List.map_ofFn,List.sum_ofFn]
  rfl

theorem symm_perm {l m : List ι} (h : l.Perm m) : symm z R l = symm z R m :=
  (h.permutations'.map (B z R)).sum_eq

theorem symm_insert {w : ι} {l : List ι} (hl : l ≠ []) (hz : ((w::l).map z).Nodup) :
    symmDirection z R (letter z R w) l = symm z R (w::l) := by
  rw [symm,symmDirection,List.permutations'.eq_2,List.map_flatMap,
    List.flatMap_def,List.sum_flatten,List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  have hp := List.mem_permutations'.mp hm
  have hn : m ≠ [] := fun h => hl ((h ▸ hp.symm : l.Perm []).eq_nil)
  exact insertions z R hn (((hp.symm.cons w).map z).nodup hz)

/-- A permutation sum over an unordered collection of labels. -/
def total (z : ι → ℂ) (R : ι → E) (A : Finset ι) := symm z R A.toList

theorem total_insert [DecidableEq ι] {w : ι} {A : Finset ι} (ha : A.Nonempty)
    (hw : w ∉ A) (hz : Set.InjOn z (↑(insert w A) : Set ι)) :
    symmDirection z R (letter z R w) A.toList = total z R (insert w A) := by
  have hp := Finset.toList_insert hw
  have hi : ((insert w A).toList.map z).Nodup := by
    apply (Finset.nodup_toList _).map_on
    intro v hv u hu he
    exact hz (Finset.mem_toList.mp hv) (Finset.mem_toList.mp hu) he
  exact (symm_insert z R ha.toList_ne_nil ((hp.map z).nodup hi)).trans (symm_perm z R hp.symm)

lemma direction_smul (c : ℂ) (l : List ι) :
    direction z R (c • S) l = c • direction z R S l := by
  have he : leibniz R (c • S) l = c • leibniz R S l := by
    induction l with
    | nil => simp [leibniz]
    | cons v l ih =>
      simp only [leibniz,Pi.smul_apply,ih,smul_mul_assoc,mul_smul_comm,smul_add]
  rw [direction,direction,he,smul_comm]

lemma symmDirection_smul (c : ℂ) (l : List ι) :
    symmDirection z R (c • S) l = c • symmDirection z R S l := by
  rw [symmDirection,symmDirection,List.smul_sum,List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => direction_smul z R S c a

section Calculus

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedRing F]
  [NormedAlgebra ℂ F] [NormedAlgebra 𝕜 F] [SMulCommClass 𝕜 ℂ F]
  {X : 𝕜 → ι → F} {Y : ι → F} {x : 𝕜}

theorem B_deriv {l : List ι} (h : ∀ v ∈ l, HasDerivAt (fun t => X t v) (Y v) x) :
    HasDerivAt (fun t => B z (X t) l) (direction z (X x) Y l) x := by
  have hg : HasDerivAt (fun t => (l.map (X t)).prod) (leibniz (X x) Y l) x := by
    induction l with
    | nil => simpa [leibniz] using hasDerivAt_const x (1:F)
    | cons v l ih =>
      simp only [List.map_cons,List.prod_cons,leibniz]
      exact (h v (by simp)).mul (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))
  exact hg.const_smul ((denominator z l)⁻¹)

theorem symm_deriv {l : List ι} (h : ∀ v ∈ l, HasDerivAt (fun t => X t v) (Y v) x) :
    HasDerivAt (fun t => symm z (X t) l) (symmDirection z (X x) Y l) x := by
  have hg : ∀ L : List (List ι), (∀ m ∈ L, m.Perm l) →
      HasDerivAt (fun t => (L.map (B z (X t))).sum) (L.map (direction z (X x) Y)).sum x := by
    intro L
    induction L with
    | nil =>
      intro _
      simpa using hasDerivAt_const x (0:F)
    | cons m L ih =>
      intro hp
      simp only [List.map_cons,List.sum_cons]
      have hm := hp m (by simp)
      exact (B_deriv z (l := m) (fun v hv => h v (hm.mem_iff.mp hv))).add
        (ih (fun m' hm' => hp m' (List.mem_cons_of_mem _ hm')))
  exact hg _ fun _ hm => List.mem_permutations'.mp hm

theorem total_deriv [DecidableEq ι] {w : ι} {A : Finset ι} (ha : A.Nonempty)
    (hw : w ∉ A) (hz : Set.InjOn z (↑(insert w A) : Set ι)) (c : ℂ)
    (h : ∀ v ∈ A, HasDerivAt (fun t => X t v) (c • letter z (X x) w v) x) :
    HasDerivAt (fun t => total z (X t) A) (c • total z (X x) (insert w A)) x := by
  rw [← total_insert z (X x) ha hw hz, ← symmDirection_smul]
  exact symm_deriv z (fun v hv => h v (Finset.mem_toList.mp hv))

/-- Evaluate the symmetrized product against a linear probe, such as
    the trace against a fixed charge. -/
def observable (z : ι → ℂ) (L : F →L[ℂ] ℂ) (R : ι → F) (A : Finset ι) :=
  Complex.I ^ (A.card-1) * L (total z R A)

@[simp] theorem observable_single (L : F →L[ℂ] ℂ) (R : ι → F) (v : ι) :
    observable z L R {v} = L (R v) := by
  simp [observable,total,symm,List.permutations',List.permutations'Aux]

theorem observable_deriv [DecidableEq ι] [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ F]
    {w : ι} {A : Finset ι} (ha : A.Nonempty)
    (hw : w ∉ A) (hz : Set.InjOn z (↑(insert w A) : Set ι)) (L : F →L[ℂ] ℂ)
    (h : ∀ v ∈ A, HasDerivAt (fun t => X t v) (Complex.I • letter z (X x) w v) x) :
    HasDerivAt (fun t => observable z L (X t) A) (observable z L (X x) (insert w A)) x := by
  have hd := total_deriv z ha hw hz Complex.I h
  have hg := (L.restrictScalars 𝕜).hasFDerivAt.comp_hasDerivAt x hd
  refine (hg.const_mul (Complex.I^(A.card-1))).congr_deriv ?_
  change _ * L (Complex.I • total z (X x) (insert w A)) = _
  rw [map_smul,smul_eq_mul,← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr ha),
    observable,Finset.card_insert_of_notMem hw,Nat.add_sub_cancel]

theorem affine_deriv [DecidableEq ι] {w : ι} {A : Finset ι} (ha : A.Nonempty)
    (hw : w ∉ A) (hz : Set.InjOn z (↑(insert w A) : Set ι)) (L : F →L[ℂ] ℂ) (R : ι → F) :
    HasDerivAt (fun t : ℂ => observable z L (fun v => R v + t • (Complex.I • letter z R w v)) A)
      (observable z L R (insert w A)) 0 := by
  let X := fun (t : ℂ) v => R v + t • (Complex.I • letter z R w v)
  have h₀ : X 0 = R := by ext v; simp [X]
  have hh : ∀ v ∈ A, HasDerivAt (fun t => X t v) (Complex.I • letter z (X 0) w v) 0 := by
    rw [h₀]
    intro v _
    simpa only [one_smul,X] using
      (((hasDerivAt_id' (0:ℂ)).smul_const (Complex.I • letter z R w v)).const_add (R v))
  have hd := observable_deriv z ha hw hz L hh
  rw [h₀] at hd
  exact hd

end Calculus

end Kpz.Profile.PhaseWord
