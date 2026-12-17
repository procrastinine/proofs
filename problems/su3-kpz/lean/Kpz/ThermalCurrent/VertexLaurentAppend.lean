import Kpz.ThermalCurrent.VertexQuadraticTest

/-!
# Trace estimates when a register is added

Each entry of an old coefficient of degree k is extended by the
identity. The correction is a sum of products of lower coefficients
and new entries. Its norm is linear in the relative width, while
the partial trace has a quadratic bound. Retaining this distinction
makes the total cost proportional to the sum of squared widths.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {A : Set (Mat α)} {X Y : Mat α} {n k m : ℕ} {a b : ℝ}


variable {ι β : Type} [Fintype β] [DecidableEq β]
    {B : ι → Mat α} {P : ι → Mat (α × β)} {g : ι → ℕ}
    {K : ℕ} {D δ : ℝ}

def weight (g : ι → ℕ) (w : List ι) : ℕ := (w.map g).sum

def word (B : ι → Mat α) (w : List ι) : Mat α := (w.map B).prod

@[simp] lemma weight_nil : weight g [] = 0 := rfl

@[simp] lemma weight_cons (x : ι) (w : List ι) :
    weight g (x::w) = g x + weight g w := rfl

@[simp] lemma word_nil : word B [] = 1 := rfl

@[simp] lemma word_cons (x : ι) (w : List ι) : word B (x::w) = B x * word B w := rfl

@[simp] lemma weight_append (v w : List ι) :
    weight g (v++w) = weight g v + weight g w := by simp [weight]

@[simp] lemma word_append (v w : List ι) :
    word B (v++w) = word B v * word B w := by simp [word]

structure Step (g : ι → ℕ) (B : ι → Mat α) (P : ι → Mat (α × β))
    (D δ : ℝ) (K : ℕ) : Prop where
  degree : 1 ≤ K
  positive : 0 < D
  small : 0 ≤ δ
  unit : δ ≤ 1
  update : ∀ i, g i ≤ K →
    ∃ (J : Type) (_ : Fintype J) (u : J → ι) (Y : J → Mat β),
      (∀ j, g (u j) < g i) ∧
      P i = B i ⊗ₖ (1 : Mat β) + ∑ j, B (u j) ⊗ₖ Y j ∧
      2*(K:ℝ)*(∑ j, D^(g (u j))*‖Y j‖) ≤ D^(g i)*δ ∧
      2*(K:ℝ)*(∑ j, D^(g (u j))*‖ntr (Y j)‖) ≤ D^(g i)*δ^2

def TraceControl (g : ι → ℕ) (B : ι → Mat α) (K : ℕ) (D : ℝ) :=
  ∀ v : List ι, weight g v ≤ K → ‖ntr (word B v)‖ ≤ D^(weight g v)

open Quadratic.Endpoint
variable [Nonempty β]

omit [Nonempty β] in
private lemma extend_sum {v w : List ι} {Y : Mat β} {J : Type} [Fintype J]
    {i : ι} {u : J → ι} {T : J → Mat β}
    (hp : P i = B i ⊗ₖ (1 : Mat β) + ∑ j, B (u j) ⊗ₖ T j) :
    ntr ((word B v ⊗ₖ Y) * word P (i::w)) =
      ntr ((word B (v++[i]) ⊗ₖ Y) * word P w) +
      ∑ j, ntr ((word B (v++[u j]) ⊗ₖ (Y*T j)) * word P w) := by
  simp only [word_cons,hp,← Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,
    Finset.mul_sum,Finset.sum_mul,← mul_kronecker_mul,Matrix.mul_one,word_append,
    word_nil,ntr_add,ntr_sum]


namespace Step

variable (hs : Step g B P D δ K) (hb : TraceControl g B K D)
include hs hb

theorem difference (w v : List ι) (Y : Mat β)
    (hw : weight g v + weight g w ≤ K) (hl : w.length ≤ K) :
    (K:ℝ)*‖ntr ((word B v ⊗ₖ Y) * word P w) -
      ntr (word B (v++w))*ntr Y‖ ≤
    w.length * (D^(weight g v + weight g w)*δ*‖Y‖) := by
  have hD := hs.positive
  have hd := hs.small
  induction w generalizing v Y with
  | nil => simp [ntr_kronecker]
  | cons i w ih =>
    rw [weight_cons] at hw
    rw [List.length_cons] at hl
    obtain ⟨J,_,u,T,hg,hp,hc,_⟩ := hs.update i (by omega)
    let e := weight g v + weight g w
    have hm (j : J) :
        (K:ℝ)*‖ntr ((word B (v++[u j]) ⊗ₖ (Y * T j)) * word P w)‖ ≤
          D^e * ‖Y‖ * (2 * K) * (D^(g (u j))*‖T j‖) := by
      let l := v++[u j]
      have he : weight g l + weight g w = e+g (u j) := by
        simp only [l,e,weight_append,weight_cons,weight_nil]; omega
      have hh : weight g l + weight g w ≤ K := by
        rw [he]
        unfold e
        have := hg j
        omega
      have ha := ih l (Y*T j) hh (by omega)
      have hz : ‖ntr (word B (l++w))*ntr (Y*T j)‖ ≤
          D^(e+g (u j))*(‖Y‖*‖T j‖) := by
        rw [norm_mul]
        have hz := hb (l++w) (by rwa [weight_append])
        rw [weight_append,he] at hz
        exact mul_le_mul hz
          ((trace_bound _).trans (norm_mul_le ..)) (norm_nonneg _) (by positivity)
      have hx : w.length * (D^(weight g l + weight g w)*δ*‖Y*T j‖) ≤
          (K:ℝ) * (D^(e+g (u j))*(‖Y‖*‖T j‖)) := by
        rw [he]
        apply mul_le_mul (by exact_mod_cast (show w.length ≤ K by omega))
          _ (by positivity) (by positivity)
        apply mul_le_mul (mul_le_of_le_one_right (by positivity) hs.unit)
          (norm_mul_le ..) (norm_nonneg _) (by positivity)
      have hk : 0 ≤ (K:ℝ) := by positivity
      refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _
        (ntr (word B (l++w))*ntr (Y*T j))) hk).trans ?_
      rw [mul_add]
      exact (add_le_add (ha.trans hx) (mul_le_mul_of_nonneg_left hz hk)).trans
        (le_of_eq (by rw [pow_add]; ring))
    have hc' : (K:ℝ)*‖∑ j, ntr ((word B (v++[u j]) ⊗ₖ (Y*T j))*word P w)‖ ≤
        D^(weight g v + weight g (i::w))*δ*‖Y‖ := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine (sum_le_sum (fun j _ => hm j)).trans ?_
      rw [← Finset.mul_sum, mul_assoc _ (2*(K:ℝ)),weight_cons,
        show weight g v + (g i + weight g w) = e+g i by unfold e; omega,pow_add D e (g i)]
      refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ D^e*‖Y‖)).trans ?_
      exact le_of_eq (by ring)
    have hz := ih (v++[i]) Y (by simp; omega) (by omega)
    rw [List.append_assoc,List.singleton_append,weight_append,weight_cons,weight_nil,
      add_zero,add_assoc] at hz
    rw [extend_sum hp,add_sub_right_comm,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add hz hc'


theorem centered (w v : List ι)
    (hw : weight g v + weight g w ≤ K) (hl : w.length ≤ K) :
    (K:ℝ)*‖ntr ((word B v ⊗ₖ (1:Mat β)) * word P w) - ntr (word B (v++w))‖ ≤
    w.length * (D^(weight g v + weight g w)*δ^2) := by
  have hD := hs.positive
  have hd := hs.small
  induction w generalizing v with
  | nil => simp [ntr_kronecker,ntr_one]
  | cons i w ih =>
    rw [weight_cons] at hw
    rw [List.length_cons] at hl
    obtain ⟨J,_,u,T,hg,hp,hc,ht⟩ := hs.update i (by omega)
    let e := weight g v + weight g w
    have hm (j : J) :
        (K:ℝ)*‖ntr ((word B (v++[u j]) ⊗ₖ T j) * word P w)‖ ≤
          D^e * (K:ℝ) * (δ*(D^(g (u j))*‖T j‖) + D^(g (u j))*‖ntr (T j)‖) := by
      let l := v++[u j]
      have he : weight g l + weight g w = e+g (u j) := by
        simp only [l,e,weight_append,weight_cons,weight_nil]; omega
      have hh : weight g l + weight g w ≤ K := by
        rw [he]
        unfold e
        have := hg j
        omega
      have ha := hs.difference hb w l (T j) hh (by omega)
      have hz := hb (l++w) (by rwa [weight_append])
      rw [weight_append,he] at hz
      rw [he] at ha
      have ha' := ha.trans (mul_le_mul_of_nonneg_right
        (show (w.length:ℝ) ≤ K by exact_mod_cast (show w.length ≤ K by omega))
        (by positivity))
      have hz' : ‖ntr (word B (l++w))*ntr (T j)‖ ≤
          D^(e+g (u j))*‖ntr (T j)‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      have hk : 0 ≤ (K:ℝ) := by positivity
      refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _
        (ntr (word B (l++w))*ntr (T j))) hk).trans ?_
      rw [mul_add]
      refine (add_le_add ha' (mul_le_mul_of_nonneg_left hz' hk)).trans ?_
      rw [pow_add D e]
      exact le_of_eq (by ring)
    have hc' : (K:ℝ)*‖∑ j, ntr ((word B (v++[u j]) ⊗ₖ T j)*word P w)‖ ≤
        D^(weight g v + weight g (i::w))*δ^2 := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine (sum_le_sum (fun j _ => hm j)).trans ?_
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
        weight_cons,show weight g v + (g i + weight g w) = e+g i by unfold e; omega,
        pow_add D e (g i)]
      have hz := add_le_add (mul_le_mul_of_nonneg_left hc hd) ht
      nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ D^e by positivity)]
    have hz := ih (v++[i]) (by simp; omega) (by omega)
    rw [List.append_assoc,List.singleton_append,weight_append,weight_cons,weight_nil,
      add_zero,add_assoc] at hz
    rw [extend_sum hp,add_sub_right_comm,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    simp only [Matrix.one_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add hz hc'

theorem increment (w : List ι) (hw : weight g w ≤ K) (hl : w.length ≤ K) :
    ‖ntr (word P w) - ntr (word B w)‖ ≤ D^(weight g w)*δ^2 := by
  have h := hs.centered hb w [] (by simpa using hw) hl
  simp only [word_nil,one_kronecker_one,Matrix.one_mul,List.nil_append,
    weight_nil,zero_add] at h
  have hk := hs.degree
  have hD := hs.positive
  exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right
    (show (w.length:ℝ) ≤ K by exact_mod_cast hl) (by positivity))) (by positivity)

end Step

def Accumulates (g : ι → ℕ) (B : ι → Mat α) (K : ℕ) (D t : ℝ) :=
  ∀ v : List ι, weight g v ≤ K →
    ‖ntr (word B v)‖ ≤ if weight g v = 0 then 1 else D^(weight g v)*t

lemma Accumulates.bound {t : ℝ} (h : Accumulates g B K D t) (hd : 0 < D)
    (ht : t ≤ 1) : TraceControl g B K D := by
  intro v hv
  refine (h v hv).trans ?_
  split_ifs with hz
  · rw [hz,pow_zero]
  exact mul_le_of_le_one_right (by positivity) ht


omit [Nonempty β] in
private lemma remove_zero (hz : ∀ i, g i = 0 → ∃ c : ℂ, ‖c‖ ≤ 1 ∧ P i = c • 1)
    (v : List ι) :
    ∃ w : List ι, weight g w = weight g v ∧ w.length ≤ weight g w ∧
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ word P v = c • word P w := by
  induction v with
  | nil => exact ⟨[],rfl,le_rfl,1,by simp,by simp⟩
  | cons i v ih =>
    obtain ⟨w,he,hl,a,ha,ha'⟩ := ih
    by_cases hg : g i = 0
    · obtain ⟨b,hb,hb'⟩ := hz i hg
      exact ⟨w,by simp [hg,he],hl,b*a,
        by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans ha,
        by rw [word_cons,hb',ha',Matrix.smul_mul,Matrix.one_mul,smul_smul]⟩
    exact ⟨i::w,by simp [he],by rw [List.length_cons,weight_cons]; omega,
      a,ha,by rw [word_cons,ha',Matrix.mul_smul,word_cons]⟩

theorem Step.accumulate [Nonempty α] {t : ℝ} (hs : Step g B P D δ K)
    (hz : ∀ i, g i = 0 → ∃ c : ℂ, ‖c‖ ≤ 1 ∧ P i = c • 1)
    (ht : t ≤ 1) (hb : Accumulates g B K D t) :
    Accumulates g P K D (t+δ^2) := by
  intro v hv
  obtain ⟨w,he,hl,c,hc,hc'⟩ := remove_zero hz v
  rw [hc',ntr_smul,norm_mul,← he]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
  split_ifs with hw
  · rw [hw] at hl
    have hw' : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hw',word_nil,ntr_one,norm_one]
  have hkw : weight g w ≤ K := he.le.trans hv
  have hi := hs.increment (hb.bound hs.positive ht) w hkw (hl.trans hkw)
  have h₀ := hb w hkw
  rw [ite_eq_right hw] at h₀
  rw [mul_add,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hi h₀)

end Laurent
end Kpz.ThermalCurrent
