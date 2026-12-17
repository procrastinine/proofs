import Kpz.ThermalCurrent.VertexLaurentAppend
import Kpz.ThermalCurrent.VertexLaurentMoment

/-!
# Moment control for a string of centered factors

The index of a Laurent coefficient is its degree. In a product,
degrees add. On adding one factor, a decrease by one costs its
relative width and a decrease by two costs the square. The trace
of the first-order change vanishes on that factor.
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


variable {β : Type} [Fintype β] [DecidableEq β] {D ε δ C : ℝ} {K : ℕ}

abbrev Series (α : Type) (d : ℕ) := ℕ → PairM α (Fin d)

structure Index (d : ℕ) where
  degree : ℕ
  i : Fin d
  j : Fin d
  adjoint : Bool

def pick (b : Bool) (X : Mat α) : Mat α := if b then Xᴴ else X

def entry (P : Series α d) (u : Index d) :=
  pick u.adjoint (blkM (P u.degree) u.i u.j)

variable {F : Series β d} {B : Series α d} {P : Series (α × β) d}

structure Centered (F : Series β d) (C ε : ℝ) : Prop where
  start : F 0 = 1
  center : ∀ i j, ntr (blkM (F 1) i j) = 0
  bound : ∀ k i j, ‖blkM (F k) i j‖ ≤ (C*ε)^k

/-- The Cauchy product, with the new register appended on the right. -/
def Append (B : Series α d) (F : Series β d) (P : Series (α × β) d) : Prop :=
  ∀ k i j, blkM (P k) i j = blkM (B k) i j ⊗ₖ (1 : Mat β) +
    ∑ p : Fin k × Fin d,
      blkM (B (k-(p.1.val+1))) i p.2 ⊗ₖ blkM (F (p.1.val+1)) p.2 j

lemma pick_norm (b : Bool) (X : Mat α) : ‖pick b X‖ = ‖X‖ := by
  cases b
  · rfl
  · exact Matrix.l2_opNorm_conjTranspose X

lemma pick_zero (b : Bool) (hz : ntr X = 0) : ntr (pick b X) = 0 := by
  cases b
  · exact hz
  change ntr Xᴴ = _
  rw [ntr_conjTranspose,hz,star_zero]

lemma zero_degree (hb : B 0 = 1) (a : Index d) (hz : a.degree = 0) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ entry B a = c • 1 := by
  rcases a with ⟨k,i,j,b⟩
  change k = 0 at hz
  subst k
  have h : blkM (B 0) i j = (1 : Mat (Fin d)) i j • (1 : Mat α) := by
    rw [hb,← blkM_kron,one_kronecker_one]
  by_cases he : i = j
  · refine ⟨1,by simp,?_⟩
    subst i
    cases b <;> simp [entry,pick,h]
  refine ⟨0,by simp,?_⟩
  cases b <;> simp [entry,pick,h,he]

omit [Fintype α] [DecidableEq α] [Fintype β] in
lemma Append.extend (h : Append B F P) (k : ℕ) (i j : Fin d) (b : Bool) :
    entry P ⟨k,i,j,b⟩ = entry B ⟨k,i,j,b⟩ ⊗ₖ (1 : Mat β) +
      ∑ p : Fin k × Fin d,
        entry B ⟨k-(p.1.val+1),i,p.2,b⟩ ⊗ₖ pick b (blkM (F (p.1.val+1)) p.2 j) := by
  cases b
  · exact h _ _ _
  simp [entry,pick,h _ _ _,conjTranspose_sum,conjTranspose_kronecker]

def factor (K d : ℕ) : ℝ := 1 + 2*K*(K*d:ℝ)

lemma factor_ge (K d : ℕ) : 1 ≤ factor K d := le_add_of_nonneg_right (by positivity)
lemma factor_pos (K d : ℕ) : 0 < factor K d := zero_lt_one.trans_le (factor_ge K d)

def envelope (K d : ℕ) (C ε : ℝ) := factor K d * (C*ε)

lemma envelope_pos (K d : ℕ) (hx : 0 < C) (he : 0 < ε) : 0 < envelope K d C ε :=
  mul_pos (factor_pos _ _) (mul_pos hx he)

private lemma local_bound (hx : 0 < C) (he : 0 < ε)
    {r z : ℝ} (hr : 0 ≤ r) (j : Fin k) (hz : z ≤ (C * ε * δ)^(j.val+1))
    (hj : δ^(j.val+1) ≤ r) :
    envelope K d C ε ^(k-(j.val+1)) * z ≤
      envelope K d C ε ^k * r / factor K d := by
  have hf := factor_pos K d
  have hq : factor K d ≤ (factor K d)^(j.val+1) := le_self_pow₀ (factor_ge ..) (by omega)
  have h₁ := envelope_pos K d hx he
  rw [le_div_iff₀ hf]
  rw [mul_pow (C*ε)] at hz
  calc
    _ ≤ envelope K d C ε ^(k-(j.val+1)) * ((C*ε)^(j.val+1)*δ^(j.val+1)) *
        factor K d := by gcongr
    _ ≤ envelope K d C ε ^(k-(j.val+1)) *
        ((C*ε)^(j.val+1)*r)*(factor K d)^(j.val+1) := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity))
          (by positivity)) hf.le)
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    _ = envelope K d C ε ^(k-(j.val+1)) * envelope K d C ε ^(j.val+1) * r := by
      unfold envelope
      rw [mul_pow _ _ (j.val+1)]
      ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (show j.val+1 ≤ k by omega)]

private lemma total_bound (hk : k ≤ K) (hf : 0 < D)
    {r : ℝ} (hr : 0 ≤ r) (x : Fin k × Fin d → ℝ)
    (h : ∀ j, x j ≤ D^k * r / factor K d) :
    2*(K:ℝ)*(∑ j, x j) ≤ D^k*r := by
  have ha := factor_pos K d
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => h j))
    (by positivity : 0 ≤ 2*(K:ℝ))).trans ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ ha]
  have ht : 2*(K:ℝ)*(k*d:ℝ) ≤ factor K d :=
    le_trans (b:=2*(K:ℝ)*(K*d:ℝ)) (by gcongr) (le_add_of_nonneg_left zero_le_one)
  convert mul_le_mul_of_nonneg_right ht (show 0 ≤ D^k*r by positivity) using 1 <;> ring


omit [Fintype α] [DecidableEq α] in
theorem Append.step [Nonempty β] (h : Append B F P) (hF : Centered F C (ε*δ))
    (hk : 1 ≤ K) (hx : 0 < C) (he : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    Step Index.degree (entry B) (entry P) (envelope K d C ε) δ K := by
  have hf := envelope_pos K d hx he
  refine ⟨hk,hf,hd,hd',?_⟩
  rintro ⟨k,i,j,b⟩ hk'
  let u := fun p : Fin k × Fin d => Index.mk (k-(p.1.val+1)) i p.2 b
  let Y := fun p : Fin k × Fin d => pick b (blkM (F (p.1.val+1)) p.2 j)
  refine ⟨Fin k × Fin d, inferInstance, u, Y, ?_, h.extend .., ?_, ?_⟩
  · intro p
    simp only [u]; omega
  · apply total_bound hk' hf hd
    intro p
    change envelope K d C ε ^ (k-(p.1.val+1))*‖Y p‖ ≤ _
    apply local_bound hx he hd p.1
    · rw [show Y p = _ from rfl, pick_norm, mul_assoc C]
      exact hF.bound _ _ _
    exact pow_le_of_le_one hd hd' (by omega)
  · apply total_bound hk' hf (sq_nonneg _)
    intro p
    by_cases hp : p.1.val = 0
    · have hz : ntr (Y p) = 0 := by
        unfold Y
        rw [hp]
        exact pick_zero _ (hF.center _ _)
      rw [hz,norm_zero,mul_zero]
      exact div_nonneg (by positivity) (factor_pos ..).le
    change envelope K d C ε ^ (k-(p.1.val+1))*‖ntr (Y p)‖ ≤ _
    apply local_bound hx he (sq_nonneg _) p.1
    · apply (Quadratic.Endpoint.trace_bound _).trans
      unfold Y
      rw [pick_norm, mul_assoc C]
      exact hF.bound _ _ _
    exact pow_le_pow_of_le_one hd hd' (by omega)

structure Size (B : Series α d) (C ε r : ℝ) : Prop where
  initial : B 0 = 1
  estimate : ∀ K, 1 ≤ K → Accumulates Index.degree (entry B) K (envelope K d C ε) r

theorem Size.append [Nonempty α] [Nonempty β] {r : ℝ} (hb : Size B C ε r)
    (h : Append B F P) (hF : Centered F C (ε*δ))
    (hx : 0 < C) (he : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : r ≤ 1) :
    Size P C ε (r+δ^2) := by
  have hp : P 0 = 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change blkM (P 0) i j a b = _
    have hz := h 0 i j
    simp only [hb.initial,Fintype.sum_empty,add_zero] at hz
    rw [hz,← one_kronecker_one (m:=α) (n:=Fin d),blkM_kron]
    simp [Matrix.one_apply,Prod.ext_iff,ite_and,mul_ite,kroneckerMap_apply]
    split_ifs <;> simp_all [Matrix.one_apply]
  exact ⟨hp,fun K hk => (h.step hF hk hx he hd hd').accumulate
    (zero_degree hp) hr (hb.estimate K hk)⟩


def empty (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) : Series α d :=
  fun k => if k = 0 then 1 else 0

theorem Size.empty [Nonempty α] :
    Size (Laurent.empty α d) C ε 0 := by
  let B := Laurent.empty α d
  have h₀ : B 0 = 1 := by simp [B,Laurent.empty]
  refine ⟨h₀,?_⟩
  intro K _ v hvK
  clear hvK
  have hh : (weight Index.degree v = 0 → ‖ntr (word (entry B) v)‖ ≤ 1) ∧
      (weight Index.degree v ≠ 0 → word (entry B) v = 0) := by
    induction v with
    | nil => simp [ntr_one]
    | cons i v ih =>
      by_cases hi : i.degree = 0
      · obtain ⟨z,hz,hz'⟩ := zero_degree h₀ i hi
        simp only [word_cons,hz',Matrix.smul_mul,Matrix.one_mul,ntr_smul,norm_mul,
          weight_cons,hi,zero_add]
        exact ⟨fun hv => (mul_le_of_le_one_left (norm_nonneg _) hz).trans (ih.1 hv),
          fun hv => by rw [ih.2 hv,smul_zero]⟩
      have hz : entry B i = 0 := by
        have h₀ : blkM (0 : PairM α (Fin d)) i.i i.j = 0 := rfl
        cases h : i.adjoint <;> simp [entry,B,Laurent.empty,pick,hi,h,h₀]
      rw [weight_cons,word_cons,hz,Matrix.zero_mul]
      exact ⟨fun h => (hi (by omega)).elim, fun _ => rfl⟩
  split_ifs with hv
  · exact hh.1 hv
  change ‖ntr (word (entry B) v)‖ ≤ _
  rw [hh.2 hv,mul_zero]
  simp [ntr]

theorem Size.moment [Nonempty α] {r : ℝ} (hb : Size B C ε r) (hx : 0 < C)
    (he : 0 < ε) (hr : r ≤ 1) (n k : ℕ) (i j : Fin d) :
    Moment n (blkM (B k) i j) (envelope (1 + 2*k*2^n) d C ε ^ k) := by
  let L : List (Index d) := [⟨k,i,j,true⟩,⟨k,i,j,false⟩]
  let v : ℕ → List (Index d) := fun n => (List.replicate n L).flatten
  have hv (m : ℕ) : weight Index.degree (v m) = 2*k*m ∧
      word (entry B) (v m) = ((blkM (B k) i j)ᴴ * blkM (B k) i j)^m := by
    induction m with
    | zero => simp [v]
    | succ m ih =>
      rw [show v (m+1) = L ++ v m by simp [v,List.replicate_succ],weight_append,
        word_append,ih.1,ih.2,pow_succ']
      simp [L,entry,pick,two_mul,Nat.mul_succ,add_comm]
  have ht := hb.estimate (1+2*k*2^n) (by omega)
  have hd := envelope_pos (1+2*k*2^n) d hx he
  have hw := ht.bound hd hr (v (2^n)) (by rw [(hv _).1]; omega)
  refine Moment.of_ntr (by positivity) ?_
  rw [(hv _).1,(hv _).2] at hw
  rwa [← pow_mul,show k*(2*2^n) = 2*k*2^n by ring]

end Laurent
end Kpz.ThermalCurrent
