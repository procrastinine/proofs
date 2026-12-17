import Kpz.ThermalRegister.CutIsometry

/-!
# Stabilization of a cut inclusion

Remote gates cancel exactly in an inclusion of a local observable.
Consequently the same finite window can be used for every finite
composition of left and right inclusions.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable {X : Joint α d (n+1)} {Y : Joint γ d (n+1)} {i : Fin (n+1)}

lemma site_first (h : (SU α i).Comm X) : (SU (α × γ) i).Comm (eA2 γ X) := by
  intro a b
  have he := congrArg (eA2 γ) (h a b)
  simpa only [SU_E,map_mul,eA2_site] using he

lemma site_second (h : (SU γ i).Comm Y) : (SU (α × γ) i).Comm (eB2 α Y) := by
  intro a b
  have he := congrArg (eB2 α) (h a b)
  simpa only [SU_E,map_mul,eB2_site] using he

lemma site_turn (h : (SU α i).Comm X) {U : Joint α d (n+1)}
    (hu : (SU α i).Comm U) : (SU α i).Comm (turnBy U X) :=
  (SU α i).comm_mul ((SU α i).comm_mul hu h) (adjoint_site hu)

lemma site_block (h : (SU α i).Comm X) (a b : α) :
    (siteMU i).Comm (block a b X) := by
  intro u v
  have he := congrArg (block a b) (h u v)
  simpa [SU_E,siteMU_E,block_mul,block_site,Matrix.one_apply,ite_smul] using he

lemma gate_onSite (R : Gate α d) (i : Fin (n+1)) : OnSite i (R.Rg i) := by
  intro A h
  exact (R.commute_siteHom_Rg h).1.symm

lemma disjoint_first (h : (SU γ i).Comm Y) (hx : OnSite i X) :
    Commute (eA2 γ X) (eB2 α Y) := by
  conv_rhs => rw [decompose Y]
  simp only [map_sum,map_mul,eB2_site]
  refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.mul_right ((hx.left γ) _ (site_block h a b)) ?_
  exact VB2_comm_eA2 (β:=γ) X a b

lemma disjoint_second (h : (SU α i).Comm X) (hy : OnSite i Y) :
    Commute (eB2 α Y) (eA2 γ X) := by
  conv_rhs => rw [decompose X]
  simp only [map_sum,map_mul,eA2_site]
  refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.mul_right ((hy.right α) _ (site_block h a b)) ?_
  exact VA2_comm_eB2 (α:=α) Y a b

lemma gates_first (R : Gate α d) (k l : ℕ)
    (h : ∀ i, k ≤ i.val → (SU γ i).Comm Y) :
    Commute (eA2 γ (R.Pk k l)) (eB2 α Y) := by
  induction l with
  | zero => rw [Gate.Pk,map_one]; exact Commute.one_left _
  | succ l ih =>
    rw [Gate.Pk,map_mul]
    refine Commute.mul_left ?_ ih
    split
    · exact disjoint_first (h _ (Nat.le_add_right _ _)) (gate_onSite R _)
    · rw [map_one]; exact Commute.one_left _

lemma gates_second (S : Gate γ d) (l : ℕ) (hl : l ≤ n+1)
    (h : ∀ i, i.val < l → (SU α i).Comm X) :
    Commute (eB2 α (S.Uk l)) (eA2 γ X) := by
  induction l with
  | zero => rw [Gate.Uk,map_one]; exact Commute.one_left _
  | succ l ih =>
    rw [S.Uk_succ hl,map_mul]
    exact Commute.mul_left (disjoint_second (h _ (Nat.lt_succ_self _)) (gate_onSite S _))
      (ih (by omega) (fun j hj => h j (by omega)))

variable [NeZero d]

lemma tail_split [Nonempty α] (R : Gate α d) (hk : k ≤ l) (hl : l ≤ n+1) :
    (tailRow R k : Joint α d (n+1)) = tailRow R l * R.Pk k (l-k) := by
  have hu : R.Uk (r:=n+1) l = R.Pk k (l-k) * R.Uk k := by
    rw [← R.Uk_add,Nat.add_sub_of_le hk]
  have he := tail_mul R hl
  rw [hu,← Matrix.mul_assoc,← tail_mul R (hk.trans hl)] at he
  have he' := congrArg (fun Z => Z * (R.Uk k)ᴴ) he
  simpa only [Matrix.mul_assoc,(R.Uk_unitary k).2,Matrix.mul_one] using he'.symm

lemma truncate_right [Nonempty α] (R : Gate α d) (hk : k ≤ l) (hl : l ≤ n+1)
    (h : ∀ i, l ≤ i.val → (SU γ i).Comm Y) :
    includeRight R k Y = turnBy (eA2 γ (R.Pk k (l-k)))ᴴ (eB2 α Y) := by
  have hc : Commute (eA2 γ (tailRow R l)) (eB2 α Y) := gates_first R l _ h
  have hu := left_unit (γ:=γ) (tail_unit (n:=n+1) R l).1
  rw [includeRight_apply,tail_split R hk hl,map_mul,Matrix.conjTranspose_mul,← turnBy_comp]
  congr 1
  rw [turnBy,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,← hc.eq,
    ← Matrix.mul_assoc,hu,Matrix.one_mul]

lemma truncate_left [Nonempty γ] (S : Gate γ d) (hk : l ≤ k) (hl : l ≤ n+1)
    (h : ∀ i, i.val < l → (SU α i).Comm X) :
    includeLeft S k X = turnBy (eB2 α (S.Pk l (k-l))) (eA2 γ X) := by
  have hc := gates_second S l hl h
  have he : S.Uk (r:=n+1) k = S.Pk l (k-l) * S.Uk l := by
    rw [← S.Uk_add,Nat.add_sub_of_le hk]
  rw [includeLeft_apply,he,map_mul,← turnBy_comp]
  exact congrArg _ (turnBy_move (mul_eq_one_comm.mp (right_unit (S.Uk_unitary l).1)) hc)


lemma pk_right [Nonempty α] (R : Gate α d) (h : k+l ≤ i.val) :
    (SU α i).Comm (R.Pk k l) := by
  have he : R.Pk (r:=n+1) k l = R.Uk (k+l) * (R.Uk k)ᴴ := by
    rw [R.Uk_add,Matrix.mul_assoc,(R.Uk_unitary k).2,Matrix.mul_one]
  rw [he]
  exact (SU α i).comm_mul (R.comm_Uk_right _ h).1 (R.comm_Uk_right k (by omega)).2

lemma includeRight_away [Nonempty α] (R : Gate α d)
    (h : (SU γ i).Comm Y) (h' : k ≤ i.val → ∀ j, i.val ≤ j.val → (SU γ j).Comm Y) :
    (SU (α × γ) i).Comm (includeRight R k Y) := by
  by_cases hi : k ≤ i.val
  · rw [truncate_right R hi i.isLt.le (h' hi)]
    exact site_turn (site_second h) (adjoint_site (site_first (pk_right R (by omega))))
  · exact site_turn (site_second h)
      (adjoint_site (site_first (R.comm_Pk k (not_le.mp hi) _).1))

lemma includeLeft_away [Nonempty γ] (S : Gate γ d)
    (h : (SU α i).Comm X) (h' : i.val < k → ∀ j, j.val ≤ i.val → (SU α j).Comm X) :
    (SU (α × γ) i).Comm (includeLeft S k X) := by
  by_cases hi : i.val < k
  · rw [truncate_left S (l:=i.val+1) hi i.isLt (fun j hj => h' hi j (by omega))]
    exact site_turn (site_first h) (site_second (S.comm_Pk (i.val+1) (Nat.lt_succ_self _) _).1)
  · exact site_turn (site_first h) (site_second (S.comm_Uk_right k (not_lt.mp hi)).1)

variable {r : ℕ} {U : Joint α d (edges n+1)} {V : Joint γ d (edges n+1)}

lemma Middle.right [Nonempty α] (h : Middle n r V) (R : Gate α d) :
    Middle n r (includeRight R (n+2) V) := by
  intro b j hj
  refine includeRight_away R (h b j hj) (fun hj' u hu => h b u ?_)
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hj ⊢ <;> omega

lemma Middle.left [Nonempty γ] (h : Middle n r U) (S : Gate γ d) :
    Middle n r (includeLeft S (n+2) U) := by
  intro b j hj
  refine includeLeft_away S (h b j hj) (fun hj' u hu => h b u ?_)
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hj ⊢ <;> omega

lemma LocalCut.right [Nonempty α] {A : CutSeries γ d} (h : LocalCut A) (R : Gate α d) :
    LocalCut (fun n => includeRight R (n+2) (A n)) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨B,hB⟩ := h.bound
  exact ⟨⟨r,hr.mono (fun _ e => e.right R)⟩,⟨B,hB.mono (fun n e =>
    (NonUnitalStarAlgHom.norm_apply_le (includeRight (γ:=γ) R _) (A n)).trans e)⟩⟩

lemma LocalCut.left [Nonempty γ] {A : CutSeries α d} (h : LocalCut A) (S : Gate γ d) :
    LocalCut (fun n => includeLeft S (n+2) (A n)) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨B,hB⟩ := h.bound
  exact ⟨⟨r,hr.mono (fun _ e => e.left S)⟩,⟨B,hB.mono (fun n e =>
    (NonUnitalStarAlgHom.norm_apply_le (includeLeft (α:=α) S _) (A n)).trans e)⟩⟩

end Auxiliary
end Kpz.ThermalTransport
