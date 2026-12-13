module

public import Squeezing.FieldGroundNoiseFamily

@[expose] public section

/-!
# From a weighted graph to a local spin interaction

An incidence bound on a single layer plus its vertical couplings
suffices for the entire bilayer. The same estimate works on graphs
of increasing degree as long as their incident weight remains bounded.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinTraces HybridCasimir
  OAT HybridCap

variable {n : ℕ} {ι : Type*} [Fintype ι] {l r : ι → Fin n} {p d : ι → ℝ}
  {a b : Fin n → ℝ} {J : ℝ}

theorem bond_supported (i j : Fin n) (p d : ℝ) : Supported {i,j} (bond i j p d) := by
  have ht (M : Single) : Supported {i,j} (localOp M i * localOp M j) :=
    .mul (.site _ (by simp)) (.site _ (by simp))
  exact .add (.smul _ (.add (.add (ht X) (ht Y)) (ht Z))) (.smul _ (ht Z))

theorem bond_norm (i j : Fin n) (p d : ℝ) : ‖bond i j p d‖ ≤ |p|+|d| := by
  have ht {M : Single} (hm : Pauli M) : ‖localOp M i * localOp M j‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (hm i).2 (hm j).2 (norm_nonneg _) zero_le_one).trans
      (one_mul _).le)
  have hd : ‖dotOp i j‖ ≤ 3 := by
    rw [dotOp]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [ht x_pauli,ht y_pauli,ht z_pauli]
  rw [bond]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [axial_norm i j (p+d),abs_add_le p d,abs_nonneg d,
    mul_le_mul_of_nonneg_left hd (abs_nonneg p)]

theorem graph_interaction (hJ : 0 ≤ J)
    (ho : OnSite (fun i => {l i,r i}) (fun i => |p i|+|d i|) J) :
    Interaction (graph l r p d) 2 J := by
  apply Interaction.of_sum _ _ _ (fun _ => bond_supported _ _ _ _)
    (fun _ => bond_norm _ _ _ _) _ _ hJ ho
  · exact fun _ => Finset.card_le_two
  exact fun _ => Finset.insert_nonempty _ _

def Budget (l r : ι → Fin n) (p d : ι → ℝ) (a b : Fin n → ℝ) (J : ℝ) : Prop :=
  ∀ x : Fin n, (∑ i, if x ∈ ({l i,r i} : Finset (Fin n)) then |p i|+|d i| else 0)
    + (|a x|+|b x|) ≤ J

theorem first_eq (i j : Fin n) : first i = first j ↔ i=j :=
  ⟨fun h => Fin.ext (congrArg (fun x : Fin (n+n) => x.val) h),congrArg _⟩

theorem second_eq (i j : Fin n) : second i = second j ↔ i=j := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    simp [second] at he
    exact Fin.ext he
  exact congrArg _

theorem Budget.interaction (w : Budget l r p d a b J) (hJ : 0 ≤ J) :
    Interaction (model l r p d a b) 2 J := by
  apply graph_interaction hJ
  intro x
  refine Fin.addCases (m:=n) (n:=n) ?_ ?_ x
  · intro i
    change (∑ j : ι ⊕ ι ⊕ Fin n, if first i ∈ _ then _ else _) ≤ _
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Finset.mem_insert,Finset.mem_singleton,first_eq,disjoint,or_false,
      ite_false,Finset.sum_const_zero,zero_add]
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mem_insert,
      Finset.mem_singleton] using! w i
  intro i
  have hz (x y : Fin n) : second x ≠ first y := (disjoint y x).symm
  change (∑ j : ι ⊕ ι ⊕ Fin n, if second i ∈ _ then _ else _) ≤ _
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    Finset.mem_insert,Finset.mem_singleton,second_eq,hz,false_or,or_false,
    ite_false,Finset.sum_const_zero,zero_add]
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mem_insert,
    Finset.mem_singleton] using! w i

end Squeezing.FieldGround.Layers
