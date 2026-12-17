import Kpz.ThermalCurrent.VertexRootProjection

/-!
# Irreducible invariant summands

On a minimal invariant right ideal every intertwiner is scalar,
since its eigenspaces are invariant right ideals as well. The
support projection of a minimal ideal therefore supplies a single
irreducible summand.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder

variable {D I : Type} [Fintype D] [DecidableEq D]
    {T : I → Mat D} {M : Submodule ℂ (Mat D)} {P : Mat D}

lemma eigenvector (hne : M ≠ ⊥) (hp : ∀ X ∈ M, P * X ∈ M) :
    ∃ (z : ℂ) (Y : Mat D), Y ∈ M ∧ Y ≠ 0 ∧ P * Y = z • Y := by
  obtain ⟨X,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : Nontrivial M := ⟨⟨⟨X,hx⟩,0,fun he => hx' (congrArg Subtype.val he)⟩⟩
  let L := (LinearMap.mulLeft ℂ P).restrict (p:=M) hp
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue L
  obtain ⟨Y,hy⟩ := hz.exists_hasEigenvector
  exact ⟨z,Y,Y.property,fun he => hy.2 (Subtype.ext he),
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy.1)⟩

omit [DecidableEq D] in
private lemma minimal (h : Stable T M) (hne : M ≠ ⊥) :
    ∃ U : Submodule ℂ (Mat D), U ≤ M ∧ Stable T U ∧ U ≠ ⊥ ∧
      ∀ V : Submodule ℂ (Mat D), V ≤ U → Stable T V → V ≠ ⊥ → V = U := by
  classical
  let p : ℕ → Prop := fun n => ∃ V : Submodule ℂ (Mat D),
    V ≤ M ∧ Stable T V ∧ V ≠ ⊥ ∧ Module.finrank ℂ V = n
  have he : ∃ n, p n := ⟨_,M,le_rfl,h,hne,rfl⟩
  obtain ⟨U,hu,hU,hn,hd⟩ := Nat.find_spec he
  refine ⟨U,hu,hU,hn,fun V hv hV hn' => Submodule.eq_of_le_of_finrank_le hv ?_⟩
  rw [hd]
  exact Nat.find_min' he ⟨V,hv.trans hu,hV,hn',rfl⟩

theorem Stable.summand (h : Stable T M) (ht : ∀ i, (T i)ᴴ = T i) (hne : M ≠ ⊥) :
    ∃ P ∈ M, Block T P := by
  obtain ⟨U,hu,hU,hn,hm⟩ := minimal h hne
  obtain ⟨P,hp,hh,hi,hc,hf⟩ := hU.project ht
  refine ⟨P,hu hp,?_,hh,hi,hc,?_⟩
  · obtain ⟨X,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    intro hz
    have he := hf X hx
    rw [hz,zero_mul] at he
    exact hx' he.symm
  intro X hl hr hv
  have hx : X ∈ U := by simpa only [hl] using hU.right X P hp
  obtain ⟨z,Y,hy,hy',he⟩ := eigenvector hn (fun Z _ => hU.right Z X hx)
  let V := U ⊓ Module.End.eigenspace (LinearMap.mulLeft ℂ X) z
  have hmem (Z : Mat D) : Z ∈ V ↔ Z ∈ U ∧ X * Z = z • Z :=
    Submodule.mem_inf.trans (and_congr_right fun _ => Module.End.mem_eigenspace_iff)
  have hs : Stable T V := by
    constructor
    · intro i Z hz
      obtain ⟨ha,hb⟩ := (hmem Z).mp hz
      refine (hmem _).mpr ⟨hU.left _ _ ha,?_⟩
      rw [← mul_assoc,(hv i).eq,mul_assoc,hb,mul_smul_comm]
    intro W Z hz
    obtain ⟨ha,hb⟩ := (hmem Z).mp hz
    refine (hmem _).mpr ⟨hU.right _ _ ha,?_⟩
    rw [← mul_assoc,hb,smul_mul_assoc]
  have hny : V ≠ ⊥ := by
    intro hb
    have hyv := (hmem _).mpr ⟨hy,he⟩
    rw [hb,Submodule.mem_bot] at hyv
    exact hy' hyv
  have hvp : P ∈ V := by rw [hm V inf_le_left hs hny]; exact hp
  exact ⟨z,hr.symm.trans ((hmem _).mp hvp).2⟩


private def residual (M : Submodule ℂ (Mat D)) (P : Mat D) : Submodule ℂ (Mat D) :=
  M ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P)

private lemma residual_mem {Y : Mat D} :
    Y ∈ residual M P ↔ Y ∈ M ∧ P * Y = 0 := Iff.rfl

private lemma residual_stable (h : Stable T M) (hc : ∀ i, Commute P (T i)) :
    Stable T (residual M P) := by
  constructor
  · intro i X hx
    obtain ⟨hx,hz⟩ := residual_mem.mp hx
    refine residual_mem.mpr ⟨h.left _ _ hx,?_⟩
    rw [← mul_assoc,(hc i).eq,mul_assoc,hz,mul_zero]
  intro Y X hx
  obtain ⟨hx,hz⟩ := residual_mem.mp hx
  refine residual_mem.mpr ⟨h.right _ _ hx,?_⟩
  rw [← mul_assoc,hz,zero_mul]

private lemma resolution (ht : ∀ i, (T i)ᴴ = T i) (k : ℕ) (h : Stable T M)
    (hk : Module.finrank ℂ M < k) :
    ∃ (J : Type) (_ : Fintype J) (Q : J → Mat D),
      (∀ j, Q j ∈ M) ∧ (∀ j, Block T (Q j)) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧
      ∀ X ∈ M, (∑ j, Q j) * X = X := by
  induction k generalizing M with
  | zero => omega
  | succ k ih =>
    by_cases hn : M = ⊥
    · subst M
      refine ⟨Empty,inferInstance,Empty.elim,fun j => j.elim,fun j => j.elim,
        fun j => j.elim,?_⟩
      intro X hx
      rw [Submodule.mem_bot] at hx
      rw [hx,mul_zero]
    obtain ⟨P,hp,hP⟩ := h.summand ht hn
    have hd : residual M P < M := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro hle
      exact hP.nonzero (hP.idem.symm.trans (residual_mem.mp (hle hp)).2)
    obtain ⟨J,inst,Q,hq,hQ,ho,hf⟩ := ih (residual_stable h hP.inv)
      ((Submodule.finrank_lt_finrank_of_lt hd).trans_le (Nat.le_of_lt_succ hk))
    let U : Option J → Mat D := fun j => j.elim P Q
    refine ⟨Option J,inferInstance,U,?_,?_,?_,?_⟩
    · rintro (_ | j)
      · exact hp
      exact (residual_mem.mp (hq j)).1
    · rintro (_ | j)
      · exact hP
      exact hQ j
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · exact (residual_mem.mp (hq j)).2
      · change Q i * P = 0
        simpa only [conjTranspose_mul,hP.herm,(hQ i).herm,conjTranspose_zero] using
          congrArg Matrix.conjTranspose (residual_mem.mp (hq i)).2
      exact ho i j (fun he => hij (congrArg some he))
    intro X hx
    have hg : P * P * X = P * X := by rw [hP.idem]
    have hv : X - P * X ∈ residual M P :=
      residual_mem.mpr ⟨M.sub_mem hx (h.right X P hp),by rw [mul_sub,← mul_assoc,hg,sub_self]⟩
    have hq' : (∑ j, Q j) * P = 0 := by
      rw [Finset.sum_mul]
      exact sum_eq_zero fun j _ => by
        simpa only [conjTranspose_mul,hP.herm,(hQ j).herm,conjTranspose_zero] using
          congrArg Matrix.conjTranspose (residual_mem.mp (hq j)).2
    have he := hf _ hv
    rw [mul_sub,← mul_assoc,hq',zero_mul,sub_zero] at he
    rw [Fintype.sum_option]
    change (P + ∑ j, Q j) * X = X
    rw [add_mul,he]
    abel

theorem decompose (T : I → Mat D) (ht : ∀ i, (T i)ᴴ = T i) :
    ∃ (J : Type) (_ : Fintype J) (Q : J → Mat D),
      (∀ j, Block T (Q j)) ∧ (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ j, Q j = 1 := by
  have h : Stable T ⊤ := ⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩
  obtain ⟨J,inst,Q,_,hQ,ho,hf⟩ := resolution ht _ h (Nat.lt_succ_self _)
  exact ⟨J,inst,Q,hQ,ho,by simpa only [mul_one] using hf 1 (Submodule.mem_top)⟩

end Reduction
end Kpz.ThermalCurrent
