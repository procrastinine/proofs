import Kpz.ThermalCurrent.VertexNorm
import Kpz.ThermalTransport.Train
import Kpz.Yangian.Differentiated

/-!
# Telescoping a differentiated Yang–Baxter equation

The tangent matrix at the chosen rapidity need not be scalar. It
replaces one gate in a product. Each insertion at an interior site
occurs with two opposite signs, leaving a logarithmic derivative at
each end of the sweep.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace TraceTrain

variable [NeZero d] {η : Bond d} {R : Gate α d}
    {h : PairM (Fin d) (Fin d)} {D : PairM α (Fin d)}

/-- The two-site commutator needed for a single sweep. -/
def Relation (h : PairM (Fin d) (Fin d)) (R : Gate α d) (D : PairM α (Fin d)) : Prop :=
  Complex.I • adM (emb23 h) (emb13 (κ := Fin d) R.R * emb12 R.R) =
    emb13 D * emb12 R.R - emb13 R.R * emb12 D

theorem Relation.frame (he : η.h = toCfg h) (hr : Relation h R D)
    (b : ℤ) {k : ℕ} (hk : k + 2 ≤ n) :
    Complex.I • adM (siteHom α _ (η.bondF b n (b+k)))
        (R.Rg ⟨k+1,hk⟩ * R.Rg ⟨k,by omega⟩) =
      thA ⟨k+1,hk⟩ D * R.Rg ⟨k,by omega⟩ - R.Rg ⟨k+1,hk⟩ * thA ⟨k,by omega⟩ D := by
  rw [Relation,ad_apply] at hr
  have hf := congrArg (th2 (α:=α) (⟨k,by omega⟩ : Fin n) ⟨k+1,hk⟩ (by simp)) hr
  simp only [map_smul,map_sub,map_mul,th2_emb12,th2_emb13,th2_emb23 hk b] at hf
  rw [Gate.bondF_eq_padL η b hk,he]
  exact hf

private theorem extend {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B P Q U V W X : Matrix ι ι ℂ}
    (hAP : A * P = P * A) (hBU : B * U = U * B)
    (ih : Complex.I • adM A (Q*U) = V*U - Q*U*X)
    (hs : Complex.I • adM B (P*Q) = W*Q - P*V) :
    Complex.I • adM (A+B) (P*(Q*U)) = W*(Q*U) - P*(Q*U)*X := by
  have he : adM (A+B) (P*(Q*U)) = P * adM A (Q*U) + adM B (P*Q) * U := by
    simp only [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul]
    rw [← Matrix.mul_assoc A P,hAP,Matrix.mul_assoc _ B U,hBU]
    noncomm_ring
  rw [he,smul_add,← mul_smul_comm,← smul_mul_assoc,ih,hs]
  noncomm_ring

/-- The cancellation identity on each initial segment, before multiplying
by the unitary at the right endpoint. -/
theorem Relation.prefix (he : η.h = toCfg h) (hr : Relation h R D) (b : ℤ) :
    ∀ (k : ℕ) (hk : k+1 ≤ n),
    Complex.I • adM (siteHom α _ (∑ j ∈ range k, η.bondF b n (b+j))) (R.Uk (k+1)) =
      thA ⟨k,hk⟩ D * R.Uk k - R.Uk (k+1) * thA ⟨0,by omega⟩ (R.Rᴴ * D)
  | 0, hk => by
    rw [R.Uk_succ (by omega),map_mul (thA _) R.Rᴴ D,thA_conjTranspose]
    simp only [range_zero,sum_empty,map_zero,ad_apply,Matrix.zero_mul,Matrix.mul_zero,
      sub_self,smul_zero,Gate.Uk,Matrix.mul_one]
    rw [← Matrix.mul_assoc]
    have hu := (R.Rg_unitary (⟨0,hk⟩ : Fin n)).2
    erw [hu,Matrix.one_mul,sub_self]
  | k+1, hk => by
    have ih := Relation.prefix he hr b k (by omega)
    rw [R.Uk_succ (k:=k+1) hk]
    rw [R.Uk_succ (k:=k) (by omega)] at ih ⊢
    rw [sum_range_succ,map_add]
    refine extend ?_ ?_ ih (hr.frame he b (k:=k) hk)
    · have hc : (siteMU (⟨k+1,hk⟩ : Fin n)).Comm
          (∑ j ∈ range k, η.bondF b n (b+j)) :=
        (siteMU _).comm_sum _ (fun j hj => by
          have := mem_range.mp hj
          exact η.comm_bondF b (b+j) _ (by simp only; omega) (by simp only; omega))
      exact (R.commute_siteHom_Rg (fun a c => hc a c)).1.eq
    · exact (R.commute_Uk k (fun j hj => R.comm_bond_Rg η b k j (by omega) (by omega))).1.eq

theorem Relation.interval (he : η.h = toCfg h) (hr : Relation h R D) (n : ℕ) :
    Complex.I • adM (free η α n) R.Ug =
      thA (endSite true n) (D * R.Rᴴ) * R.Ug -
      R.Ug * thA (endSite false n) (R.Rᴴ * D) := by
  rw [free,Gate.HZ_succ,← R.Uk_eq_Ug,hr.prefix he 0 n le_rfl]
  congr 1
  rw [map_mul,thA_conjTranspose,R.Uk_succ (k:=n) (Nat.lt_succ_self n),Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (R.Rg _)]
  let i := endSite true n
  change thA i D * R.Uk n = thA i D * (((R.Rg i)ᴴ * R.Rg i) * R.Uk n)
  rw [(R.Rg_unitary i).1,Matrix.one_mul]

omit [NeZero d] in
private theorem term {n : ℕ} (i : Fin (n+1)) (X : PairM α (Fin d))
    (hX : ‖X‖ ≤ ‖D‖) : Perturbation i (Train.herm (Complex.I • thA i X)) ‖D‖ where
  site := by
    intro Y hY
    rw [Train.herm,conjTranspose_smul,← thA_conjTranspose]
    exact (((commute_siteHom_thA (fun a b => hY a b) X).symm.smul_left _).add_left
      ((commute_siteHom_thA (fun a b => hY a b) Xᴴ).symm.smul_left _)).smul_left _
  herm := Train.herm_star _
  bound := by
    refine (Train.herm_le _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    exact (norm_vertex i X).trans hX

variable [Nonempty α]

theorem Relation.train_data (he : η.h = toCfg h) (hr : Relation h R D) :
    ∃ T : Train η R, T.B = ‖D‖ ∧
    ∀ n b, T.C n b = Train.herm (Complex.I • thA (endSite b n)
      (if b then D * R.Rᴴ else R.Rᴴ * D)) := by
  let X : Bool → PairM α (Fin d) := fun b => if b then D * R.Rᴴ else R.Rᴴ * D
  have hx (b : Bool) : ‖X b‖ ≤ ‖D‖ := by
    have hu := norm_unitary R.unit_left
    cases b
    · exact (norm_mul_le R.Rᴴ D).trans_eq (by rw [l2_opNorm_conjTranspose,hu,one_mul])
    · exact (norm_mul_le D R.Rᴴ).trans_eq (by rw [l2_opNorm_conjTranspose,hu,mul_one])
  refine ⟨⟨fun n b => Train.herm (Complex.I • thA (endSite b n) (X b)), ‖D‖,
    fun n b => term (endSite b n) _ (hx b),?_⟩,rfl,fun _ _ => rfl⟩
  intro n
  apply Train.herm_slide R.Ug_unitary.2 R.Ug_unitary.1 (free_herm η)
  have ht := hr.interval he n
  have hs := Train.slide_of_tel (w:=1) (ht.trans (by rw [Complex.ofReal_one,one_smul]))
  rw [Complex.ofReal_one,mul_one] at hs
  exact hs

theorem Relation.train (he : η.h = toCfg h) (hr : Relation h R D) :
    ∃ T : Train η R, T.B = ‖D‖ := by
  obtain ⟨T,hT,_⟩ := hr.train_data he
  exact ⟨T,hT⟩

end TraceTrain
end Kpz.ThermalCurrent
