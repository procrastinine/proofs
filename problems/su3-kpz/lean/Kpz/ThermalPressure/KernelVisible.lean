import Kpz.ThermalPressure.KernelAdjoint
import Kpz.Yangian.BlockExchange
import Kpz.ThermalCurrent.VertexReachAbsorption

/-!
# Register matrices that commute with a unitary exchange

Consider a unitary gate that conserves the sum of a register spin and a
site spin, and that exchanges the two orders of a level-one charge. If a
register matrix commutes with this gate, then it commutes with the register
spin and with the register part of the level-one charge. The reason is that
the commutator with the charge is conjugated by the gate to itself plus a
term orthogonal to it, while conjugation by a unitary preserves the trace
norm. The argument works at every nontrivial site, for registers that
may be reducible, and at each rapidity separately.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent
open scoped Kronecker ComplexOrder

namespace Kpz.ThermalPressure.Kernel

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The site spins on the joint space of a register and a site. -/
abbrev onSite (V : LaxFamily.Rep G (Fin d)) (a : Fin N) : PairM α (Fin d) := siteHom α (Fin d) (V.T a)

/-- A register spin `T` with a level-one charge `J`, exchanged by a unitary gate. -/
structure Exchanged (V : LaxFamily.Rep G (Fin d)) (T J : Fin N → Mat α) (W : PairM α (Fin d)) :
    Prop where
  unit : Wᴴ * W = 1
  block : BlockExchange G (onSite V) 0 (fun a => auxHom α (Fin d) (T a))
    (fun a => auxHom α (Fin d) (J a)) W

omit [NeZero d] [Nonempty α] in
lemma structure_injective {E : Type*} [AddCommGroup E] [Module ℂ E] {Y : Fin N → E}
    (h : ∀ a c, ∑ b, (G.f a b c : ℂ) • Y b = 0) (b : Fin N) : Y b = 0 := by
  have hs : ∑ a, ∑ c, (G.f a b c : ℂ) • ∑ b', (G.f a b' c : ℂ) • Y b' = 0 := by
    simp only [h,smul_zero,sum_const_zero]
  have hc (b' : Fin N) : ∑ a, ∑ c, (G.f a b c : ℂ) * G.f a b' c =
      if b = b' then (G.Cadj:ℂ) else 0 := by
    have he := G.casimir b b'
    rw [← Complex.ofReal_inj] at he
    rw [Complex.ofReal_sum] at he
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_zero] at he
    exact he
  have he : (G.Cadj:ℂ) • Y b = 0 := by
    rw [← hs]
    calc
      _ = ∑ b', (∑ a, ∑ c, (G.f a b c : ℂ) * G.f a b' c) • Y b' := by
        simp only [hc,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
      _ = ∑ a, ∑ b', ∑ c, ((G.f a b c : ℂ) * G.f a b' c) • Y b' := by
        simp only [sum_smul]
        rw [sum_comm]
      _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        simp only [smul_sum,smul_smul]
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast G.Cadj_pos.ne')

namespace Exchanged

variable {T J : Fin N → Mat α} {W : PairM α (Fin d)} (h : Exchanged V T J W)
include h

omit [NeZero d] [Nonempty α] in
lemma spin_silent {X : Mat α} (hx : Commute (auxHom α (Fin d) X) W) (a : Fin N) :
    Commute (auxHom α (Fin d) (adM (T a) X)) W := by
  have hs : adM (onSite V a + auxHom α (Fin d) (T a)) (auxHom α (Fin d) X) =
      auxHom α (Fin d) (adM (T a) X) := by
    simp only [ad_apply,map_sub,map_mul,Matrix.add_mul,Matrix.mul_add]
    rw [aux_site_comm X (V.T a)]
    abel
  rw [← hs,ad_apply]
  have hp := (h.block.spin a).symm
  exact (hp.mul_left hx).sub_left (hx.mul_left hp)

omit [NeZero d] [Nonempty α] in
/-- The commutator with the charge, conjugated by the gate. -/
lemma returned {X : Mat α} (hx : Commute (auxHom α (Fin d) X) W) (a : Fin N) :
    let Y := fun b => adM (T b) X
    let K := adM (J a) X - twist G T Y a
    let Θ := twist G (onSite V) (fun b => auxHom α (Fin d) (Y b)) a
    W * auxHom α (Fin d) K = (auxHom α (Fin d) K - (2:ℂ) • Θ) * W := by
  intro Y K Θ
  have hy (b : Fin N) : Commute W (auxHom α (Fin d) (Y b)) := (h.spin_silent hx b).symm
  have hs : Θ = adM (twist G (onSite V) (fun b => auxHom α (Fin d) (T b)) a)
      (auxHom α (Fin d) X) := by
    simp only [Θ,twist,ad_apply,sum_mul,mul_sum,← sum_sub_distrib,smul_mul_assoc,mul_smul_comm,
      ← smul_sub]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    congr 1
    simp only [Y,ad_apply,map_sub,map_mul,Matrix.mul_sub,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (auxHom α (Fin d) X),aux_site_comm X (V.T c),Matrix.mul_assoc]
  have hp := (commute_twist_sum (G:=G) (T:=fun b => auxHom α (Fin d) (Y b)) h.block.spin hy a).eq
  have ho := h.block.order a
  have ht : twist G (fun b => auxHom α (Fin d) (T b)) (fun b => auxHom α (Fin d) (Y b)) a =
      auxHom α (Fin d) (twist G T Y a) := (twist_map _ _ _ _).symm
  rw [ht] at hp
  simp only [Pi.zero_apply,zero_add] at ho
  set τ := twist G (onSite V) (fun b => auxHom α (Fin d) (T b)) a
  set j := auxHom α (Fin d) (J a)
  set x := auxHom α (Fin d) X
  set P := auxHom α (Fin d) (twist G T Y a)
  have hc : W * (adM j x + Θ) = (adM j x - Θ) * W := by
    rw [hs]
    calc
      _ = W * (j+τ) * x - W * x * (j+τ) := by rw [ad_apply,ad_apply]; noncomm_ring
      _ = (j-τ) * W * x - x * W * (j+τ) := by rw [ho,hx.eq]
      _ = (j-τ) * (x * W) - x * ((j-τ) * W) := by rw [Matrix.mul_assoc,← hx.eq,Matrix.mul_assoc x,ho]
      _ = _ := by rw [ad_apply,ad_apply]; noncomm_ring
  have hK : auxHom α (Fin d) K = adM j x - P := by
    simp only [K,P,j,x,map_sub,ad_apply,map_mul]
  rw [hK]
  have e₁ : W * (adM j x - P) = W * (adM j x + Θ) - W * (Θ + P) := by noncomm_ring
  rw [e₁,hc,hp,← sub_mul]
  congr 1
  module

/-- A register matrix that commutes with the gate commutes with the register spin. -/
theorem commutes_spin (hv : 0 < V.cT) {X : Mat α} (hx : Commute (auxHom α (Fin d) X) W)
    (b : Fin N) : adM (T b) X = 0 := by
  refine structure_injective (G:=G) (Y:=fun b => adM (T b) X) (fun a c => ?_) b
  have hr := h.returned hx a
  set Y := fun b => adM (T b) X
  set K := adM (J a) X - twist G T Y a
  set Θ := twist G (onSite V) (fun b => auxHom α (Fin d) (Y b)) a
  dsimp only at hr
  let Z (c : Fin N) : Mat α := ∑ b, ((-1/2 : ℂ) * G.f a b c) • Y b
  have hΘ : Θ = ∑ c, Z c ⊗ₖ V.T c := by
    simp only [Θ,twist,Z,sum_kron,smul_kronecker]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
    rw [onSite,auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hz : ntr ((auxHom α (Fin d) K)ᴴ * Θ) = 0 := by
    rw [hΘ,mul_sum,ntr_sum]
    refine sum_eq_zero fun c _ => ?_
    rw [auxHom_apply,conjTranspose_kronecker,← mul_kronecker_mul,ntr_kronecker,conjTranspose_one,
      Matrix.one_mul,V.ntr_T,mul_zero]
  have hq : ntr (Θᴴ * auxHom α (Fin d) K) = 0 := by
    have := congrArg star hz
    rwa [← ntr_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at this
  have hn : ntr (Θᴴ * Θ) = 0 := by
    have hu : W * Wᴴ = 1 := mul_eq_one_comm.mp h.unit
    have h₁ : ntr ((W * auxHom α (Fin d) K)ᴴ * (W * auxHom α (Fin d) K)) =
        ntr ((auxHom α (Fin d) K)ᴴ * auxHom α (Fin d) K) := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,h.unit,Matrix.one_mul]
    have h₂ (B : PairM α (Fin d)) : ntr ((B * W)ᴴ * (B * W)) = ntr (Bᴴ * B) := by
      rw [conjTranspose_mul,Matrix.mul_assoc,ntr_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,hu,
        Matrix.mul_one]
    rw [hr,h₂,conjTranspose_sub,conjTranspose_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,ntr_sub,ntr_sub,ntr_sub,
      ntr_smul,ntr_smul,ntr_smul,ntr_smul,hz,hq] at h₁
    have h₃ : star (2:ℂ) * (2 * ntr (Θᴴ * Θ)) = 0 := by linear_combination h₁
    simpa using h₃
  have hO : Θ = 0 := by
    have hd : ((Fintype.card (α × Fin d) : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left hd)
  have hc : (V.cT:ℂ) • Z c = 0 := by
    have ht : trR (Θ * ((1 : Mat α) ⊗ₖ V.T c)) = 0 := by
      rw [hO,Matrix.zero_mul]
      ext; simp [trR]
    have hs (c' : Fin N) : trR (Z c' ⊗ₖ V.T c' * ((1 : Mat α) ⊗ₖ V.T c)) =
        (if c' = c then (V.cT:ℂ) else 0) • Z c' := by
      rw [← mul_kronecker_mul,Matrix.mul_one,trR_kron,V.trace_orth]
    rw [hΘ,sum_mul,show trR (∑ c', Z c' ⊗ₖ V.T c' * ((1 : Mat α) ⊗ₖ V.T c)) =
      ∑ c', trR (Z c' ⊗ₖ V.T c' * ((1 : Mat α) ⊗ₖ V.T c)) from map_sum trRL _ _] at ht
    simpa only [hs,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true] using ht
  have hz₀ := (smul_eq_zero.mp hc).resolve_left (by exact_mod_cast hv.ne')
  have : (-1/2:ℂ) • ∑ b, (G.f a b c : ℂ) • Y b = 0 := by
    rw [← hz₀,smul_sum]
    exact sum_congr rfl fun b _ => by rw [smul_smul]
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

/-- Such a matrix commutes with the level-one charge as well, if that charge is a vector. -/
theorem commutes_charge (hv : 0 < V.cT)
    (hj : ∀ b a, adM (T b) (J a) = Complex.I • ∑ c, (G.f b a c : ℂ) • J c)
    {X : Mat α} (hx : Commute (auxHom α (Fin d) X) W) (a : Fin N) : adM (J a) X = 0 := by
  have hs := h.commutes_spin hv hx
  have hk (a : Fin N) : Commute (auxHom α (Fin d) (adM (J a) X)) W := by
    have hr := h.returned hx a
    simp only [hs,twist,map_zero,mul_zero,smul_zero,sum_const_zero,sub_zero] at hr
    exact hr.symm
  refine structure_injective (G:=G) (Y:=fun a => adM (J a) X) (fun b c => ?_) a
  have he := h.commutes_spin hv (hk c) b
  have hj' : adM (T b) (adM (J c) X) = adM (adM (T b) (J c)) X + adM (J c) (adM (T b) X) := by
    simp only [ad_apply]; noncomm_ring
  rw [hj',hs b,map_zero,add_zero,hj] at he
  have hl : adM (Complex.I • ∑ e, (G.f b c e : ℂ) • J e) X =
      Complex.I • ∑ e, (G.f b c e : ℂ) • adM (J e) X := by
    simp only [ad_apply,Matrix.smul_mul,Matrix.mul_smul,sum_mul,mul_sum,← smul_sub,← sum_sub_distrib]
  rw [hl] at he
  have h₀ := (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  calc
    _ = -∑ e, (G.f b c e : ℂ) • adM (J e) X := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [G.f_anti23,Complex.ofReal_neg,neg_smul]
    _ = 0 := by rw [h₀,neg_zero]

omit [NeZero d] [Nonempty α] in
lemma adjoint (ht : ∀ a, (T a)ᴴ = T a) (a : Fin N) :
    W * auxHom α (Fin d) (J a - (J a)ᴴ) = auxHom α (Fin d) (J a - (J a)ᴴ) * W := by
  have ho := h.block.order a
  simp only [Pi.zero_apply,zero_add] at ho
  set τ := twist G (onSite V) (fun b => auxHom α (Fin d) (T b)) a
  set j := auxHom α (Fin d) (J a)
  have hu : W * Wᴴ = 1 := mul_eq_one_comm.mp h.unit
  have hτ : τᴴ = τ := by
    simp only [τ,twist,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,conjTranspose_auxHom,
      ht,onSite,conjTranspose_siteHom,V.herm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [aux_site_comm]
    congr 1
    simp
  have hs := congrArg conjTranspose ho
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_add,conjTranspose_sub,hτ] at hs
  have hj : W * (jᴴ + τ) = (jᴴ - τ) * W := by
    calc
      _ = W * ((jᴴ + τ) * Wᴴ) * W := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,h.unit,Matrix.mul_one]
      _ = _ := by rw [hs,← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [map_sub,← conjTranspose_auxHom]
  change W * (j - jᴴ) = (j - jᴴ) * W
  calc
    _ = W * (j + τ) - W * (jᴴ + τ) := by noncomm_ring
    _ = _ := by rw [ho,hj]; noncomm_ring

/-- The level-one charge of a unitary exchange is Hermitian. -/
theorem charge_herm (hv : 0 < V.cT) (ht : ∀ a, (T a)ᴴ = T a)
    (hj : ∀ b a, adM (T b) (J a) = Complex.I • ∑ c, (G.f b a c : ℂ) • J c) (a : Fin N) :
    (J a)ᴴ = J a := by
  have hs (b c : Fin N) := h.commutes_spin hv (h.adjoint ht c).symm b
  refine (sub_eq_zero.mp (structure_injective (G:=G) (Y:=fun a => J a - (J a)ᴴ)
    (fun b c => ?_) a)).symm
  have hd : adM (T b) (J c - (J c)ᴴ) = Complex.I • ∑ e, (G.f b c e : ℂ) • (J e - (J e)ᴴ) := by
    have hstar : adM (T b) (J c)ᴴ = -(adM (T b) (J c))ᴴ := by
      simp only [ad_apply,conjTranspose_sub,conjTranspose_mul,ht]; abel
    rw [map_sub,hstar,hj,conjTranspose_smul,conjTranspose_sum]
    simp only [conjTranspose_smul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,smul_sub,
      sum_sub_distrib]
    module
  have h₀ := (smul_eq_zero.mp (hd.symm.trans (hs b c))).resolve_left Complex.I_ne_zero
  calc
    _ = -∑ e, (G.f b c e : ℂ) • (J e - (J e)ᴴ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [G.f_anti23,Complex.ofReal_neg,neg_smul]
    _ = 0 := by rw [h₀,neg_zero]

end Exchanged

/-- A unitary exchange absorbs register matrices if only scalars commute with its charges. -/
theorem Exchanged.absorbs {T J : Fin N → Mat α} {R : Gate α d} (h : Exchanged V T J R.R)
    (hv : 0 < V.cT) (ht : ∀ a, (T a)ᴴ = T a)
    (hj : ∀ b a, adM (T b) (J a) = Complex.I • ∑ c, (G.f b a c : ℂ) • J c)
    (hc : ∀ X, (∀ a, Commute X (T a)) → (∀ a, Commute X (J a)) → ∃ z : ℂ, X = z • 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ R.Absorbs C c 1 := by
  let A : Fin N ⊕ Fin N → Mat α := Sum.elim T J
  let g : Fin N ⊕ Fin N → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
  let τ (a : Fin N) : PairM α (Fin d) := twist G (onSite V) (fun b => auxHom α (Fin d) (T b)) a
  have hτ (a : Fin N) : τ a ∈ Reach.lower A g d 2 := by
    refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    have hm := Reach.lower_mem A (g:=g) (n:=2) (w:=[Sum.inl b]) (by simp [Reach.degree,g]) (V.T c)
    rw [onSite,← aux_site_comm,auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,
      Matrix.one_mul]
    simpa [Reach.product,A] using hm
  have hz (a : Fin N) : onSite (α:=α) V a ∈ Reach.lower A g d 1 := by
    have hm := Reach.lower_mem A (g:=g) (n:=1) (w:=[]) (by simp [Reach.degree]) (V.T a)
    rw [onSite,siteHom_apply]
    simpa [Reach.product] using hm
  have rel : Reach.Triangular R A g
      (Sum.elim (fun a => onSite V a + auxHom α (Fin d) (T a))
        (fun a => 0 + auxHom α (Fin d) (J a) + τ a))
      (Sum.elim (fun a => onSite V a + auxHom α (Fin d) (T a))
        (fun a => 0 + auxHom α (Fin d) (J a) - τ a)) := by
    refine ⟨?_,?_,?_⟩
    · rintro (a|a)
      · exact (h.block.spin a).eq
      · exact h.block.order a
    · rintro (a|a)
      · simp only [Sum.elim_inl,A,g,auxHom_apply,add_sub_cancel_right]
        exact hz a
      · simp only [Sum.elim_inr,A,g,auxHom_apply,zero_add,add_sub_cancel_left]
        exact hτ a
    · rintro (a|a)
      · simp only [Sum.elim_inl,A,g,auxHom_apply,add_sub_cancel_right]
        exact hz a
      · simp only [Sum.elim_inr,A,g,auxHom_apply,zero_add,sub_sub_cancel_left]
        exact Submodule.neg_mem _ (hτ a)
  refine rel.absorbs ?_ (fun X hx => hc X (fun a => hx (Sum.inl a)) fun a => hx (Sum.inr a))
    fun X hx => ?_
  · rintro (a|a)
    · exact ht a
    · exact h.charge_herm hv ht hj a
  · refine hc X (fun a => ?_) fun a => ?_
    · exact (sub_eq_zero.mp (h.commutes_spin hv hx a)).symm
    · exact (sub_eq_zero.mp (h.commutes_charge hv hj hx a)).symm

end Kpz.ThermalPressure.Kernel
