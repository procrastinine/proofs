import Kpz.YangianCorrected.IrreducibleModule
import Kpz.YangianCorrected.LinearPencil
import Kpz.YangianCorrected.CoordinateSpin
import Mathlib.Algebra.Lie.Sl2

/-!
# Irreducible modules as quotients of products of doublets

Let the spin of an irreducible module be nonzero. The intertwiner of its two
products with a doublet is a polynomial in the rapidity up to a scalar, and
it is singular at some rapidity. There its kernel or its range contains no
vector of the largest weight of the product. An irreducible submodule of this
kernel or range has a smaller highest weight. By duality the initial module
is a quotient of the product of this submodule with a doublet. Repeating the
step gives a finite product of doublets.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix Module Module.End
attribute [local instance 100] LieRing.ofAssociativeRing

private instance : Finite Axis :=
  Finite.of_surjective (fun i : Fin 3 => ![e,f,h] i) fun i => by
    cases i
    exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩]

namespace LevelModule
variable {E : LevelModule}

/-- The highest weight of an irreducible module. -/
structure Highest (E : LevelModule) (w : ℂ) : Prop where
  value : HasEigenvalue (E.S h) w
  last : ¬ HasEigenvalue (E.S h) (w+2)

theorem exists_weight (E : LevelModule) [Nontrivial E.V] : ∃ w, E.Highest w := by
  obtain ⟨w,hw,h⟩ := exists_highest (E.S h)
  refine ⟨w,hw,fun hc => ?_⟩
  have := h _ hc
  simp at this
  linarith

theorem Highest.exists_nat {w : ℂ} (hw : E.Highest w) : ∃ n : ℕ, w = n := by
  obtain ⟨x,hx,hx₀⟩ := hw.value.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hx
  by_cases h₀ : E.S h = 0
  · refine ⟨0,?_⟩
    rw [h₀,LinearMap.zero_apply] at hx
    simpa [hx₀] using hx.symm
  have hs := E.level.spin
  have ht : IsSl2Triple (E.S h) (E.S e) (E.S f) := by
    refine ⟨h₀,hs.ef,?_,?_⟩
    · rw [hs.he,two_mul,two_smul]
    · rw [hs.hf,two_mul,two_smul]
  letI : LieRingModule (Module.End ℂ E.V) E.V := LieRingModule.ofAssociativeModule
  have he : E.S e x = 0 := by
    by_contra hc
    refine hw.last (hasEigenvalue_of_hasEigenvector (x:=E.S e x) ⟨?_,hc⟩)
    have := congrArg (fun X : Module.End ℂ E.V => X x) hs.he
    simp only [Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp,hx,map_smul,two_mul,
      LinearMap.add_apply] at this
    rw [mem_eigenspace_iff,add_smul,two_smul,← this]
    abel
  have hp : ht.HasPrimitiveVectorWith x w := ⟨hx₀,hx,he⟩
  exact hp.exists_nat

/-- Every weight of an irreducible module is below the highest one by an even number. -/
theorem Irreducible.weights (hE : E.Irreducible) {w : ℂ} (hw : E.Highest w) :
    ⨆ k : ℕ, eigenspace (E.S h) (w-2*k) = ⊤ := by
  obtain ⟨M,hm⟩ := hE.exists_series
  have hH := weighted hm
  have hh := hH.highest hw.last
  have ht : lowerings M (eigenspace (E.S h) w) = ⊤ :=
    (hE.simple hm _ (hm.entry_exchange.lowerings_stable hh)).resolve_left fun hb =>
      hw.value (le_bot_iff.mp (hb ▸ layer_lowerings (M:=M) _ 0))
  rw [← top_le_iff,← ht]
  exact iSup_mono fun k => hH.layer_weight le_rfl k

private theorem weight_of_top {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Module.End ℂ V}
    {a : ℕ → ℂ} (ht : ⨆ k, eigenspace H (a k) = ⊤) {z : ℂ} (hz : HasEigenvalue H z) :
    ∃ k, z = a k := by
  by_contra hc
  refine hz (le_bot_iff.mp ?_)
  have hd := eigenspaces_iSupIndep H z
  rw [disjoint_iff] at hd
  rw [← hd]
  refine le_inf le_rfl (le_trans (le_top.trans_eq ht.symm) ?_)
  exact iSup_le fun k => le_iSup₂ (f:=fun (μ : ℂ) (_ : μ ≠ z) => eigenspace H μ) (a k)
    fun h => hc ⟨k,h.symm⟩

/-- The highest weight has multiplicity one. -/
theorem Irreducible.line (hE : E.Irreducible) {w : ℂ} (hw : E.Highest w) {x : E.V}
    (hx : x ∈ eigenspace (E.S h) w) (h₀ : x ≠ 0) :
    eigenspace (E.S h) w = Submodule.span ℂ {x} := by
  obtain ⟨M,hm⟩ := hE.exists_series
  exact ((weighted hm).highest_line hm.entry_exchange (hE.simple hm) hw.last hx h₀).1

/-- An intertwiner of the two products with a doublet which is singular but not zero. -/
structure Singular (E : LevelModule) (u : ℂ) (X : Block (Module.End ℂ E.V)) : Prop where
  ne_zero : X ≠ 0
  kernel : ∃ x, x ≠ 0 ∧ act E.V X x = 0
  spin : ∀ i, total E.S i * X = X * total E.S i
  level : ∀ i, Level.joined E.S E.J true u i * X = X * Level.joined E.S E.J false u i

/-- If the spin is not zero, the intertwiner is singular at some rapidity. -/
theorem Irreducible.exists_singular (hE : E.Irreducible) (hs : E.S ≠ 0) :
    ∃ u X, E.Singular u X := by
  have := hE.nontrivial
  obtain ⟨M,hm⟩ := hE.exists_series
  let B := Block (Module.End ℂ E.V)
  let I : Submodule ℂ B := ⨅ i, LinearMap.ker (LinearMap.mulLeft ℂ (total E.S i) - LinearMap.mulRight ℂ (total E.S i))
  have hI (X : B) : X ∈ I ↔ ∀ i, total E.S i * X = X * total E.S i := by
    simp [I,sub_eq_zero]
  let P : I →ₗ[ℂ] (Axis → B) := (LinearMap.pi fun i =>
    LinearMap.mulLeft ℂ (T i) - LinearMap.mulRight ℂ (T i)) ∘ₗ I.subtype
  let Q : I →ₗ[ℂ] (Axis → B) := (LinearMap.pi fun i =>
    LinearMap.mulLeft ℂ (plus E.S E.J i) - LinearMap.mulRight ℂ (minus E.S E.J i)) ∘ₗ I.subtype
  have hP (X : I) (i) : P X i = (T i : B) * (X:B) - (X:B) * T i := by simp [P]
  have hQ (X : I) (i) : Q X i = plus E.S E.J i * (X:B) - (X:B) * minus E.S E.J i := by simp [Q]
  let N : ℕ → I := fun n => ⟨M n,(hI _).mpr fun i => sub_eq_zero.mp (hm.invariant n i)⟩
  have hN₀ : ((N 0 : I) : B) = 1 := hm.base
  have h₁ : N 0 ≠ 0 := fun hc => by
    have := congrArg (Subtype.val) hc
    rw [hN₀] at this
    exact one_ne_zero this
  obtain ⟨k,c,hc,hv⟩ := Pencil.primitive (A:=P) (B:=Q) (M:=N) h₁
    (funext fun i => by rw [hP,hN₀,mul_one,one_mul,sub_self]; rfl)
    (fun n => funext fun i => by
      have := congrFun (hm.intertwines (n+1)) i
      simpa only [error,solved,applyPair,lag,Pi.add_apply,Pi.zero_apply,hP,hQ,N] using this)
  have hl : ((c k : I) : B) = 1 := by rw [hc.leading,hN₀]
  have hval (u) : ((Pencil.value c k u : I) : B) = Pencil.value (fun n => ((c n : I) : B)) k u := by
    simp [Pencil.value]
  have hlev (u i) : Level.joined E.S E.J true u i * ((Pencil.value c k u : I) : B) =
      ((Pencil.value c k u : I) : B) * Level.joined E.S E.J false u i := by
    have := congrFun (hc.equation u) i
    rw [Pi.add_apply,Pi.smul_apply,hP,hQ,Pi.zero_apply] at this
    simp only [Level.joined,Pi.add_apply,Pi.smul_apply,ite_true,Bool.false_eq_true,ite_false,add_mul,
      mul_add,smul_mul_assoc,mul_smul_comm]
    rw [smul_sub] at this
    rw [← sub_eq_zero,← this]
    abel
  rcases k with _ | k
  · exfalso
    apply hs
    have hd (i) := hlev 0 i
    rw [hval] at hd
    simp only [Pencil.value,zero_add,Finset.sum_range_one,pow_zero,one_smul,hl,mul_one,one_mul,
      Level.joined,zero_smul,ite_true,Bool.false_eq_true,ite_false,plus,minus,Pi.add_apply,
      Pi.sub_apply] at hd
    have h2 {x : Module.End ℂ E.V} (h : x = -x) : x = 0 := by
      have h' : x+x = 0 := by nth_rewrite 1 [h]; exact neg_add_cancel x
      rw [← two_smul ℂ] at h'
      exact (smul_eq_zero.mp h').resolve_left two_ne_zero
    have ht (i) (a b) : twist T (lift E.S) i a b = 0 := by
      refine h2 ?_
      have := congrFun (congrFun (hd i) a) b
      simp only [Pi.zero_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.zero_apply,zero_add,sub_eq_add_neg] at this
      exact add_left_cancel this
    funext i
    cases i
    · have := ht e 0 0
      simpa [twist,T,lift,Fundamental.scalar,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using this
    · have := ht f 0 0
      simpa [twist,T,lift,Fundamental.scalar,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using this
    · have := ht e 0 1
      simpa [twist,T,lift,Fundamental.scalar,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using this
  · obtain ⟨u,x,hx,h₀⟩ := Pencil.singular (c:=fun n => act E.V ((c n : I) : B)) (k:=k)
      (by rw [hl,map_one])
    refine ⟨u,((Pencil.value c (k+1) u : I) : B),fun h => hv u (Subtype.ext h),⟨x,hx,?_⟩,
      (hI _).mp (Pencil.value c (k+1) u).2,hlev u⟩
    rw [hval,← h₀]
    simp only [Pencil.value,map_sum,map_smul]

private theorem pair_weight {s : Bool} {u z : ℂ} {y : Fin 2 → E.V}
    (h : y ∈ eigenspace ((E.step s u).S Axis.h) z) :
    y 0 ∈ eigenspace (E.S Axis.h) (z-1) ∧ y 1 ∈ eigenspace (E.S Axis.h) (z+1) := by
  have := (step_spin E s u Axis.h y).symm.trans (mem_eigenspace_iff.mp h)
  have h₀ := congrFun this 0
  have h₁ := congrFun this 1
  simp only [spinPair,Matrix.cons_val_zero,Matrix.cons_val_one] at h₀ h₁
  change _ = z • y 0 at h₀
  change _ = z • y 1 at h₁
  rw [mem_eigenspace_iff,mem_eigenspace_iff,sub_smul,add_smul,one_smul,one_smul]
  exact ⟨eq_sub_of_add_eq h₀,sub_eq_iff_eq_add.mp h₁⟩

private theorem weight_pair {s : Bool} {u z : ℂ} {y : Fin 2 → E.V}
    (h₀ : y 0 ∈ eigenspace (E.S Axis.h) (z-1)) (h₁ : y 1 ∈ eigenspace (E.S Axis.h) (z+1)) :
    y ∈ eigenspace ((E.step s u).S Axis.h) z := by
  rw [mem_eigenspace_iff] at h₀ h₁
  suffices hy : (E.step s u).S Axis.h y = z • (show (E.step s u).V from y) from
    (mem_eigenspace_iff (M:=(E.step s u).V)).mpr hy
  refine (step_spin E s u Axis.h y).trans (funext fun i => ?_)
  change _ = z • y i
  fin_cases i <;> simp only [spinPair,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one]
  · rw [h₀,sub_smul,one_smul,sub_add_cancel]
  · rw [h₁,add_smul,one_smul,add_sub_cancel_right]

private theorem pair_split {V : Type*} [AddCommGroup V] (y : Fin 2 → V) :
    y = Pi.single 0 (y 0) + Pi.single 1 (y 1) := by
  funext i
  fin_cases i <;> simp

/-- The weights of the product with a doublet. -/
private theorem step_weights (hE : E.Irreducible) {w : ℂ} (hw : E.Highest w) (s : Bool) (u : ℂ) :
    ⨆ k : ℕ, eigenspace ((E.step s u).S h) (w+1-2*k) = ⊤ := by
  let W := ⨆ k : ℕ, eigenspace ((E.step s u).S h) (w+1-2*k)
  let i₀ : E.V →ₗ[ℂ] (E.step s u).V := LinearMap.single ℂ (fun _ : Fin 2 => E.V) 0
  let i₁ : E.V →ₗ[ℂ] (E.step s u).V := LinearMap.single ℂ (fun _ : Fin 2 => E.V) 1
  have h₀ : ⊤ ≤ W.comap i₀ := by
    rw [← hE.weights hw]
    refine iSup_le fun k x hx => ?_
    refine le_iSup (fun k : ℕ => eigenspace ((E.step s u).S h) (w+1-2*k)) k ?_
    refine weight_pair (y:=Pi.single 0 x) ?_ ?_
    · rw [Pi.single_eq_same,show w+1-2*(k:ℂ)-1 = w-2*k by ring]
      exact hx
    · rw [Pi.single_eq_of_ne one_ne_zero]
      exact Submodule.zero_mem _
  have h₁ : ⊤ ≤ W.comap i₁ := by
    rw [← hE.weights hw]
    refine iSup_le fun k x hx => ?_
    refine le_iSup (fun k : ℕ => eigenspace ((E.step s u).S h) (w+1-2*k)) (k+1) ?_
    refine weight_pair (y:=Pi.single 1 x) ?_ ?_
    · rw [Pi.single_eq_of_ne zero_ne_one]
      exact Submodule.zero_mem _
    · rw [Pi.single_eq_same,show w+1-2*((k+1:ℕ):ℂ)+1 = w-2*k by push_cast; ring]
      exact hx
  refine top_le_iff.mp fun y _ => ?_
  have he : y = i₀ ((show Fin 2 → E.V from y) 0) + i₁ ((show Fin 2 → E.V from y) 1) :=
    pair_split (show Fin 2 → E.V from y)
  rw [he]
  exact W.add_mem (h₀ trivial) (h₁ trivial)

/-- At a singular rapidity a product with a doublet has a stable subspace without its largest weight. -/
theorem Singular.exists_stable (hE : E.Irreducible) {w : ℂ} (hw : E.Highest w) {u : ℂ}
    {X : Block (Module.End ℂ E.V)} (hX : E.Singular u X) :
    ∃ s, ∃ K : Submodule ℂ (E.step s u).V, (E.step s u).Stable K ∧ K ≠ ⊥ ∧
      ∀ y ∈ K, y ∈ eigenspace ((E.step s u).S h) (w+1) → y = 0 := by
  obtain ⟨x,hx,hx₀⟩ := hw.value.exists_hasEigenvector
  have hs (i) (y : Fin 2 → E.V) : act E.V X (act E.V (total E.S i) y) = act E.V (total E.S i) (act E.V X y) := by
    have := congrArg (fun Z => act E.V Z y) (hX.spin i)
    simpa only [map_mul,mul_apply_eq_comp] using this.symm
  have hl (i) (y : Fin 2 → E.V) : act E.V X (act E.V (Level.joined E.S E.J false u i) y) =
      act E.V (Level.joined E.S E.J true u i) (act E.V X y) := by
    have := congrArg (fun Z => act E.V Z y) (hX.level i)
    simpa only [map_mul,mul_apply_eq_comp] using this.symm
  have hp (s) {z} {y : Fin 2 → E.V} (hy : y ∈ eigenspace ((E.step s u).S h) z) :
      act E.V X y ∈ eigenspace ((E.step s u).S h) z := by
    have := (hs h y).symm.trans (congrArg (act E.V X) (mem_eigenspace_iff.mp hy))
    suffices hy : (E.step s u).S h (act E.V X y) = z • (show (E.step s u).V from act E.V X y) from
      (mem_eigenspace_iff (M:=(E.step s u).V)).mpr hy
    exact this.trans (map_smul (act E.V X) z y)
  have ht (s) {y : Fin 2 → E.V} (hy : y ∈ eigenspace ((E.step s u).S h) (w+1)) :
      ∃ a : ℂ, y = a • Pi.single 0 x := by
    obtain ⟨h₀,h₁⟩ := pair_weight hy
    rw [add_sub_cancel_right,hE.line hw hx hx₀,Submodule.mem_span_singleton] at h₀
    obtain ⟨a,ha⟩ := h₀
    have h₁' : y 1 = 0 := by
      by_contra hc
      refine hw.last (hasEigenvalue_of_hasEigenvector (x:=y 1) ⟨?_,hc⟩)
      rwa [show w+1+1 = w+2 by ring] at h₁
    refine ⟨a,funext fun i => ?_⟩
    fin_cases i
    · simp [ha]
    · simp [h₁']
  have hv (s) : (Pi.single 0 x : Fin 2 → E.V) ∈ eigenspace ((E.step s u).S h) (w+1) := by
    refine weight_pair (y:=Pi.single 0 x) ?_ ?_
    · rwa [Pi.single_eq_same,add_sub_cancel_right]
    · rw [Pi.single_eq_of_ne one_ne_zero]
      exact Submodule.zero_mem _
  by_cases ha : act E.V X (Pi.single 0 x) = 0
  · refine ⟨true,LinearMap.range (act E.V X),⟨fun i => ?_,fun i => ?_⟩,?_,?_⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨_,hs i y⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨_,hl i y⟩
    · intro hb
      refine hX.ne_zero ((act E.V).injective ?_)
      rw [map_zero]
      exact LinearMap.range_eq_bot.mp hb
    · rintro _ ⟨y,rfl⟩ hy
      let H := (E.step true u).S h
      let U : Submodule ℂ (E.step true u).V := ⨆ (μ : ℂ) (_ : μ ≠ w+1), eigenspace H μ
      let Y : Module.End ℂ (E.step true u).V := act E.V X
      have hU : ⊤ ≤ U.comap Y := by
        rw [← step_weights hE hw true u]
        refine iSup_le fun k z hz => ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [Nat.cast_zero,mul_zero,sub_zero] at hz
          obtain ⟨a,ha'⟩ := ht true hz
          rw [Submodule.mem_comap]
          have : Y z = 0 := by
            refine (congrArg (act E.V X) ha').trans ?_
            rw [map_smul,ha,smul_zero]
            rfl
          rw [this]
          exact Submodule.zero_mem _
        · refine le_iSup₂ (f:=fun (μ : ℂ) (_ : μ ≠ w+1) => eigenspace H μ) (w+1-2*k) ?_ (hp true hz)
          intro hc
          have : (2:ℂ)*k = 0 := by linear_combination -hc
          simp at this
          omega
      have hd := eigenspaces_iSupIndep H (w+1)
      rw [disjoint_iff] at hd
      have : act E.V X y ∈ eigenspace H (w+1) ⊓ U := ⟨hy,hU trivial⟩
      rw [hd] at this
      exact (Submodule.mem_bot ℂ).mp this
  · refine ⟨false,LinearMap.ker (act E.V X),⟨fun i y hy => ?_,fun i y hy => ?_⟩,?_,?_⟩
    · have hy' : act E.V X y = 0 := hy
      exact (hs i y).trans (by rw [hy',map_zero])
    · have hy' : act E.V X y = 0 := hy
      exact (hl i y).trans (by rw [hy',map_zero])
    · obtain ⟨y,hy,h₀⟩ := hX.kernel
      exact (Submodule.ne_bot_iff _).mpr ⟨y,h₀,hy⟩
    · intro y hy h
      obtain ⟨a,rfl⟩ := ht false h
      have hy' : a • act E.V X (Pi.single 0 x) = 0 := (map_smul (act E.V X) a _).symm.trans hy
      rw [(smul_eq_zero.mp hy').resolve_right ha,zero_smul]
      rfl

/-- An irreducible module is a quotient of the product of a smaller one with a doublet. -/
theorem Irreducible.reduce (hE : E.Irreducible) (hs : E.S ≠ 0) {n : ℕ} (hw : E.Highest n) :
    ∃ F : LevelModule, F.Irreducible ∧ (∃ m : ℕ, m < n ∧ F.Highest m) ∧
      ∃ s u, ∃ g : Hom (F.step s u) E, Function.Surjective g.map := by
  obtain ⟨u,X,hX⟩ := hE.exists_singular hs
  obtain ⟨s,K,hK,h₀,ht⟩ := hX.exists_stable hE hw
  obtain ⟨U,hU,hUK,hF⟩ := exists_irreducible hK h₀
  have := hF.nontrivial
  refine ⟨sub hU,hF,?_,s,displaced s u,(inclusion hU).adjoint,hE.surjective _ ?_⟩
  · obtain ⟨z,hz⟩ := (sub hU).exists_weight
    obtain ⟨m,rfl⟩ := hz.exists_nat
    refine ⟨m,?_,hz⟩
    obtain ⟨y,hy,hy₀⟩ := hz.value.exists_hasEigenvector
    have hy' : (inclusion hU).map y ∈ eigenspace ((E.step s u).S h) m := by
      have := mem_eigenspace_iff.mp hy
      exact mem_eigenspace_iff.mpr (congrArg (inclusion hU).map this)
    have hy₁ : (inclusion hU).map y ≠ 0 := fun h => hy₀ (Subtype.ext h)
    obtain ⟨k,hk⟩ := weight_of_top (step_weights hE hw s u)
      (hasEigenvalue_of_hasEigenvector ⟨hy',hy₁⟩)
    have hk₀ : k ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero,mul_zero,sub_zero] at hk
      exact hy₁ (ht _ (hUK (show U from y).2) (hk ▸ hy'))
    have : m + 2*k = n+1 := by
      have : ((m+2*k : ℕ):ℂ) = ((n+1 : ℕ):ℂ) := by push_cast; rw [hk]; ring
      exact_mod_cast this
    omega
  · refine contract_ne_zero (V:=U) (W:=E.V) (f:=U.subtype) fun h => ?_
    obtain ⟨y,hy⟩ := exists_ne (0 : (sub hU).V)
    exact hy (Subtype.ext (congrArg (fun f : U →ₗ[ℂ] (Fin 2 → E.V) => f y) h))

/-- An irreducible module without spin is trivial. -/
theorem Irreducible.trivial (hE : E.Irreducible) (hs : E.S = 0) :
    ∃ g : Hom one E, Function.Surjective g.map := by
  have hj := E.level.vector
  have h2 {x y : Module.End ℂ E.V} (h : x = 2*y) (hx : x = 0) : y = 0 := by
    rw [hx,two_mul,← two_smul ℂ] at h
    exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have h₀ : E.J = 0 := by
    funext i
    cases i
    · exact h2 hj.he (by rw [hs]; simp)
    · exact h2 hj.fh (by rw [hs]; simp)
    · exact hj.ef.symm.trans (by rw [hs]; simp)
  have := hE.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : E.V)
  let g : Hom one E := {
    map := LinearMap.toSpanSingleton ℂ E.V x
    spin := fun i z => by rw [hs]; exact map_zero _
    level := fun i z => by rw [h₀]; exact map_zero _ }
  refine ⟨g,hE.surjective g fun h => hx ?_⟩
  have := congrArg (fun f : ℂ →ₗ[ℂ] E.V => f 1) h
  exact (one_smul ℂ x).symm.trans this

/-- Every irreducible module is a quotient of a product of doublets. -/
theorem Irreducible.exists_string (hE : E.Irreducible) :
    ∃ l, ∃ g : Hom (string l) E, Function.Surjective g.map := by
  have := hE.nontrivial
  obtain ⟨w,hw⟩ := E.exists_weight
  obtain ⟨n,rfl⟩ := hw.exists_nat
  clear this
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_cases hs : E.S = 0
    · obtain ⟨g,hg⟩ := hE.trivial hs
      exact ⟨[],g,hg⟩
    · obtain ⟨F,hF,⟨m,hm,hw'⟩,s,u,g,hg⟩ := hE.reduce hs hw
      obtain ⟨l,f,hf⟩ := ih m hm hF hw'
      exact ⟨(s,u)::l,g.comp (f.step s u),hg.comp (Hom.step_surjective hf s u)⟩

end LevelModule
end Fundamental
end Kpz.Yangian.Corrected
