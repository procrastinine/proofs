import Kpz.ThermalOrder.PowerSaving
import Kpz.ThermalOrder.Transverse

/-!
# Power bounds for the spins in an unbroken symmetry

The spins that commute with a field form a Lie algebra, the centralizer of the field. The spins orthogonal to the centre of the centralizer have mean zero, and the ordered pairs in the directions of the
centralizer contain only such spins. Hence their transport is slower than ballistic by a power.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open scoped Matrix.Norms.L2Operator Topology

section Change
variable {d w m : ℕ} [NeZero d] {η : Bond d} {ι ι' : Type} [Fintype ι] [Fintype ι'] {D : ι → One d} {D' : ι' → One d} {c : ι × ι → ℝ} {c' : ι' × ι' → ℝ} {Z L R : Obs d w}

theorem spinAt_combination {J : Type*} (s : Finset J) (a : J → ℂ) (q : J → One d) (n : ℕ) (x : ℤ) : spinAt (∑ i ∈ s, a i•q i) n x = ∑ i ∈ s, a i•spinAt (q i) n x := by
  unfold spinAt
  split
  · rw [Kpz.Lax.loc_sum]
    exact sum_congr rfl fun i _ => Kpz.Lax.loc_smul _ _ _
  · simp only [smul_zero,sum_const_zero]

/-- Ordered pairs in a family of combinations of the charges. -/
theorem EndConserved.combine (h : EndConserved η D c Z L R m) (U : ι' → ι → ℝ) (hD : ∀ i, D' i = ∑ b, (U i b:ℂ)•D b) (hs : ∀ p, c' p.swap = -c' p)
    (hc : ∀ b e, c (b,e) = ∑ i, ∑ j, c' (i,j)*U i b*U j e) : EndConserved η D' c' Z L R m := by
  refine ⟨hs,fun n hn => ?_⟩
  rw [← h.ends n hn]
  congr 1
  unfold ordered
  refine sum_congr rfl fun x _ => ?_
  unfold first
  congr 1
  let A (b : ι) := spinAt (D b) n x
  let B (b : ι) := ∑ y ∈ Ico (x+1) (n+1), spinAt (D b) n y
  have h₁ (i : ι') : spinAt (D' i) n x = ∑ b, (U i b:ℂ)•A b := by rw [hD,spinAt_combination]
  have h₂ (i : ι') : ∑ y ∈ Ico (x+1) (n+1), spinAt (D' i) n y = ∑ b, (U i b:ℂ)•B b := by
    simp only [hD,spinAt_combination,B,smul_sum]
    exact sum_comm
  change ∑ p : ι' × ι', (c' p:ℂ)•(spinAt (D' p.1) n x*∑ y ∈ Ico (x+1) (n+1), spinAt (D' p.2) n y) = ∑ p : ι × ι, (c p:ℂ)•(A p.1*B p.2)
  simp only [h₁,h₂,Fintype.sum_prod_type,hc,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Finset.smul_sum]
  push_cast
  simp only [Finset.sum_smul]
  calc _ = ∑ i, ∑ j, ∑ b, ∑ e, ((c' (i,j):ℂ)*(U i b:ℂ)*(U j e:ℂ))•(A b*B e) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun e _ => by congr 1; ring
    _ = ∑ i, ∑ b, ∑ j, ∑ e, ((c' (i,j):ℂ)*(U i b:ℂ)*(U j e:ℂ))•(A b*B e) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ b, ∑ i, ∑ j, ∑ e, ((c' (i,j):ℂ)*(U i b:ℂ)*(U j e:ℂ))•(A b*B e) := sum_comm
    _ = ∑ b, ∑ i, ∑ e, ∑ j, ((c' (i,j):ℂ)*(U i b:ℂ)*(U j e:ℂ))•(A b*B e) := sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun b _ => sum_comm

end Change

/-- A subspace has a basis in which the coordinates are the inner products. -/
theorem orthonormal_family {N : ℕ} (S : Submodule ℝ (Fin N → ℝ)) : ∃ (r : ℕ) (u : Fin r → Fin N → ℝ), (∀ i, u i ∈ S) ∧ (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧ ∀ x ∈ S, x = ∑ i, (x ⬝ᵥ u i)•u i := by
  let e := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := S.comap e.toLinearMap
  let b := stdOrthonormalBasis ℝ S'
  have hin (x y : EuclideanSpace ℝ (Fin N)) : inner ℝ x y = e y ⬝ᵥ e x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  refine ⟨_,fun i => e (b i),fun i => (b i).2,fun i j => ?_,fun x hx => ?_⟩
  · have h := orthonormal_iff_ite.mp b.orthonormal j i
    rw [Submodule.coe_inner,hin] at h
    rw [h]
    exact if_congr eq_comm rfl rfl
  · let y : S' := ⟨e.symm x,by change e (e.symm x) ∈ S; rwa [e.apply_symm_apply]⟩
    have h := congrArg (fun z : S' => e z) (b.sum_repr y)
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul] at h
    have h₁ : e (y:EuclideanSpace ℝ (Fin N)) = x := e.apply_symm_apply x
    rw [h₁] at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [b.repr_apply_apply,Submodule.coe_inner,hin,h₁]
    rw [h]

section Lie
variable {N : ℕ} {𝔤 : LieAlg N}

/-- The directions that commute with `p`. -/
def centralizer (𝔤 : LieAlg N) (p : Fin N → ℝ) : Submodule ℝ (Fin N → ℝ) := LinearMap.ker (lieAd 𝔤 p)

theorem mem_centralizer {p a : Fin N → ℝ} : a ∈ centralizer 𝔤 p ↔ lieBracket 𝔤 p a = 0 := Iff.rfl

/-- The span of the brackets with the directions that commute with `p`. It is the orthogonal complement of the centre of the centralizer. -/
def unbroken (𝔤 : LieAlg N) (p : Fin N → ℝ) : Submodule ℝ (Fin N → ℝ) := ⨆ a : centralizer 𝔤 p, LinearMap.range (lieAd 𝔤 a.1)

theorem bracket_unbroken {p a : Fin N → ℝ} (ha : a ∈ centralizer 𝔤 p) (v : Fin N → ℝ) : lieBracket 𝔤 a v ∈ unbroken 𝔤 p := Submodule.mem_iSup_of_mem (⟨a,ha⟩ : centralizer 𝔤 p) ⟨v,rfl⟩

/-- A direction orthogonal to all directions that commute with the whole centralizer of `p` is a sum of brackets with elements of the centralizer. -/
theorem mem_unbroken {p v : Fin N → ℝ} (h : ∀ z ∈ centralizer 𝔤 p, (∀ a ∈ centralizer 𝔤 p, lieBracket 𝔤 a z = 0) → v ⬝ᵥ z = 0) : v ∈ unbroken 𝔤 p := by
  by_contra hcon
  obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_notMem hcon
  let z : Fin N → ℝ := fun i => f (Pi.single i 1)
  have hz (v : Fin N → ℝ) : f v = v ⬝ᵥ z := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum,map_smul,smul_eq_mul,dotProduct,z]
  have h₁ (a : Fin N → ℝ) (ha : a ∈ centralizer 𝔤 p) : lieBracket 𝔤 a z = 0 := by
    refine dotProduct_eq_zero _ fun w => ?_
    have h₂ : f (lieBracket 𝔤 a w) = 0 := hle (bracket_unbroken ha w)
    rw [hz,lieBracket_skew,neg_eq_zero] at h₂
    rw [dotProduct_comm]
    exact h₂
  have hp : p ∈ centralizer 𝔤 p := self_eq_neg.mp (lieBracket_anti p p)
  exact hf ((hz v).trans (h z (h₁ p hp) h₁))

theorem direction_bracket (a : Fin N → ℝ) (v : Fin N → ℝ) (b : Fin N) : ∑ e, direction 𝔤 a (b,e)*v e = -lieBracket 𝔤 a v b := by
  simp only [direction,lieBracket,sum_mul]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [𝔤.f_anti23 c e b]
  ring

theorem direction_swap (a : Fin N → ℝ) (b e : Fin N) : direction 𝔤 a (e,b) = -direction 𝔤 a (b,e) := by
  simp only [direction]
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by rw [𝔤.f_anti23 c e b]; ring

end Lie

variable {d N : ℕ} [NeZero d] {η : Bond d} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- The means of the unbroken spins vanish on every open chain. -/
theorem unbroken_mean (he : η.h = toCfg k) (hi : Invariant V k) {p v : Fin N → ℝ} (hv : v ∈ unbroken 𝔤 p) (β : ℝ) (n : ℕ) (x : Fin (n+1)) : gibbs (fieldEnergy η β (V.act p) n) 1 (loc x (V.act v)) = 0 := by
  refine Submodule.iSup_induction (motive:=fun v => gibbs (fieldEnergy η β (V.act p) n) 1 (loc x (V.act v)) = 0) _ hv ?_ ?_ ?_
  · rintro a _ ⟨w,rfl⟩
    exact bracket_mean he hi a.2 β w n x
  · rw [V.act_zero,Kpz.Lax.loc_zero,gibbs_zero_matrix]
  · intro v w h₁ h₂
    rw [V.act_add,Kpz.Lax.loc_add,gibbs_add,h₁,h₂,add_zero]

/-- The structure constants in the direction `a` for the vectors of a family. -/
def restricted (𝔤 : LieAlg N) {r : ℕ} (u : Fin r → Fin N → ℝ) (a : Fin N → ℝ) (q : Fin r × Fin r) : ℝ := -(u q.1 ⬝ᵥ lieBracket 𝔤 a (u q.2))

theorem restricted_skew {r : ℕ} (u : Fin r → Fin N → ℝ) (a : Fin N → ℝ) (q : Fin r × Fin r) : restricted 𝔤 u a q.swap = -restricted 𝔤 u a q := by
  rw [restricted,restricted,Prod.fst_swap,Prod.snd_swap,dotProduct_comm,lieBracket_skew]

/-- A space of unbroken spins has an independent family of generators with mean zero. The conserved ordered pairs in the direction `a` can be written with this family if the space contains all brackets with `a`. -/
theorem subspace_charges (he : η.h = toCfg k) (hi : Invariant V k) (hV : V.cT ≠ 0) (p : Fin N → ℝ) (β : ℝ) (F : Submodule ℝ (Fin N → ℝ)) (hF : F ≤ unbroken 𝔤 p) :
    ∃ (r : ℕ) (u : Fin r → Fin N → ℝ), (∀ i, u i ∈ F) ∧ (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧ (∀ x ∈ F, x = ∑ i, (x ⬝ᵥ u i)•u i) ∧
      (∀ v ∈ F, V.act v = chargeOf (fun i => V.act (u i)) fun i => v ⬝ᵥ u i) ∧ Charges η β (V.act p) (fun i => V.act (u i)) ∧ LinearIndependent ℝ (fun i => V.act (u i)) ∧
      ∀ a : Fin N → ℝ, (∀ v, lieBracket 𝔤 a v ∈ F) → ∀ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (direction 𝔤 a) Z L R m → EndConserved η (fun i => V.act (u i)) (restricted 𝔤 u a) Z L R m := by
  classical
  obtain ⟨r,u,hu,hon,hexp⟩ := orthonormal_family F
  have hact (v : Fin N → ℝ) (hv : v ∈ F) : V.act v = chargeOf (fun i => V.act (u i)) fun i => v ⬝ᵥ u i := by
    conv_lhs => rw [hexp v hv]
    unfold chargeOf
    induction (univ : Finset (Fin r)) using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty,V.act_zero]
    | insert b s hb ih => rw [sum_insert hb,sum_insert hb,V.act_add,V.act_smul,ih]
  have hbra {a : Fin N → ℝ} (ha : ∀ v, lieBracket 𝔤 a v ∈ F) (v : Fin N → ℝ) (b : Fin N) : lieBracket 𝔤 a v b = ∑ i, (lieBracket 𝔤 a v ⬝ᵥ u i)*u i b := by
    have h := congrFun (hexp _ (ha v)) b
    rw [Finset.sum_apply] at h
    exact h
  have hform {a : Fin N → ℝ} (ha : ∀ v, lieBracket 𝔤 a v ∈ F) (b e : Fin N) : direction 𝔤 a (b,e) = ∑ i, ∑ j, restricted 𝔤 u a (i,j)*u i b*u j e := by
    have h₁ (b e : Fin N) : direction 𝔤 a (b,e) = lieBracket 𝔤 a (Pi.single b 1) e := by
      simp only [direction,lieBracket]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single b (fun y _ hy => by rw [Pi.single_eq_of_ne hy,mul_zero,zero_mul]) (fun h => (h (mem_univ b)).elim),Pi.single_eq_same,mul_one]
    have h₂ (j : Fin r) : lieBracket 𝔤 a (Pi.single b 1) ⬝ᵥ u j = ∑ i, restricted 𝔤 u a (i,j)*u i b := by
      rw [lieBracket_skew,single_one_dotProduct,hbra ha,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [restricted,dotProduct_comm]
      ring
    rw [h₁,hbra ha]
    simp only [h₂,sum_mul]
    exact sum_comm
  have hli : LinearIndependent ℝ (fun i => V.act (u i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h₁ : V.act (∑ j, g j•u j) = 0 := by
      rw [← hg]
      induction (univ : Finset (Fin r)) using Finset.induction_on with
      | empty => rw [sum_empty,sum_empty,V.act_zero]
      | insert b s hb ih => rw [sum_insert hb,sum_insert hb,V.act_add,V.act_smul,ih,Complex.coe_smul]
    have h₂ := congrArg (fun x => x ⬝ᵥ u i) (act_injective hV h₁)
    simpa [sum_dotProduct,hon] using h₂
  exact ⟨r,u,hu,hon,hexp,hact,⟨act_admissible he hi p,fun i => V.trace_act _,fun i => V.act_herm _,fun i => invariant_conserves he hi _,fun i n x => unbroken_mean he hi (hF (hu i)) β n x⟩,hli,
    fun a ha w m Z L R h => h.combine u (fun i => rfl) (restricted_skew u a) (hform ha)⟩

/-- The unbroken spins have an independent family of generators that satisfies the assumptions of the theorems for charges of mean zero. The combinations of this family are all unbroken spins. -/
theorem unbroken_charges (he : η.h = toCfg k) (hi : Invariant V k) (hV : V.cT ≠ 0) (ho : ∀ a : Fin N → ℝ, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (direction 𝔤 a) Z L R m) (p : Fin N → ℝ) (β : ℝ) :
    ∃ (r : ℕ) (u : Fin r → Fin N → ℝ), (∀ v ∈ unbroken 𝔤 p, V.act v = chargeOf (fun i => V.act (u i)) fun i => v ⬝ᵥ u i) ∧
      Charges η β (V.act p) (fun i => V.act (u i)) ∧ LinearIndependent ℝ (fun i => V.act (u i)) ∧ Ordered η (fun i => V.act (u i)) fun a : centralizer 𝔤 p => restricted 𝔤 u a.1 := by
  obtain ⟨r,u,hu,hon,hexp,hact,hC,hli,hcomb⟩ := subspace_charges he hi hV p β (unbroken 𝔤 p) le_rfl
  refine ⟨r,u,hact,hC,hli,fun a => ?_,?_⟩
  · obtain ⟨w,m,Z,L,R,h⟩ := ho a.1
    exact ⟨w,m,Z,L,R,hcomb a.1 (bracket_unbroken a.2) w m Z L R h⟩
  · rw [eq_top_iff]
    intro y _
    have key (x : Fin N → ℝ) (hx : x ∈ unbroken 𝔤 p) : (fun i => x ⬝ᵥ u i) ∈ ⨆ a : centralizer 𝔤 p, LinearMap.range (pairMatrix (restricted 𝔤 u a.1)).mulVecLin := by
      refine Submodule.iSup_induction (motive:=fun x => (fun i => x ⬝ᵥ u i) ∈ ⨆ a : centralizer 𝔤 p, LinearMap.range (pairMatrix (restricted 𝔤 u a.1)).mulVecLin) _ hx ?_ ?_ ?_
      · rintro a _ ⟨v,rfl⟩
        refine Submodule.mem_iSup_of_mem a ⟨fun j => -(v ⬝ᵥ u j),?_⟩
        funext i
        change ∑ j, restricted 𝔤 u a.1 (i,j)*-(v ⬝ᵥ u j) = lieBracket 𝔤 a.1 v ⬝ᵥ u i
        have h₁ : v ⬝ᵥ lieBracket 𝔤 a.1 (u i) = ∑ j, (lieBracket 𝔤 a.1 (u i) ⬝ᵥ u j)*(v ⬝ᵥ u j) := by
          conv_lhs => rw [hexp _ (bracket_unbroken a.2 (u i)),dotProduct_sum]
          exact sum_congr rfl fun j _ => by rw [dotProduct_smul,smul_eq_mul]
        rw [lieBracket_skew,h₁,← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        have h₂ := restricted_skew (𝔤:=𝔤) u a.1 (j,i)
        rw [Prod.swap_prod_mk,restricted.eq_1 𝔤 u a.1 (j,i),neg_neg] at h₂
        rw [h₂,dotProduct_comm (u j)]
        ring
      · have : (fun i => (0 : Fin N → ℝ) ⬝ᵥ u i) = 0 := funext fun i => zero_dotProduct _
        rw [this]
        exact Submodule.zero_mem _
      · intro x x' h₁ h₂
        have : (fun i => (x+x') ⬝ᵥ u i) = (fun i => x ⬝ᵥ u i)+fun i => x' ⬝ᵥ u i := funext fun i => add_dotProduct _ _ _
        rw [this]
        exact Submodule.add_mem _ h₁ h₂
    have h₁ : y = fun i => (∑ j, y j•u j) ⬝ᵥ u i := by
      funext i
      simp [sum_dotProduct,hon]
    rw [h₁]
    exact key _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j))

/-- **No ballistic transport and a power saving for the unbroken spins.** The direction `v` is orthogonal to the centre of the centralizer of the field, that is to every direction that commutes with all spins
that commute with the field. One exponent suffices for all these spins. -/
theorem unbroken_upper (he : η.h = toCfg k) (hi : Invariant V k) (ho : ∀ a : Fin N → ℝ, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (direction 𝔤 a) Z L R m) (p : Fin N → ℝ) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ unbroken 𝔤 p, V.act v ≠ 0 → Subballistic η β (V.act p) (V.act v) ∧ Slowed η β (V.act p) δ (V.act v) := by
  by_cases hV : V.cT = 0
  · exact ⟨1,one_pos,fun v _ hv => (trace_constant hv hV).elim⟩
  obtain ⟨r,u,hact,h,hli,hc⟩ := unbroken_charges he hi hV ho p β
  obtain ⟨δ,hδ,hs⟩ := power_saving hc h hli
  refine ⟨δ,hδ,fun v hv hne => ?_⟩
  have hv₀ : (fun i => v ⬝ᵥ u i) ≠ 0 := by
    intro h₀
    refine hne ?_
    rw [hact v hv,h₀]
    simp [chargeOf]
  rw [hact v hv]
  exact ⟨no_ballistic_weight hc h hli hv₀,hs _ hv₀⟩

end Kpz.ThermalOrder
