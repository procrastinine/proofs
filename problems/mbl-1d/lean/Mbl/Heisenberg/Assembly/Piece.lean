module

public import Mbl.Heisenberg.Assembly.Sector
public import Mbl.Heisenberg.Assembly.Margin

/-!
# Combining the contributions to a core perturbation

The perturbation is first assembled on the active and control sites
together. This keeps both the commutation with every control spin and
the exact operator intact. We then compress to the specified control
string, using the same norm bound on every complex line.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Λ I M J : Finset ℤ} {u r L L' : ℝ} {G G' : Set Sample} {x v : Sample}

namespace Along

variable {X Y : Sample → Op Λ}

lemma enlarge (h : Along X G x v r L) (hg : G' ⊆ G) (hl : L ≤ L') : Along X G' x v r L' := by
  obtain ⟨A,ha,hb,hc⟩ := h
  exact ⟨A,ha,fun z hz => (hb z hz).trans hl,fun t ht hx => hc t ht (hg hx)⟩

lemma add (h : Along X G x v r L) (h' : Along Y G x v r L') :
    Along (fun y => X y + Y y) G x v r (L+L') := by
  obtain ⟨A,ha,hb,hc⟩ := h
  obtain ⟨B,ha',hb',hc'⟩ := h'
  refine ⟨A+B,ha.add ha',fun z hz =>
    (norm_add_le _ _).trans (add_le_add (hb z hz) (hb' z hz)),?_⟩
  intro t ht hx
  rw [Pi.add_apply,hc t ht hx,hc' t ht hx]

lemma linear (h : Along X G x v r L) (f : Op Λ →L[ℂ] Op I)
    (hf : ∀ A, ‖f A‖ ≤ ‖A‖) : Along (fun y => f (X y)) G x v r L := by
  obtain ⟨A,ha,hb,hc⟩ := h
  refine ⟨f ∘ A,f.differentiable.comp_differentiableOn ha,
    fun z hz => (hf _).trans (hb z hz),?_⟩
  exact fun t ht hx => congrArg f (hc t ht hx)

lemma embed (h : Along X G x v r L) (hs : Λ ⊆ I) :
    Along (fun y => Heisenberg.embed hs (X y)) G x v r L :=
  h.linear (Heisenberg.embed hs).toAlgHom.toLinearMap.toContinuousLinearMap (norm_embed_le hs)

lemma constant (A : Op Λ) (ha : ‖A‖ ≤ L) : Along (fun _ => A) G x v r L :=
  ⟨fun _ => A,differentiableOn_const _,fun _ _ => ha,fun _ _ _ => rfl⟩

end Along

structure Piece (I M J : Finset ℤ) (G : Set Sample) (u L : ℝ) where
  op : Sample → Op (I ∪ M)
  measurable : Measurable[localSpace field J] op
  congr : ∀ x ∈ G, ∀ y ∈ G, (∀ z ∈ I ∪ M, x z = y z) → op x = op y
  adjoint : ∀ x, IsSelfAdjoint (op x)
  total : ∀ x, Commute (op x) (totalUp (I ∪ M))
  control : ∀ x, ∀ i ∈ M, Commute (op x) (Z (I ∪ M) i)
  along : ∀ x ∈ G, ∀ v : Sample, (∀ z ∈ J, |v z| ≤ 1) → Along op G x v (u^128)⁻¹ L

namespace Piece

def constant (A : Op (I ∪ M)) (ha : IsSelfAdjoint A) (ht : Commute A (totalUp (I ∪ M)))
    (hc : ∀ i ∈ M, Commute A (Z (I ∪ M) i)) (hn : ‖A‖ ≤ L) : Piece I M J G u L where
  op := fun _ => A
  measurable := measurable_const
  congr _ _ _ _ _ := rfl
  adjoint _ := ha
  total _ := ht
  control _ := hc
  along _ _ _ _ := Along.constant A hn

def zero (hl : 0 ≤ L) : Piece I M J G u L :=
  constant 0 (.zero _) (.zero_left _) (fun _ _ => .zero_left _) (by simpa using hl)

def add (P : Piece I M J G u L) (Q : Piece I M J G u L') : Piece I M J G u (L+L') where
  op x := P.op x + Q.op x
  measurable := P.measurable.add Q.measurable
  congr x hx y hy he := congrArg₂ (·+·) (P.congr x hx y hy he) (Q.congr x hx y hy he)
  adjoint x := (P.adjoint x).add (Q.adjoint x)
  total x := (P.total x).add_left (Q.total x)
  control x i hi := (P.control x i hi).add_left (Q.control x i hi)
  along x hx v hv := (P.along x hx v hv).add (Q.along x hx v hv)

def cut {c : Cut} (T : c.Terms u Λ L) (hs : Λ ⊆ I ∪ M)
    (hj : c.sites ⊆ J) (hg : G ⊆ c.domain u)
    (ha : ∀ x ∈ c.domain u, ∀ y ∈ c.domain u, (∀ z ∈ Λ, x z = y z) → T.op x = T.op y)
    (hc : ∀ x, ∀ i ∈ M, i ∈ Λ → Commute (T.op x) (Z Λ i)) : Piece I M J G u L where
  op x := embed hs (T.op x)
  measurable := (continuous_embed hs).measurable.comp (T.measurable.mono (localSpace_mono hj) le_rfl)
  congr x hx y hy he := congrArg (embed hs) (ha x (hg hx) y (hg hy) (fun z hz => he z (hs hz)))
  adjoint x := (T.adjoint x).map _
  total x := embed_total hs (T.conserve x)
  control x i hi := by
    by_cases h : i ∈ Λ
    · have he := (hc x i hi h).map (embed hs)
      rwa [embed_Z hs h] at he
    · exact (embed_supported hs _).commute (Z_supported _ _) (disjoint_singleton_right.mpr h)
  along x hx v hv :=
    ((T.along x (hg hx) v (fun z hz => hv z (hj hz))).embed hs).enlarge hg le_rfl

def problem (P : Piece I M J G u L) (hd : Disjoint I M) (hs : I ∪ M ⊆ J)
    (D : Set Sample) (hm : MeasurableSet[localSpace field J] D)
    (hb : ∀ ω ∈ D, ∀ z ∈ J, |ω z| ≤ 1)
    (hg : ∀ ω ∈ D, ∀ x : Sample, (∀ z ∈ J, |x z-ω z| ≤ (u^200)⁻¹) → x ∈ G)
    (hl : L ≤ (u^900)⁻¹) (z : Config M) : CoreProblem u I M J where
  disjoint := hd
  subset := hs
  active := D
  domain := G
  measurable := hm
  fields := hb
  margin := hg
  V x := sector I z (P.op x)
  V_meas := (sector I z).continuous.measurable.comp P.measurable
  V_congr x hx y hy he := congrArg (sector I z) (P.congr x hx y hy he)
  V_adjoint x _ := sector_adjoint z (P.adjoint x)
  V_conserve x _ := sector_total hd _ (P.control x) (P.total x) z
  V_along x hx v hv :=
    ((P.along x hx v hv).linear (sector I z) (sector_norm_le z)).enlarge (Set.Subset.refl _) hl

lemma reconstruct (P : Piece I M J G u L) (hd : Disjoint I M) (h : I ∪ M ⊆ Λ) (x : Sample) :
    controlled hd h (fun z => sector I z (P.op x)) = embed h (P.op x) := by
  rw [← controlled_sector hd _ (P.control x),embed_controlled]
  simp only [sector_controlled]

end Piece
end Mbl.Heisenberg.Rotation
