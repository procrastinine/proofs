module

public import Monitored.Circuit
public import Monitored.Trajectory

/-!
# Two-site gates with physical input and output indices
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

variable {n : ℕ} {p : Program}

theorem edge_next {e d : Edge n p} (h : e.1 = d.1)
    (ha : (graph n p).a e = (graph n p).a d) : e = d := by
  obtain ⟨i,⟨⟨v,w⟩,hw⟩⟩ := e
  obtain ⟨j,⟨⟨u,x⟩,hx⟩⟩ := d
  change i = j at h
  subst j
  have hv : v = u := congrArg Subtype.val ha
  subst u
  cases unique_next (noRepeat_wire p i.val) hw hx
  rfl

theorem edge_prev {e d : Edge n p} (h : e.1 = d.1)
    (hb : (graph n p).b e = (graph n p).b d) : e = d := by
  obtain ⟨i,⟨⟨w,v⟩,hw⟩⟩ := e
  obtain ⟨j,⟨⟨x,u⟩,hx⟩⟩ := d
  change i = j at h
  subst j
  have hv : v = u := congrArg Subtype.val hb
  subst u
  cases unique_prev (noRepeat_wire p i.val) hw hx
  rfl

theorem no_entry (e : Edge n p) : (graph n p).b e ≠ (graph n p).input := by
  have h : some e.2.val.2 ∈ column e.1.val p := (link_incident e.2.property).2
  exact fun he => (in_column h).1 (congrArg Subtype.val he)

theorem no_exit (e : Edge n p) : (graph n p).a e ≠ (graph n p).output := by
  have h (v : Node) (i : ℕ) : (.output,v) ∉ links (column i p) := by
    clear e
    induction p with
    | nil => simp [column,links,step]
    | cons w p ih =>
      cases w with
      | join x y =>
        rw [column]
        split <;> simp [ih]
      | keep s =>
        rw [column]
        split <;> simp [ih]
  intro he
  have ht := e.2.property
  have hu : e.2.val.1 = .output := congrArg Subtype.val he
  have hv : (Node.output,e.2.val.2) ∈ links (wire e.1.val p) := hu ▸
    (show (e.2.val.1,e.2.val.2) ∈ links (wire e.1.val p) from ht)
  simp [wire,h] at hv

abbrev Slot (n : ℕ) (p : Program) (v : Vertex p) := (graph n p).Port v

def inputSlot (n : ℕ) (p : Program) : Slot n p (graph n p).input ↪ Fin n where
  toFun e := e.val.1
  inj' e d h := Subtype.ext (edge_next h
    ((e.property.resolve_right (no_entry _)).trans
      (d.property.resolve_right (no_entry _)).symm))

def outputSlot (n : ℕ) (p : Program) : Slot n p (graph n p).output ↪ Fin n where
  toFun e := e.val.1
  inj' e d h := Subtype.ext (edge_prev h
    ((e.property.resolve_left (no_exit _)).trans
      (d.property.resolve_left (no_exit _)).symm))

def Node.left : Node → ℕ
  | .gate _ x _ => x
  | _ => 0

def address {v : Vertex p} (e : Slot n p v) : Bool × Bool :=
  (decide ((graph n p).a e.val = v), decide (e.val.1.val = v.val.left))

theorem gate_location {v : Vertex p} {k x y : ℕ} (hv : v.val = .gate k x y) (e : Slot n p v) :
    e.val.1.val = x ∨ e.val.1.val = y := by
  have h : some v.val ∈ wire e.val.1.val p := by
    rcases e.property with ha|hb
    · rw [← congrArg Subtype.val ha]
      exact (link_incident e.val.2.property).1
    · rw [← congrArg Subtype.val hb]
      exact List.mem_of_mem_tail (link_incident e.val.2.property).2
  rcases List.mem_cons.mp h with he|ht
  · simp [hv] at he
  · exact (in_column ht).2.2 _ _ _ hv

def gateSlot (j : (graph n p).Site) : Slot n p j.val ↪ Bool × Bool where
  toFun := address
  inj' e d h := by
    obtain ⟨ho,hc⟩ := Prod.mk.inj h
    have hj : ∃ k x y, j.val.val = .gate k x y := by
      cases he : j.val.val with
      | input => exact (j.property.1 (Subtype.ext he)).elim
      | output => exact (j.property.2 (Subtype.ext he)).elim
      | gate k x y => exact ⟨k,x,y,rfl⟩
    obtain ⟨k,x,y,hv⟩ := hj
    have he := gate_location hv e
    have hd := gate_location hv d
    simp only [hv, Node.left,decide_eq_decide] at hc
    have hcol : e.val.1 = d.val.1 := Fin.ext (by grind)
    simp only [decide_eq_decide] at ho
    apply Subtype.ext
    by_cases ha : (graph n p).a e.val = j.val
    · exact edge_next hcol (ha.trans (ho.mp ha).symm)
    · exact edge_prev hcol ((e.property.resolve_left ha).trans
        (d.property.resolve_left (mt ho.mpr ha)).symm)

variable {D : Type*}

def complete {A B : Type*} (i : A ↪ B) (fill : B → D) : (A → D) ↪ (B → D) where
  toFun x := Function.extend i x fill
  inj' x y h := by
    funext a
    exact (i.injective.extend_apply x fill a).symm.trans
      ((congrFun h (i a)).trans (i.injective.extend_apply y fill a))

/-- The two output legs (true) and the two input legs (false)
index the row and column of a single gate matrix. -/
def matrixIndices (j : (graph n p).Site) (fill : Bool × Bool → D) :
    (Slot n p j.val → D) ↪ (Bool → D) × (Bool → D) where
  toFun x := (fun b => complete (gateSlot j) fill x (true,b),
    fun b => complete (gateSlot j) fill x (false,b))
  inj' x y h := by
    apply (complete (gateSlot j) fill).injective
    funext s
    obtain ⟨a,b⟩ := s
    cases a
    · exact congrFun (congrArg Prod.snd h) b
    · exact congrFun (congrArg Prod.fst h) b

abbrev physical (D : Type*) (n : ℕ) (p : Program) := fun _ : (graph n p).Site => Bool → D

abbrev Basis (n : ℕ) (D : Type*) := Fin n → D

/-- The values at missing legs are supplied by the measurement
outcomes. The rank result is uniform in all these pins. -/
structure Pins (n : ℕ) (D : Type*) where
  input : Basis n D
  output : Basis n D
  gates : Node → Bool × Bool → D

def pins (p : Program) (r : Pins n D) :
    (graph n p).Record D (Basis n D) (Basis n D) (physical D n p) where
  addr j := matrixIndices j (r.gates j.val.val)
  inp := complete (inputSlot n p) r.input
  out := complete (outputSlot n p) r.output

def constantPins (n : ℕ) (d : D) : Pins n D where
  input _ := d
  output _ := d
  gates _ _ := d

end Cylinder

end Monitored.Row
