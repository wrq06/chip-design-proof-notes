import BorrowedCNOT
namespace ShallowCNOT
universe u
variable {W : Type u}
/-- Partial specification version. It is enough to check the full circuit on
the one clean-borrowed input of interest and on one basis vector per borrowed
wire. Other wires may include clean workspace whose input is constrained. -/
theorem erase_local [DecidableEq W] (A B C : Layer W) (keep : W → Bool) (z : Bits W)
    (h0 : ∀ a, keep a = false → z a = false)
    (hf : ∀ a, keep a = false → C.run (B.run (A.run z)) a = false)
    (hb : ∀ a, keep a = false → C.run (B.run (A.run (basis a))) = basis a) :
    ∀ t, keep t = true → C.run (B.run (A.run z)) t =
      (C.erase keep).run ((B.erase keep).run ((A.erase keep).run z)) t := by
  have one := A.compare keep z z (fun _ _ => rfl) (fun _ a _ da _ => h0 a da)
  have two := B.compare keep (A.run z) _ one (by
    intro t a _ da bt
    exact middle_zero A B C z (h0 a da) (hf a da) (hb a da) bt)
  apply C.compare keep _ _ two
  intro t a _ da ct
  simpa [Layer.run,C.disjoint ct] using hf a da

inductive Role | data | clean | dirty deriving DecidableEq
def keep (r : W → Role) (j : W) : Bool := decide (r j ≠ Role.dirty)
def mask (r : W → Role) (x : Bits W) : Bits W :=
  fun j => if r j = Role.data then x j else false
def legal (r : W → Role) (x : Bits W) : Prop := ∀ j, r j = Role.clean → x j = false

/-- With arbitrary mixed scratch, deleting all gates incident to dirty wires
preserves a correct depth-three CNOT implementation on every legal input.
Gates on clean scratch may remain and clean outputs remain zero. -/
theorem erase_mixed [DecidableEq W] (A B C : Layer W) (r : W → Role) (M : Bits W → Bits W)
    (impl : ∀ x, legal r x → ∀ t, C.run (B.run (A.run x)) t =
       match r t with
       | .data => M (mask r x) t
       | .clean => false
       | .dirty => x t)
    (x : Bits W) (hx : legal r x) :
    (C.erase (keep r)).run ((B.erase (keep r)).run ((A.erase (keep r)).run x)) =
        C.run (B.run (A.run x)) := by
  have mask0 : mask r (fun _ => false) = fun _ => false := by
    funext t; simp [mask]
  have zeroM : ∀ t, r t = Role.data → M (fun _ => false) t = false := by
    intro t dt
    have g : ∀ (l : Layer W), l.run (fun _ => false) = fun _ => false := by
      intro l; funext j; cases h : l.src j <;> simp [Layer.run,h]
    have h := impl (fun _ => false) (fun _ _ => rfl) t
    simpa [g,dt,mask0] using h
  let z := mask r x
  have lz : legal r z := by intro t dt; simp [z,mask,dt]
  have idem : mask r z = z := by funext t; cases dt : r t <;> simp [z,mask,dt]
  have h0 : ∀ a, keep r a = false → z a = false := by
    intro a da; have d : r a = Role.dirty := by simpa [keep] using da
    simp [z,mask,d]
  have hf : ∀ a, keep r a = false → C.run (B.run (A.run z)) a = false := by
    intro a da; have d : r a = Role.dirty := by simpa [keep] using da
    simpa [d,h0 a da] using impl z lz a
  have hb : ∀ a, keep r a = false → C.run (B.run (A.run (basis a))) = basis a := by
    intro a da; have d : r a = Role.dirty := by simpa [keep] using da
    have lc : legal r (basis a) := by
      intro j dj; have ne : j ≠ a := by intro eq; subst j; rw [d] at dj; contradiction
      simp [basis,ne]
    have hm : mask r (basis a) = fun _ => false := by
      funext j; by_cases e : j = a
      · subst j; simp [d,mask]
      · simp [basis,mask,e]
    funext j
    have h := impl (basis a) lc j
    cases dj : r j with
    | dirty => simpa [dj] using h
    | clean => simpa [dj,lc j dj] using h
    | data =>
      have ne : j ≠ a := by intro eq; subst j; rw [d] at dj; contradiction
      simpa [dj,hm,zeroM j dj,basis,ne] using h
  funext t
  cases kt : keep r t with
  | false =>
    have dt : r t = Role.dirty := by simpa [keep] using kt
    simp [Layer.erase_idle _ _ _ kt,impl x hx t,dt]
  | true =>
    have one := A.erase_agree (keep r) x z (by
      intro a ka
      cases da : r a <;> simp_all [keep,z,mask,hx]
      exact hx a da)
    have two := B.erase_agree (keep r) _ _ one
    have three := C.erase_agree (keep r) _ _ two t kt
    rw [three, ← erase_local A B C (keep r) z h0 hf hb t kt]
    rw [impl z lz t,impl x hx t,idem]
    cases dt : r t <;> simp_all [z,keep]
#print axioms erase_mixed
end ShallowCNOT

