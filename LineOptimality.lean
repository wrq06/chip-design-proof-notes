import BorrowedCNOT
namespace ShallowCNOT
open Wire
/-- Every used edge of a three-wire line is incident to the middle wire. -/
def onLine (l : Layer Wire) : Prop := ∀ t s, l.src t = some s → s = D ∨ t = D

theorem line_erases (l : Layer Wire) (top : onLine l) (x : Bits Wire) :
    (l.erase isData).run x = x := by
  funext t
  cases h : l.src t with
  | none => cases t <;> simp [Layer.run,Layer.erase,h,isData]
  | some s =>
    obtain hs | ht := top t s h
    · subst s; cases t <;> simp [Layer.run,Layer.erase,h,isData,Option.filter]
    · subst t; simp [Layer.run,Layer.erase,isData]

def remote (x : Bits Wire) : Bits Wire :=
  fun j => match j with | X => x X | D => x D | Y => xor (x Y) (x X)

/-- The four-edge bridge attains the exact minimum possible depth for remote
CNOT over this three-wire coupling graph, with arbitrary choice of local gates. -/
theorem line_no_three (A B C : Layer Wire) (a : onLine A) (b : onLine B) (c : onLine C) :
    ¬ (∀ x, C.run (B.run (A.run x)) = remote x) := by
  intro h
  have impl : ∀ x t, C.run (B.run (A.run x)) t =
      if isData t then remote (fun j => if isData j then x j else false) t else x t := by
    intro x t; rw [h x]; cases t <;> rfl
  have e := erase_correct A B C isData remote impl (basis X)
  rw [line_erases A a,line_erases B b,line_erases C c,h] at e
  have v := congrFun e Y
  simp [basis,remote] at v

theorem line_four_exists :
    onLine XD ∧ onLine DY ∧ (∀ x, DY.run (XD.run (DY.run (XD.run x))) = remote x) := by
  refine ⟨?_,?_,bridge_four⟩ <;> intro t s ht <;> cases t <;> cases s <;>
    simp_all [XD,DY,single]

#print axioms line_no_three
#print axioms line_four_exists
end ShallowCNOT

