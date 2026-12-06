import Std

/-! Three matching layers of CNOTs need no restored borrowed workspace.
A layer records the (optional) control for each target. Controls are untouched
and each occurs at most once. The wire type may be arbitrary. -/
namespace ShallowCNOT
universe u
variable {W : Type u}
abbrev Bits (W : Type u) := W → Bool

structure Layer (W : Type u) where
  src : W → Option W
  disjoint : ∀ {t s}, src t = some s → src s = none
  unique : ∀ {t t' s}, src t = some s → src t' = some s → t = t'

def Layer.run (l : Layer W) (x : Bits W) (t : W) : Bool :=
  match l.src t with
  | none => x t
  | some s => xor (x t) (x s)

theorem Layer.undo (l : Layer W) (x : Bits W) : l.run (l.run x) = x := by
  funext t
  cases e : l.src t with
  | none => simp [Layer.run, e]
  | some s =>
    have h := l.disjoint e
    simp only [Layer.run, e, h]
    cases x t <;> cases x s <;> decide

section
variable [DecidableEq W]
def basis (a : W) (t : W) : Bool := decide (t = a)

theorem Layer.basis_target (l : Layer W) {a s : W} (e : l.src a = some s) :
    l.run (basis a) = basis a := by
  funext t
  cases h : l.src t with
  | none => simp [Layer.run, h]
  | some v =>
    have ne : v ≠ a := by
      intro eq
      subst v
      have k := l.disjoint h
      simp [e] at k
    simp [Layer.run, h, basis, ne]

theorem Layer.forks (l : Layer W) {a t : W} (e : l.src t = some a) :
    l.run (basis a) ≠ basis a := by
  have ne : t ≠ a := by
    intro eq
    subst t
    have k := l.disjoint e
    simp [e] at k
  intro h
  have ht := congrFun h t
  simp [Layer.run, basis, e, ne] at ht

/-- Pointwise obstruction: if the middle layer uses a borrowed control,
its bit is zero after the first layer on a clean-workspace input. -/
theorem middle_zero (A B C : Layer W) (x : Bits W) {a t : W}
    (h0 : x a = false) (hf : C.run (B.run (A.run x)) a = false)
    (hb : C.run (B.run (A.run (basis a))) = basis a)
    (bt : B.src t = some a) : A.run x a = false := by
  cases hA : A.src a with
  | none => simpa [Layer.run, hA] using h0
  | some s =>
    cases hC : C.src a with
    | none =>
      simpa [Layer.run, hC, B.disjoint bt] using hf
    | some r =>
      have ha := A.basis_target hA
      have hc := C.basis_target hC
      rw [ha] at hb
      have h := congrArg C.run hb
      rw [C.undo, hc] at h
      exact (B.forks bt h).elim

end

/-- Keep only gates whose two endpoints are data wires. -/
def Layer.erase (l : Layer W) (data : W → Bool) : Layer W where
  src t := if data t then (l.src t).filter data else none
  disjoint := by
    intro t s e
    split at e <;> simp_all
    cases h : l.src t with
    | none => simp [h] at e
    | some k =>
      simp [h, Option.filter] at e
      obtain ⟨rfl, _⟩ := e
      exact Or.inl (l.disjoint h)
  unique := by
    intro t t' s e f
    have orig : ∀ j, (if data j then (l.src j).filter data else none) = some s →
        l.src j = some s := by
      intro j hj
      split at hj <;> simp_all

    exact l.unique (orig t e) (orig t' f)

/-- Per-layer simulation invariant: two starting states agree on data wires,
and all ancillary controls of gates into data carry zero in the full circuit. -/
theorem Layer.compare (l : Layer W) (data : W → Bool) (x z : Bits W)
    (agree : ∀ t, data t = true → x t = z t)
    (safe : ∀ t a, data t = true → data a = false → l.src t = some a → x a = false) :
    ∀ t, data t = true → l.run x t = (l.erase data).run z t := by
  intro t dt
  cases h : l.src t with
  | none => simp [Layer.run, Layer.erase, dt, h, agree t dt]
  | some a =>
    cases da : data a with
    | false => simp [Layer.run, Layer.erase, dt, h, da, Option.filter, safe t a dt da h, agree t dt]
    | true => simp [Layer.run, Layer.erase, dt, h, da, Option.filter, agree t dt, agree a da]

/-- Any three matching layers implementing M on data and identity on arbitrary
borrowed inputs still implement M after locally deleting every workspace gate.
Data and workspace are an arbitrary partition; no new couplings are introduced.
Input z below is the original data with zero workspace. -/
theorem erase_three [DecidableEq W] (A B C : Layer W) (data : W → Bool) (M : Bits W → Bits W)
    (impl : ∀ x t, C.run (B.run (A.run x)) t =
       if data t then M (fun j => if data j then x j else false) t else x t)
    (z : Bits W) (clean : ∀ a, data a = false → z a = false) :
    ∀ t, data t = true → C.run (B.run (A.run z)) t =
      (C.erase data).run ((B.erase data).run ((A.erase data).run z)) t := by
  have zeroM : ∀ t, data t = true → M (fun _ => false) t = false := by
    intro t dt
    have g : ∀ (l : Layer W), l.run (fun _ => false) = fun _ => false := by
      intro l; funext j; cases h : l.src j <;> simp [Layer.run,h]
    have h := impl (fun _ => false) t
    simp [g,dt] at h
    exact h
  have one : ∀ t, data t = true → A.run z t = (A.erase data).run z t :=
    A.compare data z z (fun _ _ => rfl) (fun _ a _ da _ => clean a da)
  have two := B.compare data (A.run z) ((A.erase data).run z) one (by
    intro t a _ da bt
    apply middle_zero A B C z (clean a da) _ _ bt
    · simpa [da,clean a da] using impl z a
    · funext j
      have masked : (fun k => if data k then basis a k else false) = fun _ => false := by
        funext k
        by_cases eq : k = a
        · subst k; simp [da]
        · simp [basis,eq]
      have h := impl (basis a) j
      rw [masked] at h
      cases dj : data j with
      | false => simpa [dj] using h
      | true =>
        have ne : j ≠ a := by intro eq; subst j; rw [da] at dj; contradiction
        simpa [dj,masked,zeroM j dj,basis,ne] using h)
  apply C.compare data _ _ two
  intro t a _ da ct
  have h := impl z a
  simpa [da,Layer.run,C.disjoint ct,clean a da] using h

/-- Erased layers never read the workspace when evaluating a data output. -/
theorem Layer.erase_agree (l : Layer W) (data : W → Bool) (v w : Bits W)
    (h : ∀ t, data t = true → v t = w t) :
    ∀ t, data t = true → (l.erase data).run v t = (l.erase data).run w t := by
  intro t dt
  cases e : l.src t with
  | none => simp [Layer.run,Layer.erase,dt,e,h t dt]
  | some a => cases d : data a <;> simp [Layer.run,Layer.erase,dt,e,d,h t dt,h a,Option.filter]

theorem Layer.erase_idle (l : Layer W) (data : W → Bool) (v : Bits W) {a : W}
    (d : data a = false) : (l.erase data).run v a = v a := by
  simp [Layer.run,Layer.erase,d]

/-- Erasure implements exactly the original transformation for every input,
including arbitrary borrowed bits. -/
theorem erase_correct [DecidableEq W] (A B C : Layer W) (data : W → Bool) (M : Bits W → Bits W)
    (impl : ∀ x t, C.run (B.run (A.run x)) t =
       if data t then M (fun j => if data j then x j else false) t else x t) (x : Bits W) :
    (C.erase data).run ((B.erase data).run ((A.erase data).run x)) = C.run (B.run (A.run x)) := by
  let z : Bits W := fun j => if data j then x j else false
  have clean : ∀ a, data a = false → z a = false := by intro a da; simp [z,da]
  have zz : (fun j => if data j then z j else false) = z := by
    funext j; cases h : data j <;> simp [z,h]
  funext t
  cases d : data t with
  | false => simp [Layer.erase_idle _ _ _ d,impl,d]
  | true =>
    have one := A.erase_agree data x z (by intro a da; simp [z,da])
    have two := B.erase_agree data _ _ one
    have three := C.erase_agree data _ _ two t d
    rw [three, ← erase_three A B C data M impl z clean t d]
    rw [impl,impl,zz]
    simp [d,z]

/- Sharpness on a three-wire line (data X,Y; borrowed D). Only X→D and
D→Y are used; erasing all D-incident gates removes every gate. -/
inductive Wire | X | D | Y deriving DecidableEq
open Wire
def single {W : Type u} [DecidableEq W] (s t : W) (ne : s ≠ t) : Layer W where
  src j := if j = t then some s else none
  disjoint := by intro j c h; split at h <;> simp_all
  unique := by intro j k c h g; split at h <;> split at g <;> simp_all

def XD := single X D (by decide)
def DY := single D Y (by decide)
def isData : Wire → Bool | D => false | _ => true

theorem bridge_four (x : Bits Wire) :
    DY.run (XD.run (DY.run (XD.run x))) =
        fun j => match j with | X => x X | D => x D | Y => xor (x Y) (x X) := by
  funext j
  cases j <;> simp [Layer.run,XD,DY,single]
  all_goals cases x X <;> cases x D <;> cases x Y <;> decide

theorem bridge_erased (x : Bits Wire) :
    (DY.erase isData).run ((XD.erase isData).run ((DY.erase isData).run ((XD.erase isData).run x))) = x := by
  funext j; cases j <;> simp [Layer.run,Layer.erase,XD,DY,single,isData,Option.filter]

#print axioms erase_correct
#print axioms bridge_four
#print axioms bridge_erased
end ShallowCNOT

