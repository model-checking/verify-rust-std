import Lean

namespace CH28RpositionLift

/-- Every outcome of a possibly stateful callback is admitted. Distinct visits
    have distinct cursor indices, so a sequence down one path can always be
    represented by assigning an arbitrary choice to each visited index. -/
inductive Decision where
  | accept | skip | unwind
  deriving DecidableEq

inductive Outcome where
  | fault
  | returned (result : Option Nat) (remaining : Nat) (reads : List Nat)
  | unwound (i : Nat) (remaining : Nat) (reads : List Nat)
  deriving DecidableEq

def consRead (i : Nat) : Outcome → Outcome
  | .fault => .fault
  | .returned r e rs => .returned r e (i :: rs)
  | .unwound j e rs => .unwound j e (i :: rs)

/-- The native algorithm, restricted to live non-ZST u8 storage. Separate
    cursor and index values allow the proof to check their equality. A read
    uses the original (immutable) shared range; frame/borrow/provenance of the
    Rust iterator forms the representation precondition for this model. -/
def loop (xs : List UInt8) (decide : Nat → UInt8 → Decision) (n : Nat) :
    Nat → Nat → Nat → Outcome
  | 0, _, _ => .fault
  | f + 1, e, i =>
      if e = 0 then .returned none e [] else
      match xs[e - 1]? with
      | none => .fault
      | some byte =>
          if i = 0 then .fault else
          match decide (e - 1) byte with
          | .skip => consRead (e - 1) (loop xs decide n f (e - 1) (i - 1))
          | .unwind => .unwound (e - 1) (e - 1) [e - 1]
          | .accept =>
              -- The actual `assert_unchecked(i < n)` fires only on this arm.
              if i - 1 < n then .returned (some (i - 1)) (e - 1) [e - 1]
              else .fault

/-- Minimum properties exposed across the new imported contract. An unwind
    installs no normal result; only its trace and still-valid cursor are
    characterized here. -/
def Safe (m : Nat) : Outcome → Prop
  | .fault => False
  | .returned none e rs => e = 0 ∧ ∀ j ∈ rs, j < m
  | .returned (some i) e rs => i < m ∧ e = i ∧ ∀ j ∈ rs, j < m
  | .unwound i e rs => i < m ∧ e = i ∧ ∀ j ∈ rs, j < m

private theorem prepend_safe {m : Nat} {o : Outcome} (h : Safe m o) :
    Safe (m + 1) (consRead m o) := by
  have push {rs : List Nat} (hr : ∀ j ∈ rs, j < m) :
      ∀ j ∈ m :: rs, j < m + 1 := by
    intro j hj
    rcases List.mem_cons.mp hj with same | prior
    · omega
    · have lo := hr j prior; omega
  cases o with
  | fault => exact False.elim h
  | returned r e rs =>
      cases r with
      | none => exact ⟨h.1, push h.2⟩
      | some i => have := h.1; exact ⟨by omega, h.2.1, push h.2.2⟩
  | unwound i e rs => have := h.1; exact ⟨by omega, h.2.1, push h.2.2⟩

theorem invariant (xs : List UInt8) (decide : Nat → UInt8 → Decision)
    {n : Nat} (hn : n ≤ xs.length) (m : Nat) (hm : m ≤ n) :
    ∀ f, m < f → Safe m (loop xs decide n f m m) := by
  induction m with
  | zero =>
      intro f hf; cases f with
      | zero => omega
      | succ f => simp [loop, Safe]
  | succ k ih =>
      intro f hf; cases f with
      | zero => omega
      | succ f =>
          have hk : k < xs.length := by omega
          have hkn : k < n := by omega
          simp only [loop, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
            List.getElem?_eq_getElem hk]
          cases hd : decide k xs[k] with
          | skip => exact prepend_safe (ih (by omega) f (by omega))
          | unwind => simp [Safe]
          | accept => simp [Safe, hkn]

/-- All lengths and each callback behavior, including unwind, not a harness
    bound and not a promise that an arbitrary callback behaves like not-nine. -/
theorem any_u8_callback (xs : List UInt8) (decide : Nat → UInt8 → Decision) :
    Safe xs.length (loop xs decide xs.length (xs.length + 1) xs.length xs.length) :=
  invariant xs decide (Nat.le_refl _) xs.length (Nat.le_refl _) _ (by omega)

/-- Deliberately false stronger normal result is discriminated even for this
    exact non-nine flavor: the first visited element may itself match. -/
theorem first_visited_can_match :
    loop [(8 : UInt8)] (fun _ x => if x = 57 then .skip else .accept) 1 2 1 1 =
      .returned (some 0) 0 [0] := by decide

#print axioms any_u8_callback
#print axioms first_visited_can_match

end CH28RpositionLift
