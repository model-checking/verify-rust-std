import ArbitraryCallback
import ReverseScan

namespace CH28RpositionLift

def eraseFaultDetail : CH28Reverse.Outcome → Outcome
  | .failed _ => .fault
  | .returned r e rs => .returned r e rs

private theorem erase_cons (i : Nat) (o : CH28Reverse.Outcome) :
    eraseFaultDetail (CH28Reverse.logRead i o) = consRead i (eraseFaultDetail o) := by
  cases o <;> rfl

def actualDecision (_ : Nat) (byte : UInt8) : Decision :=
  if CH28Reverse.notNine byte then .accept else .skip

/-- The arbitrary-decision and fixed-predicate models agree step by step for
    the exact predicate selected by the native Round-up closure (O0 load +
    icmp ne i8 ..., 57). This proof checks the relation all the way through
    both definitions, not an appeal to their names or a shared tested input. -/
theorem exact_callback_agrees (xs : List UInt8) (n f : Nat) :
    ∀ e i, loop xs actualDecision n f e i =
      eraseFaultDetail (CH28Reverse.scan xs CH28Reverse.notNine n f e i) := by
  induction f with
  | zero => intro e i; rfl
  | succ f ih =>
      intro e i
      by_cases he : e = 0
      · simp [loop, CH28Reverse.scan, CH28Reverse.nextBack, he, eraseFaultDetail]
      · simp only [loop, CH28Reverse.scan, CH28Reverse.nextBack, beq_iff_eq, he, ite_false]
        cases hx : xs[e - 1]? with
        | none => simp [eraseFaultDetail]
        | some x =>
            by_cases hz : i = 0
            · simp [hz, eraseFaultDetail]
            · simp only [hz, ite_false, actualDecision]
              cases hd : CH28Reverse.notNine x with
              | false => simp [erase_cons, ih]
              | true => by_cases hl : i - 1 < n <;> simp [hl, eraseFaultDetail]

def HitResult (xs : List UInt8) : Outcome → Prop
  | .returned r _ _ => CH28Reverse.UniqueResult xs r
  | _ => False

/-- The exact callback term implies the last non-nine result. The bridge
    into Rust relies on the separately frozen source+native closure chain;
    this is not a last-non-nine fact for arbitrary FnMut in the rsspec. -/
theorem actual_callback_result (xs : List UInt8) :
    HitResult xs (loop xs actualDecision xs.length (xs.length + 1) xs.length xs.length) := by
  rw [exact_callback_agrees]
  have h := CH28Reverse.round_up_reverse_search xs
  generalize he : CH28Reverse.scan xs CH28Reverse.notNine xs.length (xs.length + 1)
    xs.length xs.length = o at h ⊢
  cases o with
  | failed f => exact False.elim h
  | returned r e rs => exact CH28Reverse.spec_implies_caller_result h

/-- Two closures legal at the generic signature disagree precisely where
    importing a last-non-nine result without a closure witness would fail. -/
theorem fixed_predicate_witness_is_necessary :
    loop [(57 : UInt8)] (fun _ _ => .accept) 1 2 1 1 = .returned (some 0) 0 [0] ∧
    loop [(57 : UInt8)] actualDecision 1 2 1 1 = .returned none 0 [0] := by decide

#print axioms exact_callback_agrees
#print axioms actual_callback_result
#print axioms fixed_predicate_witness_is_necessary

end CH28RpositionLift
