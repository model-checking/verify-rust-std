import Lean

namespace CH28Reverse

/-- Pure, byte-slice specialization of the pinned `Iter<u8>` state. `endOff`
    is the end-pointer offset from the same live shared start allocation. -/
inductive Back where
  | empty
  | badRead
  | item (endOff : Nat) (byte : UInt8)
  deriving Repr

def nextBack (xs : List UInt8) (endOff : Nat) : Back :=
  if endOff == 0 then .empty else
    match xs[endOff - 1]? with
    | none => .badRead
    | some x => .item (endOff - 1) x

inductive Fault where
  | exhaustedFuel | pastSlice | decrementUnderflow | assertionFalse
  deriving Repr

inductive Outcome where
  | failed (why : Fault)
  | returned (result : Option Nat) (endOff : Nat) (readIndices : List Nat)
  deriving Repr

def logRead (j : Nat) : Outcome → Outcome
  | .failed f => .failed f
  | .returned r e rs => .returned r e (j :: rs)

/-- Instrument the real body: `next_back`; decrement `i`; fixed pure predicate;
    assert `i<n` at `Some`; otherwise continue. The fuel is a mathematical
    termination measure, not a bound on admitted slice lengths. -/
def scan (xs : List UInt8) (pred : UInt8 → Bool) (n : Nat) : Nat → Nat → Nat → Outcome
  | 0, _, _ => .failed .exhaustedFuel
  | fuel + 1, e, i =>
      match nextBack xs e with
      | .empty => .returned none e []
      | .badRead => .failed .pastSlice
      | .item e' x =>
        if i = 0 then .failed .decrementUnderflow else
          if pred x then
            if i - 1 < n then .returned (some (i - 1)) e' [e'] else .failed .assertionFalse
          else logRead e' (scan xs pred n fuel e' (i - 1))

/-- Exact read offsets, in the order they are visited: upper bound exclusive. -/
def descending (lo : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => if lo ≤ m then m :: descending lo m else []

def Spec (xs : List UInt8) (pred : UInt8 → Bool) (m : Nat) : Outcome → Prop
  | .failed _ => False
  | .returned none e rs =>
      e = 0 ∧ rs = descending 0 m ∧ (∀ j ∈ rs, j < m) ∧
      ∀ j, j < m → ∃ x, xs[j]? = some x ∧ pred x = false
  | .returned (some j) e rs =>
      e = j ∧ rs = descending j m ∧ (∀ r ∈ rs, r < m) ∧ j < m ∧
      (∃ x, xs[j]? = some x ∧ pred x = true) ∧
      ∀ k, j < k → k < m → ∃ x, xs[k]? = some x ∧ pred x = false

theorem nextBack_step (xs : List UInt8) {m : Nat} (hpos : 0 < m) (hm : m ≤ xs.length) :
    ∃ b, xs[m - 1]? = some b ∧ nextBack xs m = .item (m - 1) b := by
  have hidx : m - 1 < xs.length := by omega
  have hne : m ≠ 0 := by omega
  refine ⟨xs[m - 1], ?_, ?_⟩
  · simp [List.getElem?_eq_getElem hidx]
  · simp [nextBack, hne, List.getElem?_eq_getElem hidx]

private theorem logRead_preserves {xs : List UInt8} {pred : UInt8 → Bool}
    {k : Nat} {b : UInt8} {out : Outcome}
    (hval : xs[k]? = some b) (hpred : pred b = false) (hs : Spec xs pred k out) :
    Spec xs pred (k + 1) (logRead k out) := by
  cases out with
  | failed f => exact False.elim hs
  | returned r e rs =>
    cases r with
    | none =>
      obtain ⟨he, htrace, hreads, hall⟩ := hs
      refine ⟨he, by simp [descending, htrace], ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with same | prior
        · omega
        · have := hreads j prior; omega
      · intro j hj
        by_cases heq : j = k
        · subst j; exact ⟨b,hval,hpred⟩
        · exact hall j (by omega)
    | some j =>
      obtain ⟨he, htrace, hreads, hj, hfound, hlast⟩ := hs
      refine ⟨he, by simp [descending, htrace, show j ≤ k by omega], ?_, by omega, hfound, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with same | prior
        · omega
        · have := hreads r prior; omega
      · intro r hjr hr
        by_cases heq : r = k
        · subst r; exact ⟨b,hval,hpred⟩
        · exact hlast r hjr (by omega)

theorem scan_invariant (xs : List UInt8) (pred : UInt8 → Bool) (n : Nat)
    (hn : n ≤ xs.length) (m : Nat) (hm : m ≤ n) :
    ∀ fuel, m < fuel → Spec xs pred m (scan xs pred n fuel m m) := by
  induction m with
  | zero =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      change Spec xs pred 0 (scan xs pred n (f + 1) 0 0)
      simp [scan, nextBack, Spec, descending]
  | succ k ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      have hidx : k < xs.length := by omega
      let x : UInt8 := xs[k]
      have hv : xs[k]? = some x := List.getElem?_eq_getElem hidx
      have hkn : k < n := by omega
      rw [scan]
      have hb : nextBack xs (k + 1) = .item k x := by
        simp [nextBack, hv]
      rw [hb]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      cases hp : pred x with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact logRead_preserves hv hp (ih (by omega) f (by omega))
      | true =>
        simp only [ite_true, hkn]
        change Spec xs pred (k + 1) (.returned (some k) k [k])
        refine ⟨rfl, ?_, ?_, by omega, ⟨x, hv, hp⟩, ?_⟩
        · have hempty : descending k k = [] := by
            cases k with
            | zero => rfl
            | succ j => simp [descending]
          simp [descending, hempty]
        · intro j hj
          have he : j = k := List.mem_singleton.mp hj
          omega
        · intro r hkr hr; omega

def notNine (x : UInt8) : Bool := x != 57

theorem round_up_reverse_search (xs : List UInt8) :
    Spec xs notNine xs.length (scan xs notNine xs.length (xs.length + 1) xs.length xs.length) :=
  scan_invariant xs notNine xs.length (Nat.le_refl _) xs.length (Nat.le_refl _) _ (by omega)

/-- Native obligation cut at a nonempty `next_back` on `u8`: the predecessor
    belongs to the original half-open slice and to the same allocated object.
    `maxWord` covers the input size so the machine-word decrement cannot wrap. -/
theorem pre_dec_end_obligations {base len e allocationSize maxWord : Nat}
    (hrange : base + len ≤ allocationSize) (hword : len ≤ maxWord)
    (he : e ≤ len) (hnonempty : 0 < e) :
    e - 1 < len ∧ e - 1 ≤ maxWord ∧ base ≤ base + (e - 1) ∧
    base + (e - 1) < base + len ∧ base + (e - 1) < allocationSize := by omega

/-- Caller's concrete carry boundary: on a matching byte, `i+1..N` is a
    valid suffix, also for the one-past, zero-count case. Both adds fit the
    original allocation, so no oversized machine-word count is required. -/
theorem checked_tail_extent {base len i allocationSize maxWord : Nat}
    (hi : i < len) (hrange : base + len ≤ allocationSize) (hword : len ≤ maxWord) :
    i + 1 ≤ len ∧ i + 1 ≤ maxWord ∧ base + (i + 1) ≤ allocationSize ∧
    base + (i + 1) + (len - (i + 1)) = base + len := by omega

/-- Pure result condition exported to the verified Rust cursor caller. -/
def UniqueResult (xs : List UInt8) (r : Option Nat) : Prop :=
  match r with
  | none => ∀ j, j < xs.length → ∃ x, xs[j]? = some x ∧ x = 57
  | some i => i < xs.length ∧ (∃ x, xs[i]? = some x ∧ x ≠ 57) ∧
      ∀ j, i < j → j < xs.length → ∃ x, xs[j]? = some x ∧ x = 57

private theorem refusesNine {x : UInt8} (h : notNine x = true) : x ≠ 57 := by
  intro he; simp [he, notNine] at h

private theorem exactNine {x : UInt8} (h : notNine x = false) : x = 57 := by
  simpa [notNine] using h

theorem spec_implies_caller_result {xs : List UInt8} {r : Option Nat} {e : Nat} {seen : List Nat}
    (h : Spec xs notNine xs.length (.returned r e seen)) : UniqueResult xs r := by
  cases r with
  | none =>
    intro j hj
    obtain ⟨x, hx, hp⟩ := h.2.2.2 j hj
    exact ⟨x, hx, exactNine hp⟩
  | some i =>
    obtain ⟨_, _, _, hi, ⟨x, hx, hp⟩, htail⟩ := h
    refine ⟨hi, ⟨x, hx, refusesNine hp⟩, ?_⟩
    intro j hij hj
    obtain ⟨b, hb, hbp⟩ := htail j hij hj
    exact ⟨b, hb, exactNine hbp⟩

theorem caller_result_is_unique (xs : List UInt8) {a b : Option Nat}
    (ha : UniqueResult xs a) (hb : UniqueResult xs b) : a = b := by
  have disagree {j : Nat} {x y : UInt8} (hx : xs[j]? = some x) (hy : xs[j]? = some y)
      (hn : x ≠ 57) (he : y = 57) : False := by
    exact hn ((Option.some.inj (hx.symm.trans hy)).trans he)
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      obtain ⟨hj, ⟨x, hx, hn⟩, _⟩ := hb
      obtain ⟨y, hy, he⟩ := ha j hj
      exact False.elim (disagree hx hy hn he)
  | some i =>
    cases b with
    | none =>
      obtain ⟨hi, ⟨x, hx, hn⟩, _⟩ := ha
      obtain ⟨y, hy, he⟩ := hb i hi
      exact False.elim (disagree hx hy hn he)
    | some j =>
      obtain ⟨hi, ⟨x, hx, hxn⟩, hta⟩ := ha
      obtain ⟨hj, ⟨y, hy, hyn⟩, htb⟩ := hb
      rcases Nat.lt_trichotomy i j with hlt | he | hgt
      · obtain ⟨z, hz, he⟩ := hta j hlt hj
        exact False.elim (disagree hy hz hyn he)
      · exact congrArg some he
      · obtain ⟨z, hz, he⟩ := htb i hgt hi
        exact False.elim (disagree hx hz hxn he)

/-- Pure result shape of the proved `scan_cursor.rs` postcondition.
    The logical-list representation correspondence remains a modeling boundary. -/
def CursorPost (xs : List UInt8) (r : Option Nat) : Prop :=
  match r with
  | none => xs.all (fun byte => byte == 57) = true
  | some i => i < xs.length ∧ (∃ x, xs[i]? = some x ∧ x ≠ 57) ∧
      (xs.drop (i + 1)).all (fun byte => byte == 57) = true

theorem cursor_post_implies_unique_result {xs : List UInt8} {r : Option Nat}
    (h : CursorPost xs r) : UniqueResult xs r := by
  cases r with
  | none =>
    intro j hj
    have allNine := List.all_eq_true.mp h
    exact ⟨xs[j], List.getElem?_eq_getElem hj, by simpa using allNine xs[j] (List.getElem_mem hj)⟩
  | some i =>
    obtain ⟨hi, hfound, htail⟩ := h
    refine ⟨hi, hfound, ?_⟩
    intro j hij hj
    have allNine := List.all_eq_true.mp htail
    have hx : xs[j]? = some xs[j] := List.getElem?_eq_getElem hj
    have hj' : i + 1 + (j - (i + 1)) = j := by omega
    have inTail : (xs.drop (i + 1))[j - (i + 1)]? = some xs[j] := by
      rw [List.getElem?_drop, hj', hx]
    exact ⟨xs[j], hx, by simpa using allNine xs[j] (List.mem_of_getElem? inTail)⟩

theorem pinned_model_and_cursor_result_agree (xs : List UInt8) {a b : Option Nat}
    {e : Nat} {seen : List Nat} (ha : Spec xs notNine xs.length (.returned a e seen))
    (hb : CursorPost xs b) : a = b :=
  caller_result_is_unique xs (spec_implies_caller_result ha) (cursor_post_implies_unique_result hb)

#print axioms CH28Reverse.nextBack_step
#print axioms CH28Reverse.scan_invariant
#print axioms CH28Reverse.round_up_reverse_search
#print axioms CH28Reverse.pre_dec_end_obligations
#print axioms CH28Reverse.checked_tail_extent
#print axioms CH28Reverse.spec_implies_caller_result
#print axioms CH28Reverse.caller_result_is_unique
#print axioms CH28Reverse.cursor_post_implies_unique_result
#print axioms CH28Reverse.pinned_model_and_cursor_result_agree

end CH28Reverse
