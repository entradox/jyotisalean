import Jyotish.Core

namespace Jyotish

abbrev RuleId := String

structure Citation where
  text    : String
  chapter : String
  verse   : String
  deriving DecidableEq, Repr, Inhabited

inductive RuleStatus where
  | active | cancelled | inactive
  deriving DecidableEq, Repr, Inhabited

def RuleStatus.label : RuleStatus → String
  | .active => "active" | .cancelled => "cancelled" | .inactive => "inactive"

structure Rule where
  id        : RuleId
  name      : String
  stratum   : Nat
  citation  : Citation
  cancels   : List RuleId := []
  predicate : TraditionProfile → EphemerisSnapshot → Bool

structure RuleOutcome where
  id          : RuleId
  name        : String
  stratum     : Nat
  citation    : Citation
  triggered   : Bool
  cancelledBy : List RuleId
  status      : RuleStatus
  deriving DecidableEq, Repr

def isStrictlyStratified (rules : List Rule) : Bool :=
  rules.all fun r =>
    r.cancels.all fun targetId =>
      match rules.find? (fun t => t.id == targetId) with
      | some t => t.stratum < r.stratum
      | none   => false

def activeCancellersOf (rules : List Rule) (prof : TraditionProfile) (s : EphemerisSnapshot)
    (targetId : RuleId) : List RuleId :=
  (rules.filter (fun c => c.predicate prof s && c.cancels.contains targetId)).map (·.id)

def evalRule (rules : List Rule) (prof : TraditionProfile) (s : EphemerisSnapshot)
    (r : Rule) : RuleOutcome :=
  let trig := r.predicate prof s
  let cancellers := activeCancellersOf rules prof s r.id
  let st : RuleStatus :=
    if !trig then .inactive
    else if cancellers.isEmpty then .active
    else .cancelled
  { id := r.id, name := r.name, stratum := r.stratum, citation := r.citation
  , triggered := trig, cancelledBy := if trig then cancellers else [], status := st }

def evalRuleSet (rules : List Rule) (prof : TraditionProfile) (s : EphemerisSnapshot) :
    List RuleOutcome :=
  rules.map (evalRule rules prof s)

def lookupRuleStatus (rules : List Rule) (prof : TraditionProfile) (s : EphemerisSnapshot)
    (rid : RuleId) : Option RuleStatus :=
  match (evalRuleSet rules prof s).find? (fun o => o.id == rid) with
  | some o => some o.status
  | none   => none

theorem evalRuleSet_deterministic (rules : List Rule) (prof : TraditionProfile)
    (s : EphemerisSnapshot) :
    evalRuleSet rules prof s = evalRuleSet rules prof s := rfl

theorem non_triggered_always_inactive (rules : List Rule) (prof : TraditionProfile)
    (s : EphemerisSnapshot) (r : Rule) (hFalse : r.predicate prof s = false) :
    (evalRule rules prof s r).status = .inactive := by
  unfold evalRule; simp [hFalse]

theorem cancelled_overrides_active (rules : List Rule) (prof : TraditionProfile)
    (s : EphemerisSnapshot) (r : Rule)
    (hTrue : r.predicate prof s = true)
    (hCancel : (activeCancellersOf rules prof s r.id).isEmpty = false) :
    (evalRule rules prof s r).status = .cancelled := by
  unfold evalRule; simp [hTrue, hCancel]

theorem active_iff_triggered_and_uncancelled (rules : List Rule) (prof : TraditionProfile)
    (s : EphemerisSnapshot) (r : Rule) :
    (evalRule rules prof s r).status = .active ↔
      (r.predicate prof s = true ∧ (activeCancellersOf rules prof s r.id).isEmpty = true) := by
  unfold evalRule; dsimp only
  cases h1 : r.predicate prof s <;> cases h2 : (activeCancellersOf rules prof s r.id).isEmpty <;> simp

theorem evalRuleSet_length (rules : List Rule) (prof : TraditionProfile)
    (s : EphemerisSnapshot) :
    (evalRuleSet rules prof s).length = rules.length := by
  unfold evalRuleSet; exact List.length_map _

end Jyotish
