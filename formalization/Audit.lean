import Hirsch13
import Lean.Util.CollectAxioms

#print Hirsch13.Hirsch13Counterexample
#check Hirsch13.seed_prismatoid_width_six
#check Hirsch13.geometricFacetEquiv
#check Hirsch13.Lift.prismatoid_lift_one_step
#check Hirsch13.Lift.exists_prismatoid13_width14
#check Hirsch13.Polar.exists_polar_graph
#check Hirsch13.exists_hirsch13_counterexample_with_diameter
#check Hirsch13.exists_hirsch13_diameter_lower_bound
#check Hirsch13.exists_hirsch13_hirsch_violation

#print axioms Hirsch13.seed_prismatoid_width_six
#print axioms Hirsch13.Lift.prismatoid_lift_one_step
#print axioms Hirsch13.Polar.exists_polar_graph
#print axioms Hirsch13.exists_hirsch13_counterexample
#print axioms Hirsch13.exists_hirsch13_hirsch_violation

open Lean Elab Command in
elab "#audit_project_axioms" : command => do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in (← getEnv).constants.toList do
    if (`Hirsch13).isPrefixOf name then
      if let .thmInfo _ := info then
        let deps ← Lean.collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unapproved axiom {dep} in {name}"
        count := count + 1
  if count == 0 then throwError "No Hirsch13 theorems were audited"
  logInfo m!"PASS: transitive axiom whitelist for {count} Hirsch13 theorems"

#audit_project_axioms
