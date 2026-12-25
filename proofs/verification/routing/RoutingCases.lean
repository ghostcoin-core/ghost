import RoutingRows

namespace Ghost.Routing

theorem observedSkips :
    kinds.length = 32 ∧ skipRows.length = 9 ∧
    skipRows.map (fun r => kinds.map (fun e => skip e r.layers)) =
      skipRows.map SkipCase.results := by decide

theorem observedClocks :
    clockRows.length = 42 ∧
    clockRows.map (fun r => admission r.time) = clockRows.map ClockCase.decision := by decide

theorem observedRoutes :
    routeRows.length = 36 ∧ routeRows.map replay = routeRows.map RouteCase.observed := by decide

end Ghost.Routing

#print axioms Ghost.Routing.observedSkips
#print axioms Ghost.Routing.observedClocks
#print axioms Ghost.Routing.observedRoutes
