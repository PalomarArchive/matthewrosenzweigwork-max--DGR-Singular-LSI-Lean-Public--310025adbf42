import RieszPoincare.Providers.PAnnular.ShearStep
import RieszPoincare.Providers.PAnnular.Limit

set_option autoImplicit false

/-!
# Lane (b) of `cor:Rperturb`'s fixed-scale exclusion, proved

`pAnnularRegularity : PFixedScale.PAnnularRegularityStmt`
(`cor:Rperturb#annular-macro-regularity`, source L3522–L3530), from the proved step Props
`pAnnularShear : PAnnularShearStep` and `pAnnularLimit : PAnnularLimitStep`.
-/

namespace RieszPoincare.Providers.PAnnular

/-- **`cor:Rperturb#annular-macro-regularity`** (lane (b)). -/
theorem pAnnularRegularity : RieszPoincare.Providers.PFixedScale.PAnnularRegularityStmt :=
  pAnnularRegularity_of_steps pAnnularShear pAnnularLimit

end RieszPoincare.Providers.PAnnular
