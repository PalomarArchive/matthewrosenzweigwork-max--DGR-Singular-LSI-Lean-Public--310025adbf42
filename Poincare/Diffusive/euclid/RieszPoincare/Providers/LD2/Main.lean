import RieszPoincare.Providers.LD2.Assembly
import RieszPoincare.Providers.LD2.Lsc

set_option autoImplicit false

/-!
# LD-2: current closure (E-62)

LD-2b (`ld2CylLsc`) is proved; LD-2 and the shared `Θ`-energy lemma are reduced to LD-2a.
-/

namespace RieszPoincare.Providers.LD2

/-- **LD-2** from LD-2a (LD-2b proved). -/
theorem bpProfileEnergy_of_empirical (hA : LD2EmpiricalStep) :
    RieszPoincare.Providers.BPLimit.BPProfileEnergyStep :=
  bpProfileEnergy_of_steps hA ld2CylLsc

/-- **Shared `Θ`-integrated `t`-energy lemma** from LD-2a (LD-2b proved). -/
theorem bpThetaEnergy_of_empirical (hA : LD2EmpiricalStep) : BPThetaEnergyStep :=
  bpThetaEnergy_of_steps hA ld2CylLsc

end RieszPoincare.Providers.LD2
