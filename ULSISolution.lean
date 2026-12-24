module

public import ULSIStatements
public import UniformLSI.Frozen.EntropyExtFormulaNonneg
public import UniformLSI.Frozen.GibbsLawCollisionValue
public import UniformLSI.Frozen.GibbsLawWellDefined
public import UniformLSI.Frozen.GradientFormClosableAndCore
public import UniformLSI.Frozen.HeatKernelFourierCoeff
public import UniformLSI.Frozen.HeatKernelSummable
public import UniformLSI.Frozen.KernelCharacterization
public import UniformLSI.Frozen.KernelIntegrandIntegrable
public import UniformLSI.Frozen.LabeledGradientCoverProj
public import UniformLSI.Frozen.SmoothMemSmoothGraph
public import UniformLSI.Frozen.UniformLabeledInequalities

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace PalomarUniformLSI

theorem entropyExt_formula_nonneg : entropyExt_formula_nonnegStatement := by exact @UniformLSI.entropyExt_formula_nonneg

theorem gibbsLaw_collision_value : gibbsLaw_collision_valueStatement := by exact @UniformLSI.gibbsLaw_collision_value

theorem gibbsLaw_wellDefined : gibbsLaw_wellDefinedStatement := by exact @UniformLSI.gibbsLaw_wellDefined

theorem gradientForm_closable_and_core : gradientForm_closable_and_coreStatement := by exact @UniformLSI.gradientForm_closable_and_core

theorem heatKernel_fourierCoeff : heatKernel_fourierCoeffStatement := by exact @UniformLSI.heatKernel_fourierCoeff

theorem heatKernel_summable : heatKernel_summableStatement := by exact @UniformLSI.heatKernel_summable

theorem kernel_characterization : kernel_characterizationStatement := by exact @UniformLSI.kernel_characterization

theorem kernel_integrand_integrable : kernel_integrand_integrableStatement := by exact @UniformLSI.kernel_integrand_integrable

theorem labeledGradient_coverProj : labeledGradient_coverProjStatement := by exact @UniformLSI.labeledGradient_coverProj

theorem smooth_mem_smoothGraph : smooth_mem_smoothGraphStatement := by exact @UniformLSI.smooth_mem_smoothGraph

theorem uniform_labeled_inequalities : uniform_labeled_inequalitiesStatement := by exact @UniformLSI.uniform_labeled_inequalities

end PalomarUniformLSI

end
