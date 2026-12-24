module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace MeasureTheory.Measure

/-- Compatibility for the old map-probability API. In Mathlib 4.35, the same property is an instance. -/
theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (_hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := inferInstance

end MeasureTheory.Measure
