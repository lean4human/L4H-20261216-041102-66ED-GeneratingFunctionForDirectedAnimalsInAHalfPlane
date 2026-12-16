import Target
import StripExactSeries

open PowerSeries

theorem wishpool_solution : wishpool_target_prop := by
  have quintic : (1 + X * fourSeries)^2 = 1 + X + X * (1 + X * fourSeries)^5 :=
    HalfPlaneStrip.full_P_quintic
  exact ⟨(HalfPlaneSeries.equations_equivalent fourSeries).mpr quintic, quintic⟩
