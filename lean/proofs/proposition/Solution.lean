import Target
import SpiderSolution

theorem wishpool_solution : wishpool_target_prop :=
  fun _ _ _ _ hT hU spider profiles => SpiderRecovery.exact_spider_recovery hT hU spider profiles
