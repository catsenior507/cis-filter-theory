import CIS

/-! 全量公理检查：所有主定理都只能依赖 propext / Classical.choice / Quot.sound。 -/

-- 基础 / 滤子
#print axioms CIS.largeFilter_neBot
#print axioms CIS.nhds_le_largeFilter
-- 强族（积分版）
#print axioms CIS.StrongFamily.theta_inter_eq
#print axioms CIS.StrongFamily.fip_iff
#print axioms CIS.StrongFamily.core_empty
#print axioms CIS.StrongFamily.generate_not_principal
-- 测度版
#print axioms CIS.MassFamily.ofMass_theta_nonempty
#print axioms CIS.MassFamily.map_filter_le
#print axioms CIS.MassFamily.theta_iInter_nonempty
-- 三角形
#print axioms CIS.bary_add
#print axioms CIS.bary_mem_Icc
#print axioms CIS.bary_map_le_nhds
#print axioms CIS.nhds_le_bary_map
#print axioms CIS.diracFamily_rich
-- 正性障碍
#print axioms CIS.bary_nonneg
-- 解析延拓
#print axioms CIS.analytic_rigid
#print axioms CIS.agreeFamily_subsingleton
#print axioms CIS.riemannZeta_neg_one
#print axioms CIS.completedZeta₀_is_mellin
#print axioms CIS.completedZeta_pole_subtraction
#print axioms CIS.completedZeta_reflection
#print axioms CIS.riemannZeta_eq_mellin_form
#print axioms CIS.ScaleFamily.continuation_unique
#print axioms CIS.ScaleFamily.continuation_unique_analytic
#print axioms CIS.scaleFamily_nonempty
#print axioms CIS.reflection_of_pointwise
#print axioms CIS.ScaleFamily.ofPointwise
#print axioms CIS.scaleFamilyPow
-- 符号质量
#print axioms CIS.charge_bary_neg
#print axioms CIS.charge_supported_neg
#print axioms CIS.cbary_add
#print axioms CIS.Charge.map_mass
#print axioms CIS.SignedMassFamily.theta_mono
#print axioms CIS.SignedMassFamily.theta_iInter_nonempty
