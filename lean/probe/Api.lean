import Mathlib

/-! API 探测：只 #check，不写证明。存在的会打印签名，不存在的会报错。 -/

#check @Filter.generate
#check @Filter.generate_neBot_iff
#check @Filter.generate_le_iff
#check @Filter.mem_generate_iff
#check @Filter.IsBasis
#check @Filter.IsBasis.filter
#check @Filter.IsBasis.set
#check @nhds_basis_opens
#check @IsOpen.mem_nhds
#check @Filter.mem_nhds_iff
#check @Filter.NeBot
#check @Filter.neBot_iff
#check @Filter.generate_principal

#check @Cardinal.mk_univ
#check @Cardinal.mk_congr
#check @Cardinal.mk_eq_one_iff
#check @Cardinal.mk_singleton
#check @Cardinal.mk_le_mk_of_subset
#check @Cardinal.mk_le_mk_iff
#check @Cardinal.eq
#check @Cardinal.mk_Ioo_real
#check @Cardinal.mk_Icc_real
#check @Cardinal.mk_Ioi_real
#check @Cardinal.mk_Iio_real
#check @Cardinal.mk_interval
#check @Cardinal.mk_real
#check @Cardinal.mk_union_le
#check @Cardinal.mk_union_add_mk_inter
#check @Cardinal.add_eq_max
#check @Cardinal.mk_prod_eq_max
#check @Cardinal.mk_subtype_compl
#check @Cardinal.mk_compl_eq_mk_compl

#check @Equiv.Set.univ
#check @Real.exp_pos
#check @Real.log_exp
#check @Real.exp_log
#check @Set.Ioo_mem_nhds
#check @IsOpen.exists_Ioo_subset
#check @Set.Infinite.exists_notMem_finite
#check @Ordinal.mk

#check @Cardinal.mk_ne_zero_of_infinite
#check @Cardinal.mk_lt_of_lt
#check @Cardinal.lt_mk_iff
#check @Cardinal.mk_finset
#check @Finset.card
