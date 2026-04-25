theory Vars_UTP_Example
  imports Vars_UTP
begin

unbundle UTP_Syntax

alphabet st =
  x :: int
  y :: int

alphabet_scene_space st

thm Vars_st_ext_def

lemma set_Vars_st: "set (Vars :: st scene list) = {\<lbrakk>x\<rbrakk>\<^sub>\<sim>, \<lbrakk>y\<rbrakk>\<^sub>\<sim>}"
  by (simp add: Vars_st_ext_def alpha_scene_space_def alpha_scene_space'_def)

lemma neg_x [simp]: "- \<lbrakk>x :: int \<Longrightarrow> st\<rbrakk>\<^sub>\<sim> = \<lbrakk>y\<rbrakk>\<^sub>\<sim>"
  by (metis Diff_insert_absorb basis_lens.lens_in_basis basis_then_var indep_eff_implies_not_equiv scene_minus2
      scene_space_lemmas(2) set_Vars_st singletonD ss_clat.weak_sup_of_singleton st.indeps(2) var_lens.lens_in_scene_space
      vwb_lens_def x_basis_lens x_vwb_lens y_basis_lens y_vwb_lens)

lemma neg_y [simp]: "- \<lbrakk>y :: int \<Longrightarrow> st\<rbrakk>\<^sub>\<sim> = \<lbrakk>x\<rbrakk>\<^sub>\<sim>"
  by (metis neg_x uminus_scene_twice)

lemma "FV_progs((x := x + 1) :: st hrel) = {}"
  apply (simp add: FV_progs_def set_Vars_st assigns_r_def)
  apply auto
   apply (simp_all add: expr_defs scene_equiv_get_eq)
  done

lemma "FV_progs((x := y + 1) :: st hrel) = {\<lbrakk>y\<rbrakk>\<^sub>\<sim>}"
  apply (simp add: FV_progs_def set_Vars_st assigns_r_def)
  apply auto
   apply (simp_all add: expr_defs scene_equiv_get_eq)
  by (metis Scenes_extra.scene_lens_indep_neq lens_indep_get lens_indep_vwb_iff st.indeps(1) vwb_lens.put_eq y_vwb_lens)

lemma "BV_progs(II :: st hrel) = {}"
  by (auto simp add: BV_progs_def set_Vars_st pred)

lemma "BV_progs((x := x + 1) :: st hrel) = {\<lbrakk>x\<rbrakk>\<^sub>\<sim>}"
  apply (simp add: FV_progs_def set_Vars_st assigns_r_def)
  apply auto
   apply (simp add: expr_defs scene_equiv_get_eq)
  apply (metis insertE lens_indep_scene scene_equiv_refl scene_put_preserved_iff set_Vars_st singleton_iff st.indeps(2)
      vwb_impl_idem_scene x_vwb_lens y_vwb_lens)
  apply (simp add: expr_defs scene_equiv_get_eq)
  done

lemma "BV_progs((x := x + 1 ;; y := y - 1) :: st hrel) = {\<lbrakk>x\<rbrakk>\<^sub>\<sim>,\<lbrakk>y\<rbrakk>\<^sub>\<sim>}"
  by (auto simp add: BV_progs_def set_Vars_st pred expr_defs Scenes.scene_equiv_get_eq)


lemma "coincidence_eff_prog_prop ((x := x + 1) :: st hrel) {}"
  apply (simp add: coincidence_eff_prog_prop_def set_Vars_st)
  apply (auto simp add: pred expr_defs scene_equiv_get_eq)
proof -
  {
  fix V s1 s2
  assume a1: "V \<subseteq> {\<lbrakk>x\<rbrakk>\<^sub>\<sim>, \<lbrakk>y\<rbrakk>\<^sub>\<sim>}" and a2:"s1 \<approx>\<^sub>S s2 on \<Union>\<^sub>S V"
  have  "put\<^bsub>x\<^esub> s1 (get\<^bsub>x\<^esub> s1 + 1) \<approx>\<^sub>S put\<^bsub>x\<^esub> s2 (get\<^bsub>x\<^esub> s2 + 1) on \<Union>\<^sub>S V"
  proof (cases "\<lbrakk>x\<rbrakk>\<^sub>\<sim> \<in> V")
    case True
    have "s1 \<approx>\<^sub>S s2 on \<lbrakk>x\<rbrakk>\<^sub>\<sim>"
      using a2
      by (smt (verit) True a1 basis_lens.lens_in_basis empty_subsetI insert_subset
          scene_union_equiv set_Vars_scene_space subset_eq x_basis_lens y_basis_lens)
    then have "(get\<^bsub>x\<^esub> s1 + 1) = (get\<^bsub>x\<^esub> s2 + 1)"
      by (simp add: Scenes_extra.scene_equiv_get_eq)
    then have l1:"put\<^bsub>x\<^esub> s1 (get\<^bsub>x\<^esub> s1 + 1) \<approx>\<^sub>S put\<^bsub>x\<^esub> s2 (get\<^bsub>x\<^esub> s2 + 1) on \<lbrakk>x\<rbrakk>\<^sub>\<sim>"
      by (metis Scenes_extra.scene_equiv_get_eq vwb_lens_def wb_lens.axioms(1) weak_lens.put_get
          x_vwb_lens)
    thus ?thesis
    proof (cases "\<lbrakk>y\<rbrakk>\<^sub>\<sim> \<in> V")
      case True
      have "s1 \<approx>\<^sub>S s2 on \<lbrakk>y\<rbrakk>\<^sub>\<sim>"
        by (metis (mono_tags, lifting) True a1 a2 basis_lens.lens_in_basis empty_subsetI
            insert_subset scene_union_equiv set_Vars_scene_space subset_trans x_basis_lens
            y_basis_lens)
      then have "put\<^bsub>x\<^esub> s1 (get\<^bsub>x\<^esub> s1 + 1) \<approx>\<^sub>S put\<^bsub>x\<^esub> s2 (get\<^bsub>x\<^esub> s2 + 1) on \<lbrakk>y\<rbrakk>\<^sub>\<sim>"
        by (simp add: Scenes_extra.scene_equiv_get_eq)
      then show ?thesis
        using l1
        by (smt (verit) a1 basis_lens.lens_in_basis empty_subsetI insert_iff scene_union_equiv
            set_Vars_scene_space ss_clat.sup_of_singleton subset_eq x_basis_lens
            y_basis_lens)
    next
      case False
      then show ?thesis
        by (smt (verit) Diff_insert0 True a1 basis_lens.lens_in_basis diff_shunt_var insert_Diff
            insert_commute l1 set_Vars_scene_space ss_clat.sup_of_singleton subset_eq
            x_basis_lens) 
    qed
  next
    case False
    then show ?thesis
      by (smt (verit) Sup_scene_bot a1 a2 basis_lens.lens_in_basis in_mono insertCI scene_comm
          scene_equiv_bot scene_space_put_preserved set_Vars_scene_space ss_clat.sup_of_singleton
          subset_insert subset_singletonD x_basis_lens x_vwb_lens y_basis_lens)
  qed
}
  then show "\<And>V s1 s2.
       V \<subseteq> {\<lbrakk>x\<rbrakk>\<^sub>\<sim>, \<lbrakk>y\<rbrakk>\<^sub>\<sim>} \<Longrightarrow>
       s1 \<approx>\<^sub>S s2 on \<Union>\<^sub>S V \<Longrightarrow>
       put\<^bsub>x\<^esub> s1 (get\<^bsub>x\<^esub> s1 + 1) \<approx>\<^sub>S put\<^bsub>x\<^esub> s2 (get\<^bsub>x\<^esub> s2 + 1) on \<Union>\<^sub>S V" by auto
qed

lemma "bound_eff_prop ((x := x + 1) :: st hrel) (-\<lbrakk>x\<rbrakk>\<^sub>\<sim>)"
  apply(simp add: bound_eff_prop_def)
  apply (auto simp add: pred expr_defs scene_equiv_get_eq)
done

end