(* lin3ya2_fasta (written by work/lin3ya2/mkfast.py): names for level files: C_by : (the form of the checker C with its row loops in base-two logarithms) = true -> C = true.  The two forms are EQUAL for all arguments. *)
From L3 Require lin3xk0_kid lin3xk4_wide lin3xm2_reg lin3xm8_reg lin3xm9_wide lin3xn0_reg lin3xp0_reg lin3xp1_reg lin3xp7_reg lin3xq3_reg lin3xt5_all lin3ya2_all.
Definition xk4_wide_priceLine_by : ltac:(first [exact (forall a b,lin3xt5_all.priceLineN a b=true -> lin3xk4_wide.priceLine a b=true) | exact (forall a b c,lin3xt5_all.priceLineN a b c=true -> lin3xk4_wide.priceLine a b c=true) | exact (forall a b c d,lin3xt5_all.priceLineN a b c d=true -> lin3xk4_wide.priceLine a b c d=true)]).
Proof. intros *. rewrite lin3xt5_all.priceLineN_eq. exact (fun H=>H). Qed.
Definition xm9_wide_twoLine_by : ltac:(first [exact (forall a b,lin3xt5_all.twoLineN a b=true -> lin3xm9_wide.twoLine a b=true) | exact (forall a b c,lin3xt5_all.twoLineN a b c=true -> lin3xm9_wide.twoLine a b c=true) | exact (forall a b c d,lin3xt5_all.twoLineN a b c d=true -> lin3xm9_wide.twoLine a b c d=true)]).
Proof. intros *. rewrite lin3xt5_all.twoLineN_eq. exact (fun H=>H). Qed.
Definition xk0_kid_allC_by : ltac:(first [exact (forall a b,lin3ya2_all.allCN a b=true -> lin3xk0_kid.allC a b=true) | exact (forall a b c,lin3ya2_all.allCN a b c=true -> lin3xk0_kid.allC a b c=true) | exact (forall a b c d,lin3ya2_all.allCN a b c d=true -> lin3xk0_kid.allC a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allC_eq. exact (fun H=>H). Qed.
Definition xm2_reg_allR3_by : ltac:(first [exact (forall a b,lin3ya2_all.allR3N a b=true -> lin3xm2_reg.allR3 a b=true) | exact (forall a b c,lin3ya2_all.allR3N a b c=true -> lin3xm2_reg.allR3 a b c=true) | exact (forall a b c d,lin3ya2_all.allR3N a b c d=true -> lin3xm2_reg.allR3 a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allR3_eq. exact (fun H=>H). Qed.
Definition xm8_reg_allTL_by : ltac:(first [exact (forall a b,lin3ya2_all.allTLN a b=true -> lin3xm8_reg.allTL a b=true) | exact (forall a b c,lin3ya2_all.allTLN a b c=true -> lin3xm8_reg.allTL a b c=true) | exact (forall a b c d,lin3ya2_all.allTLN a b c d=true -> lin3xm8_reg.allTL a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allTL_eq. exact (fun H=>H). Qed.
Definition xn0_reg_allR4_by : ltac:(first [exact (forall a b,lin3ya2_all.allR4N a b=true -> lin3xn0_reg.allR4 a b=true) | exact (forall a b c,lin3ya2_all.allR4N a b c=true -> lin3xn0_reg.allR4 a b c=true) | exact (forall a b c d,lin3ya2_all.allR4N a b c d=true -> lin3xn0_reg.allR4 a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allR4_eq. exact (fun H=>H). Qed.
Definition xp0_reg_allR6_by : ltac:(first [exact (forall a b,lin3ya2_all.allR6N a b=true -> lin3xp0_reg.allR6 a b=true) | exact (forall a b c,lin3ya2_all.allR6N a b c=true -> lin3xp0_reg.allR6 a b c=true) | exact (forall a b c d,lin3ya2_all.allR6N a b c d=true -> lin3xp0_reg.allR6 a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allR6_eq. exact (fun H=>H). Qed.
Definition xp1_reg_allO1_by : ltac:(first [exact (forall a b,lin3ya2_all.allO1N a b=true -> lin3xp1_reg.allO1 a b=true) | exact (forall a b c,lin3ya2_all.allO1N a b c=true -> lin3xp1_reg.allO1 a b c=true) | exact (forall a b c d,lin3ya2_all.allO1N a b c d=true -> lin3xp1_reg.allO1 a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allO1_eq. exact (fun H=>H). Qed.
Definition xp7_reg_allR6_by : ltac:(first [exact (forall a b,lin3ya2_all.allG6N a b=true -> lin3xp7_reg.allR6 a b=true) | exact (forall a b c,lin3ya2_all.allG6N a b c=true -> lin3xp7_reg.allR6 a b c=true) | exact (forall a b c d,lin3ya2_all.allG6N a b c d=true -> lin3xp7_reg.allR6 a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allG6_eq. exact (fun H=>H). Qed.
Definition xq3_reg_allR7_by : ltac:(first [exact (forall a b,lin3ya2_all.allR7N a b=true -> lin3xq3_reg.allR7 a b=true) | exact (forall a b c,lin3ya2_all.allR7N a b c=true -> lin3xq3_reg.allR7 a b c=true) | exact (forall a b c d,lin3ya2_all.allR7N a b c d=true -> lin3xq3_reg.allR7 a b c d=true)]).
Proof. intros *. rewrite lin3ya2_all.allR7_eq. exact (fun H=>H). Qed.
