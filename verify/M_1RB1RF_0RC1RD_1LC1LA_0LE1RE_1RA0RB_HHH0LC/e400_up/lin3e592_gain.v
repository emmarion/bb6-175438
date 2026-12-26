From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e302_slope lin3e508_dist lin3e584_row lin3e538_size lin3e591_transfer lin3e591_orbit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT p4.
From L3 Require Import lin3e592_square.
Lemma gain_factored l :
 gainDown l=(l*muL l)^3*(1+4*l)*(1+l*muL l).
Proof. unfold gainDown,slope,lamNext. ring. Qed.
Lemma product_range a b m n : 1<=a<=m -> 1<=b<=n -> 1<=a*b<=m*n.
Proof. intros A B. split;[nia|apply Z.mul_le_mono_nonneg;lia]. Qed.
Lemma gain_size l b : 2<=l -> 4*l<=b -> 1<=gainDown l<=b^11.
Proof.
 intros L B. rewrite gain_factored.
 assert (M:1<=l*muL l<=b^2) by (unfold muL;nia).
 replace (b^11) with (((b^2)^3*b^2)*b^3) by ring.
 apply product_range.
 - apply product_range;[|nia].
   split;[enough (0<(l*muL l)^3) by lia;apply Z.pow_pos_nonneg;lia|apply Z.pow_le_mono_l;lia].
 - assert (b*b<=b*b*(b-1)) by nia. nia.
Qed.
Theorem square_down i :
 1<=gainDown (lamT i)<=p4 (11*squareAt i).
Proof. rewrite quad_times. exact (gain_size _ _ (lamT_ge i) (square_scale i)). Qed.
Definition area z := squareAt (S (rowIndex z)).
Lemma area_step z : area (S z)=(4*area z)%nat.
Proof. exact (square_step (S (rowIndex z))). Qed.
Lemma range_product a b m n : 1<=a<=p4 m -> 1<=b<=p4 n ->
 1<=a*b<=p4 (m+n).
Proof. rewrite quad_plus. apply product_range. Qed.
Theorem square_adjustment z :
 1<=adjustment z<=p4 (4*area z).
Proof.
 induction z as [|z IH].
 - destruct (scale_bound4 8 1) as [L U].
   assert (W:1<=scaled4 8 1<=p4 (width4 8 1)) by lia.
   pose proof (range_product _ _ _ (width4 8 1) (square_down 2) W) as [A B].
   split;[exact A|]. refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
   apply Nat.leb_le. vm_compute. reflexivity.
 - destruct (range_product _ _ _ _ (square_down (S (rowIndex z))) IH) as [A B].
   split;[exact A|]. refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
   rewrite area_step. unfold area. lia.
Qed.
