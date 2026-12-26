(* lin3xy1_near (stage lin3xy1): THE CHILD'S KID_two_near IS EMPTY FROM LEVEL 8 ON: row two's date is at least 5 below its deadline.
   over_dead : at its deadline M = rM k 0 row two is over its ceiling already with marker 0 (the root is over its limit at rootDate k; lin3exv_edge.root_linked / four_between, the way up; lin3xw9_root.root_safe is the way down).
   five_back : a value at marker 0 of date M is at most the price at date M-5, whose (M-5)/2 markers are worth a factor over 2 each, as soon as M >= 1605 (l = lamT 1 < 2^149).
   two_far   : rU k 0 + 5 <= rM k 0, every k >= 8.   two_near_gone : KID_two_near k -> False.   No level, no step bound. *)
From L3 Require lin3xu0_row lin3xw7_link lin3xw7_top lin3xw3_top lin3xw9_root lin3xw9_top lin3xw1_cover lin3e546_gate lin3e27_geo lin3e83_law lin3exv_edge lin3exv_law lin3exv_rows lin3w11_rows lin3w11_mass lin3w13_rootg lin3h68_root
  lin3e547_product lin3e671_law lin3e548_cut lin3e668_law lin3e259_index lin3e570_row lin3e573_order lin3e41_tow lin3e38_lvl lin3e20_zone lin3e39_inst lin3e223_place lin3e555_order lin3e257_measured lin3e504_hist lin3e38_k2.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rM := lin3xu0_row.rM.
Local Notation rU := lin3xu0_row.rU.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation increase := lin3e547_product.increase.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation lamT := lin3e39_inst.lamT.

Theorem root_over k t : (7<=k)%nat -> (3<=t)%nat -> (rootDate k<=4*t-1)%nat -> dM (rD k 0)<valueAt (rD k 0) (rR k 0) (t-3) 0.
Proof.
 intros K T H. pose proof (lin3exv_edge.root_linked k (rD k 0) (rR k 0) t K (lin3xu0_row.row_is k 0 K ltac:(lia)) T) as Lk.
 destruct (lin3exv_edge.four_between k 0 _ _ K Lk) as [F _].
 pose proof (lin3xu0_row.row_money k 0 K) as M1. rewrite (lin3xu0_row.row_size k 0 K ltac:(lia)) in M1.
 change (lin3e38_lvl.PL k (S (S 0))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k 1)) in M1. unfold lin3e20_zone.Pnx in M1.
 pose proof (lin3xv6_kind.tops (lin3e38_lvl.PL k 1) ltac:(exact (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))))) as Tp.
 set (U:=lin3e38_lvl.PL k 1) in *. set (X:=4^Z.of_nat U) in *.
 replace (4^Z.of_nat (4*U+8)) with (65536*X^4) in M1
   by (unfold X;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia;replace (Z.of_nat 4*Z.of_nat U) with (Z.of_nat U*4) by lia;rewrite Z.pow_mul_r by lia;change (4^Z.of_nat 8) with 65536;ring).
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big 0))) as Mb.
 set (x:=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (4*t-1) (2*t)) in *.
 set (x':=valueAt (rD k 0) (rR k 0) (t-3) 0) in *. set (m:=lin3exv_law.mm (lamT 0)) in *. set (y:=dM (rD k 0)) in *.
 assert (X1:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 assert (G:X<=8*x).
 { destruct (Z_le_gt_dec X (8*x)) as [G|G];[exact G|exfalso].
   destruct (lin3e671_law.root_date k K) as (_ & N). apply N. apply (lin3xw9_root.limit_down k _ (4*t-1) K H). apply lin3e547_product.full_limit.
   pose proof (lin3exv_rows.root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)) as E. fold x in E.
   assert (I:increase (4*t-1)=gainAt (lamT 0) (4*t-1) (2*t)).
   { unfold lin3e547_product.increase,lin3e259_index.markerAt. cbv zeta. rewrite Nat.sub_diag,Nat.add_0_l.
     replace ((4*t-1+1)/2)%nat with (2*t)%nat by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);lia). reflexivity. }
   rewrite I,<-E. rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form. change (lin3e39_inst.kapT k 0) with (lin3e38_k2.kap2K k).
   change (lamT 0-1) with 68317413375. change (lin3e223_place.upperP k) with U. fold X.
   pose proof (Z.mod_pos_bound (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D2. pose proof (Z.div_mod (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D3.
   assert (x<=(X-(12*Z.of_nat U+16))/4) by lia. lia. }
 clearbody x x' m y X. clear H Lk Tp.
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 assert (C:(m-2)*(262144*X^3)*X<=(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_le_mono_nonneg_l;[nia|lia]).
 destruct (Z_lt_le_dec y x') as [L|L];[exact L|exfalso].
 assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by nia. nia.
Qed.
Theorem over_dead k : (8<=k)%nat -> dM (rD k 0)<valueAt (rD k 0) (rR k 0) (rM k 0) 0.
Proof.
 intro K. pose proof (proj1 (lin3xw9_top.top_safe k K)) as Dl. pose proof (lin3xw3_top.Lk_three (k-5) ltac:(lia)) as L3.
 change (rM k 0) with (S ((rootDate k-12)/4))%nat in *. set (c:=((rootDate k-12)/4)%nat) in *.
 replace (S c) with (c+4-3)%nat by lia. apply root_over;[lia|lia|].
 unfold c. pose proof (Nat.div_mod_eq (rootDate k-12) 4). pose proof (Nat.mod_upper_bound (rootDate k-12) 4 ltac:(lia)). lia.
Qed.
Lemma gain_five l M : 2<=l<2^149 -> (1605<=M)%nat -> gainAt l M 0<=gainAt l (M-5) ((M-5)/2).
Proof.
 intros (L & Lu) HM. set (j:=((M-5)/2)%nat). assert (J:(800<=j)%nat) by (unfold j;apply Nat.div_le_lower_bound;lia).
 assert (J2:(j<=M-5)%nat) by (unfold j;apply Nat.Div0.div_le_upper_bound;lia).
 unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (5+Z.of_nat j+Z.of_nat (M-5-j)) by lia. rewrite !Z.pow_add_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 assert (A:l^5<=2^Z.of_nat j).
 { apply (Z.le_trans _ ((2^149)^5));[apply Z.pow_le_mono_l;lia|]. rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 apply (Z.le_trans _ (2^Z.of_nat j*l^Z.of_nat j));[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact A]|].
 rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. lia.
Qed.
Lemma lam_one : 2<=lamT 1<2^149.
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.
Theorem five_back k M : (7<=k)%nat -> (1605<=M)%nat -> valueAt (rD k 0) (rR k 0) M 0<=rowPrice (rD k 0) (rR k 0) (M-5).
Proof.
 intros K HM. change (rowPrice (rD k 0) (rR k 0) (M-5)) with (valueAt (rD k 0) (rR k 0) (M-5) ((M-5)/2)).
 pose proof (lin3xu0_row.row_is k 0 K ltac:(lia)) as R.
 pose proof (lin3exv_rows.row_mass_at k 0 _ _ M 0 R ltac:(lia)) as E1.
 pose proof (lin3exv_rows.row_mass_at k 0 _ _ (M-5) ((M-5)/2) R ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E2.
 pose proof (gain_five (lamT 1) M lam_one HM) as G. pose proof (lin3w11_mass.massR_pos k 0 ltac:(lia)) as W. pose proof lam_one as L.
 revert E1 E2 G W L. generalize (lamT 1) (lin3w11_mass.massR k 0) (lin3e39_inst.kapT k 1) (gainAt (lamT 1) M 0) (gainAt (lamT 1) (M-5) ((M-5)/2)) (valueAt (rD k 0) (rR k 0) M 0) (valueAt (rD k 0) (rR k 0) (M-5) ((M-5)/2)).
 intros l w kp g g' v v' E1 E2 G W (L & _). assert (g*w<=g'*w) by (apply Z.mul_le_mono_nonneg_r;lia). destruct (Z_le_gt_dec v v') as [Q|Q];[exact Q|exfalso]. assert ((l-1)*(v'+1)<=(l-1)*v) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem two_far k : (8<=k)%nat -> (rU k 0+5<=rM k 0)%nat.
Proof.
 intro K. pose proof (proj1 (lin3xw9_top.top_safe k K)) as Dl. pose proof (lin3xw3_top.Lk_three (k-5) ltac:(lia)) as L3.
 pose proof (over_dead k K) as O. pose proof (five_back k (rM k 0) ltac:(lia) ltac:(lia)) as Fb.
 rewrite (lin3xu0_row.date_is k 0 ltac:(lia)). pose proof (lin3xw3_top.limit_most (rD k 0) (rR k 0) (rM k 0) (rM k 0-5) (Z.lt_le_trans _ _ _ O Fb)). lia.
Qed.
Theorem two_near_gone k : (8<=k)%nat -> lin3xw1_cover.KID_two_near k -> False.
Proof. intros K H. unfold lin3xw1_cover.KID_two_near in H. pose proof (two_far k K). lia. Qed.
