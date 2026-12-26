(* lin3xz2_num (stage lin3xz2): THE ROW ABOVE A ROW THAT ENDS OVER ITS CEILING AT A DATE 0 mod 4 IS OVER ITS TOLL AT ITS DEADLINE.
   three_marks : four markers multiply a value at marker 0 by at least 81 (lin3exv_rows.row_mass_at, muL l = 4l-3 >= 3l).
   up_base     : rU k j < rM k j, rU k j = 0 mod 4 -> 4^P' <= 3 x the value at marker 0 of row j+1 at rM k (j+1) (lin3exv_dates.extra_row, lin3exv_edge.four_between).
   up_pays     : so row j+1 is over its toll there (81/3 > 11).   three_free : row three (j = 1) is then not tied at all, k >= 9.
   tie_pays    : so a TIED row j+1 pays.  Any row (pinch, fold, child: the rows of lin3xu0_row); no level cap. *)
From L3 Require lin3xu0_row lin3xw7_link lin3xv6_kind lin3xw3_low lin3x04_spent lin3e38_lvl lin3e20_zone lin3e39_inst lin3exv_edge lin3exv_law lin3exv_rows lin3exv_dates lin3w11_mass lin3w11_rows lin3e565_tail
  lin3e570_row lin3e573_order lin3e41_tow lin3e27_geo lin3e227_upper lin3e555_order lin3e42_fast lin3xv6_kind lin3h78_sharp lin3xw3_top lin3xw9_top.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rM := lin3xu0_row.rM.
Local Notation rU := lin3xu0_row.rU.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation dP := lin3e41_tow.dP.
Local Opaque lin3e227_upper.tollL.
Lemma gain_marks l M : 3<=l -> (4<=M)%nat -> 81*gainAt l M 0<=gainAt l M 4.
Proof.
 intros L HM. unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (4+Z.of_nat (M-4)) by lia. rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 change (Z.of_nat 4) with 4. replace (81*l^4) with ((3*l)^4) by ring. apply Z.pow_le_mono_l. lia.
Qed.
Theorem three_marks k j M : (7<=k)%nat -> (j+4<=k)%nat -> (4<=M)%nat -> 81*valueAt (rD k j) (rR k j) M 0<=valueAt (rD k j) (rR k j) M 4.
Proof.
 intros K J HM. pose proof (lin3xu0_row.row_is k j K J) as R.
 pose proof (lin3exv_rows.row_mass_at k j _ _ M 0 R ltac:(lia)) as E1. pose proof (lin3exv_rows.row_mass_at k j _ _ M 4 R HM) as E2.
 pose proof (lin3w11_mass.massR_pos k j ltac:(lia)) as W. pose proof (lin3w11_mass.lam_big (S j)) as L. pose proof (proj1 (lin3exv_rows.kap_small k (S j) K)) as Kp.
 assert (L3:3<=lamT (S j)) by lia. pose proof (gain_marks (lamT (S j)) M L3 HM) as G. clear L R.
 revert E1 E2 G W L3 Kp. generalize (lamT (S j)) (lin3w11_mass.massR k j) (lin3e39_inst.kapT k (S j)) (valueAt (rD k j) (rR k j) M 0) (valueAt (rD k j) (rR k j) M 4).
 intros l w kp v v'. generalize (gainAt l M 0) (gainAt l M 4). intros g g' E1 E2 G W L Kp.
 assert (A:81*(g*w)<=g'*w) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia). rewrite <-E1,<-E2 in A.
 apply (Z.mul_le_mono_pos_l _ _ (l-1));lia.
Qed.
Theorem up_base k j : (7<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat ->
 4^Z.of_nat (dP (rD k (S j)))<=3*valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) 0.
Proof.
 intros K J M4 Lt. pose proof (lin3xw3_low.date_floor k (k-7) j ltac:(lia) ltac:(lia)) as F49.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K (lin3xu0_row.row_is k j K ltac:(lia)) (lin3xu0_row.row_is k (S j) K J) M4 ltac:(lia)) as Lk.
 change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk. destruct (lin3exv_edge.four_between k (S j) _ _ K Lk) as [F _].
 pose proof (lin3xv6_kind.past_ceiling k j K ltac:(lia) Lt) as G. unfold lin3xv6_kind.top,lin3xv6_kind.price in G. rewrite (lin3xu0_row.row_size k j K ltac:(lia)) in G.
 rewrite (lin3xu0_row.row_size k (S j) K J). change (lin3e38_lvl.PL k (S (S (S j)))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k (S (S j)))).
 assert (E4:4^Z.of_nat (lin3e20_zone.Pnx (lin3e38_lvl.PL k (S (S j))))=65536*(4^Z.of_nat (lin3e38_lvl.PL k (S (S j))))^4) by exact (lin3h78_sharp.pow_next (lin3e38_lvl.PL k (S (S j)))).
 rewrite E4. destruct (lin3xw7_link.scales k j K J) as (_ & _ & _ & _ & _ & X1).
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big (S j)))) as Mb.
 set (m:=lin3exv_law.mm (lamT (S j))) in *.
 set (v0:=valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) 0) in *. set (x:=rowPrice (rD k j) (rR k j) (rU k j)) in *.
 set (X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j)))) in *. change (2^41) with 2199023255552 in Mb. clearbody m v0 x X. clear Lk E4.
 assert (C:(m-2)*(262144*X^3)*X<=(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_le_mono_nonneg_l;[nia|lia]).
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 replace (X^4) with (X^3*X) by ring. set (Y:=X^3*X) in *. assert (D:X<=Y) by (unfold Y;nia).
 replace ((m-2)*(262144*X^3)*X) with ((m-2)*(262144*Y)) in C by (unfold Y;ring).
 replace ((m-2)*(262144*X^3)*(8*x)) with (8*((m-2)*(262144*X^3)*x)) in C by ring.
 assert (B:(m-2)*(32768*Y)<=m*(v0+65*X)) by lia. clear C F.
 destruct (Z_lt_le_dec v0 (22000*Y)) as [N|N];[exfalso|lia].
 assert (B2:m*(v0+65*X)<=m*(22065*Y)) by (apply Z.mul_le_mono_nonneg_l;lia). nia.
Qed.
Theorem up_pays k j : (7<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat ->
 tollL (dP (rD k (S j)))<=rowPrice (rD k (S j)) (rR k (S j)) (rM k (S j)).
Proof.
 intros K J M4 Lt. pose proof (lin3xw3_low.date_floor k (k-7) j ltac:(lia) ltac:(lia)) as F49.
 assert (M8:(8<=rM k (S j))%nat) by (cbn [lin3xu0_row.rM];unfold lin3e565_tail.thirdLength;apply (Nat.div_le_lower_bound (rU k j-9) 4 8);lia).
 pose proof (up_base k j K J M4 Lt) as B. pose proof (three_marks k (S j) (rM k (S j)) K J ltac:(lia)) as V.
 assert (V2:valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) 4<=rowPrice (rD k (S j)) (rR k (S j)) (rM k (S j))).
 { change (rowPrice (rD k (S j)) (rR k (S j)) (rM k (S j))) with (valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) (rM k (S j)/2)).
   assert (4<=rM k (S j)/2)%nat by (apply Nat.div_le_lower_bound;lia).
   apply lin3e573_order.mark_order;[exact (proj1 (lin3xu0_row.row_is k (S j) K J))|exact (lin3xw7_link.cap_nn k (S j) K J)|first [lia|apply Nat.Div0.div_le_upper_bound;lia]..]. }
 pose proof (lin3x04_spent.toll_eleven _ (lin3xu0_row.row_reg k (S j) K J)) as T.
 assert (X0:0<4^Z.of_nat (dP (rD k (S j)))) by (apply Z.pow_pos_nonneg;lia). lia.
Qed.
(* row three is never tied above a row two that ends at a date 0 mod 4: its deadline is above 800, its unit of growth only 2^300 *)
Lemma lam_two : 3<=lamT 2<2^600. Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.
Lemma gain_back l M : 3<=l<2^600 -> (800<=M)%nat -> gainAt l M 0<=gainAt l (M-1) ((M-1)/2).
Proof.
 intros (L & Lu) HM. set (j:=((M-1)/2)%nat). assert (J:(399<=j)%nat) by (unfold j;apply Nat.div_le_lower_bound;lia).
 assert (J2:(j<=M-1)%nat) by (unfold j;apply Nat.Div0.div_le_upper_bound;lia).
 unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (1+Z.of_nat j+Z.of_nat (M-1-j)) by lia. rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 assert (A:l<=3^Z.of_nat j) by (apply (Z.le_trans _ (3^399));[apply (Z.le_trans _ (2^600));[lia|vm_compute;discriminate]|apply Z.pow_le_mono_r;lia]).
 apply (Z.le_trans _ (3^Z.of_nat j*l^Z.of_nat j));[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact A]|].
 rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. lia.
Qed.
Theorem three_free k : (9<=k)%nat -> (rU k 0 mod 4=0)%nat -> (rU k 0<rM k 0)%nat -> (rU k 1<rM k 1)%nat.
Proof.
 intros K M4 Lt. pose proof (lin3xw3_top.untied_big k 0 ltac:(lia) (lin3xw9_top.natlow k ltac:(lia)) (lin3xw9_top.nat_up k K) ltac:(lia) Lt) as Big.
 assert (HM:(800<=rM k 1)%nat) by (change (rM k 1) with ((rU k 0-9)/4)%nat;apply (Nat.div_le_lower_bound (rU k 0-9) 4 800);lia).
 pose proof (up_base k 0 ltac:(lia) ltac:(lia) M4 Lt) as B. pose proof (lin3xu0_row.row_is k 1 ltac:(lia) ltac:(lia)) as R.
 pose proof (lin3exv_rows.row_mass_at k 1 _ _ (rM k 1) 0 R ltac:(lia)) as E1.
 pose proof (lin3exv_rows.row_mass_at k 1 _ _ (rM k 1-1) ((rM k 1-1)/2) R ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E2.
 pose proof (gain_back (lamT 2) (rM k 1) lam_two HM) as G. pose proof (lin3w11_mass.massR_pos k 1 ltac:(lia)) as W. pose proof lam_two as L.
 pose proof (lin3xu0_row.row_money k 1 ltac:(lia)) as My.
 assert (P:valueAt (rD k 1) (rR k 1) (rM k 1) 0<=rowPrice (rD k 1) (rR k 1) (rM k 1-1)).
 { change (rowPrice (rD k 1) (rR k 1) (rM k 1-1)) with (valueAt (rD k 1) (rR k 1) (rM k 1-1) ((rM k 1-1)/2)). clear B R My.
   revert E1 E2 G W L. generalize (lamT 2) (lin3w11_mass.massR k 1) (lin3e39_inst.kapT k 2) (gainAt (lamT 2) (rM k 1) 0) (gainAt (lamT 2) (rM k 1-1) ((rM k 1-1)/2)) (valueAt (rD k 1) (rR k 1) (rM k 1) 0) (valueAt (rD k 1) (rR k 1) (rM k 1-1) ((rM k 1-1)/2)).
   intros l w kp g g' v v' E1 E2 G W (L & _). assert (H:g*w<=g'*w) by (apply Z.mul_le_mono_nonneg_r;lia). rewrite <-E1,<-E2 in H. apply (Z.mul_le_mono_pos_l _ _ (l-1));lia. }
 assert (X0:0<4^Z.of_nat (dP (rD k 1))) by (apply Z.pow_pos_nonneg;lia).
 rewrite (lin3xu0_row.date_is k 1 ltac:(lia)). pose proof (lin3xw3_top.limit_most (rD k 1) (rR k 1) (rM k 1) (rM k 1-1) ltac:(lia)). lia.
Qed.
Theorem tie_pays k j : (7<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat -> rU k (S j)=rM k (S j) ->
 tollL (dP (rD k (S j)))<=rowPrice (rD k (S j)) (rR k (S j)) (rU k (S j)).
Proof. intros K J M4 Lt E. rewrite E. exact (up_pays k j K J M4 Lt). Qed.
