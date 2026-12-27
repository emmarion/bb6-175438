(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c1_to_z09_cross e17_to_f74_low e184_to_e227_upper e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes
 e252_to_e391_range e26_to_e485_digits e30_to_e40_chk e313_to_e593_input e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e481_to_e597_fixed
 e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e505_to_e537_single e516_credit_to_credit e516_to_e715_compare e522_to_e566_weight
 e522_to_e567_amount e534_to_e575_words e537_to_e575_mod e554_to_e596_variation e554_to_e698_cut e83_to_e89_tokj e92_to_e509_factor.
From L3 Require lin3e516_checkwin.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e554_aged.
Import lin3e40_l3 lin3e514_deficit lin3e522_exact lin3e503_direct lin3e554_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e530_ledger.inputAt.
Definition upperPass ka u j :=
 let v:=upperValue ka u j in
 upperBand ka v /\ upper_land (upstairs ka) (Z.to_N v) /\
 merge_test (upstairs ka) (D03K ka) v.
End lin3e554_aged.

Module lin3e555_price.
Import lin3e530_ledger lin3e27_geo lin3e39_inst lin3e302_test lin3e549_gate lin3e304_many lin3e549_normal lin3e550_gain lin3e40_l3 lin3e41_fin
 lin3e523_paid lin3e554_guard lin3e554_aged lin3e554_actual lin3e555_age lin3e555_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma level_threshold ka :
 vL lam3 (kap3K ka) (M3K ka+1)=threshold ka 1.
Proof. rewrite lam3_T,kap3K_T. reflexivity. Qed.
End lin3e555_price.

Module lin3e596_marker.
Import lin3k_phi lin3e39_inst lin3e35_kap lin3e38_lvl lin3e223_place lin3e83_law lin3e20_zone lin3e40_l3 lin3e514_deficit lin3e522_exact
 lin3e503_direct lin3e15_inst lin3e554_guard lin3e511_scale lin3e522_tests lin3e554_aged lin3e510_size lin3e516_credit lin3e522_turn lin3e522_width
 lin3e508_dist lin3e35_hcr lin3e481_width lin3e516_checkwin lin3e511_price lin3e516_unit lin3e92_crossz lin3e9_inv lin3e555_age lin3e40_reg
 lin3e516_merge lin3s7_blk lin3e555_credit lin3e40_lvg lin3e596_variation lin3e596_digit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Theorem marker_amount ka d j : (2<=d /\ j<=d)%nat -> (6<=ka)%nat -> (creditWidth d<=ka)%nat ->
 let h:=ageLength ka d j in
 exists x:N, 15*Z.of_N x=ageSmall d j+p4 ka*ageHigh d j /\
 4*Z.of_N x+20<p4 h /\ (x mod 1024=768)%N /\ okW (lowW x h).
Proof.
 intros J K D h. set (t:=creditWidth d). set (r:=ageWidth d j).
 assert (T:(20<=t<=ka)%nat) by (unfold t,creditWidth in *;lia).
 destruct (stretched_shape d j) as [[a E] [b F]]. replace (spanT d) with (2+t)%nat in F by (unfold t,creditWidth,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia). rewrite quad_plus in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=2560+6400*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=ageSmall d j+p4 ka*ageHigh d j).
 { unfold ageSmall,ageHigh,x. rewrite E. ring_simplify. lia. }
 destruct (stretched_bound d j) as [B U]. fold r in U.
 assert (V:6400<=ageSmall d j /\ 32*ageSmall d j<=p4 r /\ 32000<=ageHigh d j /\ 32*ageHigh d j<=p4 r).
 { assert (G:2097152<=p4 r).
   { eapply Z.le_trans;[|apply (quad_le 11 r ltac:(unfold r,ageWidth,reach_width,widthR;lia))].
     apply Z.lt_le_incl;reflexivity. }
   unfold ageSmall,ageHigh. lia. }
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,ageLength,r;lia).
   clear - A H V M. nia.
 - apply (third_credit _ t ka r (ageSmall d j));try lia.
   + unfold r,ageWidth,reach_width,widthR,t,creditWidth,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr. lia.
   + exact (credit_room d j J).
   + exists (87*b*p4 2+p4 (ka-t)*ageHigh d j).
     rewrite X,A. unfold ageSmall. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). ring.
   + intros [v N]. unfold ageSmall in N. rewrite E in N. ring_simplify in N. lia.
   + exists (ageHigh d j). rewrite X. exact A.
Qed.
Theorem marker_ready ka t j :
 (j<=2+2*t)%nat -> (6<=ka)%nat -> (34+16*t<=ka)%nat ->
 let d:=(2+2*t)%nat in let h:=ageLength ka d j in
 LvG (ucz3 lin3k_phi.pA) (upstairs ka) h (ageValue ka t j mod mZ h)
   lam3 (kap3K ka) (lo3K ka) (M3K ka) false h (D03K ka).
Proof.
 intros R K T d h. assert (J:(2<=d /\ j<=d)%nat) by (unfold d;lia).
 assert (D:(creditWidth d<=ka)%nat) by (unfold creditWidth,d;lia).
 unfold creditWidth in D. set (P:=upstairs ka).
 assert (U:(5<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold h,ageLength,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+6) h ltac:(unfold h,ageLength,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 6) with 4096 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (marker_amount ka d j J K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (regular_residue_at ka t j h x K ltac:(lia) A).
 refine (lvg_PL (ucz3 lin3k_phi.pA) ka 2 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   lam3 (kap3K ka) false h ltac:(lia) lam3_ge ClsOb_cz3 uD_cz3 _ _).
 - change (PL ka 2) with P. apply (third_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 1024 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (upstairs_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 2) with P. change (12*Z.of_nat P+16) with (D03K ka).
   unfold P. rewrite (upstairs_debit ka h x X). exact (third_merge P h h x ltac:(lia) ltac:(lia) G B F O).
Qed.
Theorem marker_at_age ka t j :
 (6<=ka)%nat -> (j<=2+2*t)%nat ->
 let v:=ageValue ka t j in upperBand ka v ->
 upper_land (upstairs ka) (Z.to_N v) /\ merge_test (upstairs ka) (D03K ka) v.
Proof.
 intros K J v B.
 assert (H:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (le_dec ka (33+16*t)) as [A|A].
 - exact (upper_tests _ (ka+7) (c3h ka) lam3 (kap3K ka) _ _ _ v H
     (lvg3_K ka ltac:(lia)) B (proj2 (regular_class_iff ka t j K) A)).
 - set (h:=ageLength ka (2+2*t) j).
   exact (upper_tests _ h (v mod mZ h) lam3 (kap3K ka) _ _ _ v H
     (marker_ready ka t j J K ltac:(lia)) B eq_refl).
Qed.
Theorem marker_iff ka u j :
 (6<=ka)%nat -> (j<=u/2)%nat ->
 (upperPass ka u j <-> upperBand ka (upperValue ka u j)).
Proof.
 intros K J. split;[intros [B _];exact B|].
 unfold upperPass. pose proof (Nat.Div0.mul_div_le u 2). rewrite age_at by lia.
 intro B. split;[exact B|exact (marker_at_age ka (u-j) j K ltac:(lia) B)].
Qed.
Theorem marker_class ka u j :
 (6<=ka)%nat -> (j<=u)%nat ->
 (upperValue ka u j mod mZ (ka+7)=c3h ka <-> (ka<=33+16*(u-j))%nat).
Proof. intros K J. rewrite age_at by exact J. apply regular_class_iff,K. Qed.
End lin3e596_marker.
