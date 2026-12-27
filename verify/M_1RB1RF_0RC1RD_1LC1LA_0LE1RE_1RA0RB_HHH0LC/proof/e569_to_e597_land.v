(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e221_to_e613_wide e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e26_to_e485_digits e272_to_e501_sheet e30_to_e40_chk e313_to_e593_input
 e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e437_to_e566_core e481_to_e597_fixed e491_to_e706_join e499_to_e512_hit
 e522_to_e566_weight e522_to_e567_amount e534_to_e575_words e537_to_e575_mod e547_to_h17_limit e549_to_i12_two e565_to_exv_law e575_gate_to_gate
 e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e569_position.
Import lin3e530_ledger lin3e39_inst lin3e550_first lin3e41_fin lin3e566_law lin3e537_cross lin3e567_age lin3e567_order lin3e567_exact lin3e565_tail
 lin3e568_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT
 kapT.
Local Transparent lin3e257_exit.exitR.
Definition thirdList k h :=
 ledger (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2).
End lin3e569_position.

Module lin3e575_ages.
Import lin3e229_hit lin3e271_full lin3e550_first lin3e20_zone lin3e38_lvl lin3e514_deficit lin3e40_w4 lin3e567_class lin3e567_age lin3e565_tail
 lin3e568_cut lin3e562_fields lin3e570_row lin3e570_slots lin3e570_block lin3e566_law lin3e573_land lin3e569_position lin3e574_hit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT train_cost lin3e288_reserve.save
 lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition highPrice k := rowPrice (highD k) (thirdValue k 0).
End lin3e575_ages.

Module lin3e575_land.
Import lin3e42_fast lin3e273_local lin3e550_first lin3e41_fin lin3e273_merge lin3e568_cut lin3e570_slots lin3e566_law lin3e573_land lin3e574_hit
 lin3e575_gate lin3e575_fit lin3e575_ages lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save
 lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition highFee k := feeAt (highD k) (thirdValue k 0).
End lin3e575_land.

Module lin3e597_fund.
Import lin3e530_ledger lin3e39_inst lin3e550_first lin3e537_cross lin3e41_fin lin3e437_six lin3e554_source lin3e565_seed lin3e566_weight lin3e566_core
 lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_age lin3e569_scan lin3e569_position lin3e597_order lin3e597_cut lin3e597_mass lin3e570_row
 lin3e572_step lin3e597_permit lin3e597_stream.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill
 lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT kapT.
Lemma at_regular k x h j :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=thirdMarker k h j.
Proof. intros K X H. unfold passAt. rewrite <-(iter_regular k x h K X H). reflexivity. Qed.
Lemma prior_regular k x y h j :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<y -> j<=h/2 ->
 loneAdmission (d4K k 0 0 0) (thirdMarker k h j).
Proof.
 intros K X (B & L & F) H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (proj1 (priced_regular k x h K X ltac:(lia)) (proj2 (F h ltac:(lia)) H)) as U.
 apply (admt_regular k x h j K X ltac:(lia) ltac:(lia)).
 split;[exact (lower_regular k x h j K X ltac:(lia) ltac:(lia))|].
 exact (Z.le_trans _ _ _ (order_regular k x h j h (h/2) K X ltac:(lia) ltac:(lia) ltac:(lia) (le_n _) J) U).
Qed.
Lemma previous_regular k x y h j :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<=y -> j<h/2 ->
 (lo4K k<=passAt (lamT 2) (kapT k 2) (thirdValue k 0) (h-1) j<=M4K k)%Z.
Proof.
 intros K X Y H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (Nat.div_mod (h-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-1) 2 ltac:(lia)).
 pose proof (proj1 (proj2 Y)).
 rewrite (at_regular k x (h-1) j K X ltac:(lia)).
 exact (proj1 (lone_range _ _ (prior_regular k x y (h-1) j K X Y ltac:(lia) ltac:(lia)))).
Qed.
Theorem scan_regular k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<y ->
 fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as L.
 rewrite (iter_regular k x h K X ltac:(lia)). unfold thirdList.
 apply scan_ledger;[exact third_growth|pose proof (Nat.Div0.mul_div_le h 2);lia| |].
 - intros j J. exact (previous_regular k x y h j K X Y ltac:(lia) J).
 - intros j J. rewrite (at_regular k x h j K X ltac:(lia)).
   exact (prior_regular k x y h j K X Y H J).
Qed.
Theorem scan_iff_regular k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<thirdLength x ->
 (fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h) <-> h<y).
Proof.
 intros K X Y H. split;[|exact (scan_regular k x y h K X Y)].
 intros [B _]. apply (proj1 (proj2 (proj2 Y) h H)).
 apply (proj2 (priced_regular k x h K X H)).
 rewrite (iter_regular k x h K X H) in B. rewrite <-(at_regular k x h (h/2) K X H).
 exact (scan_final (d4K k 0 0 0) (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2)
   third_growth ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia) B).
Qed.
Lemma start_regular k x :
 6<=k -> firstPrice k x -> nextBase (secondD k) (initialUpper k)=thirdValue k 0.
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x K X))).
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:0<thirdLength x) by lia.
 rewrite <-(formula_regular k x 0 K X J),real_send.
 exact (eq_sym (start_payment _ _ (ready_regular k x 0 K X J))).
Qed.
Theorem fund_regular k x y u :
 6<=k -> firstPrice k x -> thirdLimit k x y -> u<thirdLength x ->
 (rowFund (d4K k 0 0 0) (thirdValue k 0) u <-> u<y).
Proof.
 intros K X Y U. pose proof (scan_iff_regular k x y u K X Y U) as H.
 rewrite (iter_regular k x u K X U) in H. exact H.
Qed.
End lin3e597_fund.

Module lin3e597_frozen.
Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e511_price lin3e514_deficit lin3e229_hit
 lin3e531_accept Znumtheory lin3e567_class lin3e567_size lin3e575_prices lin3e575_fit lin3e510_spans lin3e575_scale lin3e575_gate lin3e597_res
 lin3e597_fixed lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched hitY lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K
 lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
Theorem regular_frozen k a b j x :
 (6<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a)%nat ->
 let Y:=hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J Y X.
 destruct (le_dec 60 k) as [T|T];[exact (frozen_history k a b j x T J X)|].
 set (h:=(k+15-1)%nat). exists h.
 pose proof (lK_Z k ltac:(lia)) as B. rewrite <-p4_eq in B.
 pose proof (scale_bound k ltac:(lia)) as I.
 pose proof (upper_level k ltac:(lia)) as P.
 pose proof (quad_pos k) as Q.
 assert (Space:(4<=h /\ 2*S h<=P0K k /\ 2*h+h+2<=size4 k /\ S h<=Pnx (upstairs k))%nat).
 { unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia. }
 destruct Space as (L & U & V & _).
 assert (G:8*Z.of_nat (size4 k)+7<=p4 h).
 { unfold h. replace (k+15-1)%nat with (k+14)%nat by lia.
   rewrite quad_plus. change (p4 14) with 268435456. unfold size4,upstairs,Pnx. lia. }
 set (y:=(128219+320000*lK k)%N).
 assert (E:15*Z.of_N y=323285+p4 k*1600000).
 { unfold y. rewrite N2Z.inj_add,N2Z.inj_mul. lia. }
 assert (A:4*Z.of_nat (size4 k)+7<=Z.of_N y) by (unfold size4,upstairs,Pnx;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (k+15)%nat by (unfold h;lia). rewrite quad_plus. change (p4 15) with 1073741824. lia. }
 assert (Z0:exists z,crossing4 (2+2*a) b j=0+z*mZ h).
 { set (d:=(2+2*a)%nat) in *.
   destruct (proj2 (crossing_shape d b j)) as [v W].
   replace (localSpan d) with ((k+15)+(localSpan d-(k+15)))%nat in W by (unfold localSpan;lia).
   rewrite quad_plus in W. exists (v*p4 (localSpan d-(k+15))).
   unfold mZ. replace (S h) with (k+15)%nat by (unfold h;lia). rewrite <-p4_eq,W. ring. }
 pose proof (mod_price _ _ _ X (cross_regular k a b j x h 0 _ ltac:(lia) U Z0 E) ltac:(lia)) as R.
 clear T.
 destruct (regular_frozen_words k y K E M) as (W & S0 & T & F & C).
 rewrite R.
 refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3e597_frozen.

Module lin3e597_land.
Import lin3e93_sweep lin3e229_hit lin3e271_full lin3e42_fast lin3e20_zone lin3e38_lvl lin3e273_local lin3e550_first lin3e41_fin lin3e514_deficit
 lin3e273_merge lin3e562_fields lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_class lin3e570_slots lin3e570_block lin3e573_land lin3e574_hit
 lin3e575_gate lin3e575_fit lin3e575_land lin3e575_ages lin3e597_order lin3e597_cut lin3e597_fund lin3e597_frozen.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue
 lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt train_cost lin3e288_reserve.save lin3e252_amount.budget4
 lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma regular_age4 k x h :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 highPrice k h=diagonalAge k (3+2*(h-h/2)) (1+2*(h-h/2)) (h/2).
Proof.
 intros K X H. rewrite <-(age_regular k x h (h/2) ltac:(lia) X H ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia)).
 rewrite <-(at_regular k x h _ ltac:(lia) X H). reflexivity.
Qed.
Lemma regular_shared4 k x h :
 6<=k -> firstPrice k x -> h+3<thirdLength x -> h mod 4=1 ->
 exists a b j,(8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a) /\
 highPrice k (S h)=diagonalAge k a b j /\
 highPrice k (S (S h))=diagonalAge k (a+2) (b+2) j.
Proof.
 intros K X H J. destruct (slot_offsets h J) as (E & F & _).
 rewrite (regular_age4 k x (S h) K X ltac:(lia)),(regular_age4 k x (S (S h)) K X ltac:(lia)).
 rewrite <-F,E. set (j:=S h/2).
 exists (3+2*(S h-j)),(1+2*(S h-j)),j.
 pose proof (Nat.Div0.mul_div_le (S h) 2) as B. fold j in B.
 split;[lia|]. split;[reflexivity|].
 replace (3+2*(S (S h)-j)) with (3+2*(S h-j)+2) by lia.
 replace (1+2*(S (S h)-j)) with (1+2*(S h-j)+2) by lia. reflexivity.
Qed.
Lemma regular_closed4 k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y ->
 highHit k h=hitY (Pnx (upstairs k)) (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as Range.
 assert (A:forall u,u<y -> (0<=highPrice k u)%Z).
 { intros u J. exact (proj1 (price_bounds _ _ _ (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) J))). }
 unfold highHit,hitAt,feeAt. fold (highPrice k). rewrite (train_price (highD k) _ _ (lvg4_K k ltac:(lia))
   (A (S h) ltac:(lia)) (A (S (S h)) ltac:(lia))).
 exact (hit_closed _ (highPrice k (S h)) (highPrice k (S (S h))) (highPrice k (h+3)) (regPL k 3 ltac:(lia))).
Qed.
Lemma regular_bounds4 k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y ->
 (0<=highHit k h /\ 4*highHit k h<=p4 (size4 k))%Z.
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as Range.
 exact (row_hit (highD k) (thirdValue k 0) h (regA_PL k 3 ltac:(lia))
   (proj2 (band_regular k x ltac:(lia) X)) (fun u U=>proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) ltac:(lia))).
Qed.
Theorem regular_frozen4 k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y -> h mod 4=1 ->
 acceptsFrozen (size4 k) (highHit k h).
Proof.
 intros K X Y H U. pose proof (proj1 (proj2 Y)) as L.
 pose proof (proj1 (regular_bounds4 k x y h K X Y H)) as G.
 rewrite (regular_closed4 k x y h K X Y H) in G |- *.
 destruct (regular_shared4 k x h K X ltac:(lia) U) as (a & b & j & J & A & B).
 rewrite A,B in G |- *. exact (regular_frozen k a b j (highPrice k (h+3)) K J G).
Qed.
Theorem regular_landing4 k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h+3<y -> h mod 4=1 ->
 exists w, lin3e273_local.landing (d4K k w w 0) (highPrice k (h+3)) (highFee k h).
Proof.
 intros K X Y H U.
 destruct (regular_bounds4 k x y h K X Y H) as [A B].
 destruct (regular_frozen4 k x y h K X Y H U) as [w W].
 exists w. split;[exact A|]. split.
 - change (2*highHit k h<=5*4^Z.of_nat (size4 k))%Z. rewrite p4_eq in B. lia.
 - unfold gate. apply Bool.orb_true_iff. right. exact W.
Qed.
End lin3e597_land.
