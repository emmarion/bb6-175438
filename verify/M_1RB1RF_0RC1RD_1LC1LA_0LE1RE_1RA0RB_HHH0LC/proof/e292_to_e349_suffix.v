(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require Helper.
From L3 Require Import b2_to_e25_far2 e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e210_to_e221_start e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e227_to_e610_mature e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_h81_walk e246_to_i25_sizes e249_end_to_fall e250_to_e406_cover e252_to_e391_range e264_to_e297_weight e267_to_e581_range e272_to_e317_one
 e274_to_e318_result e275_to_e348_fourth e289_to_f80_f31_ten e291_to_e348_row e292_account_to_send e292_to_e624_price e293_to_e347_tail
 e307_to_xi2_seed e30_to_e40_chk e315_to_e406_one e322_to_e345_three e38_to_e579_speed e39_to_w08_pow e74_to_e196_spill m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e292_five.
Import lin3e292_room lin3e251_deposit lin3e20_zone lin3e246_five lin3e251_size lin3e245_fire.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma sizes_five : separation (S (Pnx (front4 5))) scale256.
Proof.
 pose proof size256. pose proof child_size5. unfold fourthSize in H0.
 unfold front4. unfold Pnx at 1. unfold separation. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e221_start.count5 scale256 front4.
End lin3e292_five.

Module lin3e296_five.
Import lin3e259_index lin3e224_class lin3e290_middle lin3e228_loop lin3e255_depth lin3e243_range String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma room_contact : headroom 8 64 16 100.
Proof. unfold headroom,markerAt. vm_compute. lia. Qed.
Lemma full_window : window 5 625 154 (15+100).
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma fits_seven depth : 7<=depth -> 3<=depth /\ 15<turns depth.
Proof.
 intro H. split;[lia|]. unfold turns.
 change (2^4<=2^(depth-3)). apply Nat.pow_le_mono_r;lia.
Qed.
Local Opaque lin3e251_deposit.front4 lin3e254_affine.shift4 lin3e137_cnt.cntA lin3e254_series.series4 lin3e227_relay.balanceAt.
End lin3e296_five.

Module lin3e349_prepare.
Import String lin3e221_loop lin3b2_rle lin3e249_room lin3e259_block lin3e263_scheme lin3e264_layout lin3e221_start lin3e263_age lin3e257_budget
 lin3m2_ahalf lin3e287_level lin3e295_lift lin3e272_lift lin3e254_affine lin3e254_loop lin3e251_size lin3e274_five lin3e275_five lin3e292_five
 lin3e289_clock lin3e288_higher lin3e296_stack lin3e296_guard lin3e296_ready lin3e296_five lin3e328_opening lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e251_deposit.front4 shift4 lin3e254_series.series4 lin3e227_relay.balanceAt summit lin3e264_step.compactInv lin3e289_level.cost
 lin3e289_level.output lin3e137_cnt.cntA lin3e283_live.DatedInv full4 scale256 lin3e268_profile.higher.
Definition Horizon R r v g xs a c :=
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length xs=8 /\ (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z /\
 Stack4 1 count5 320 625 154 38 bottom5 R r 32 17 xs a v 3 2 (full4 5 v g) c.
Definition feed64 := summit 2 (table_at 5 3 12 13 3 14 15 0)
 (established 8 1 1) 64 (currentR 5 8 64) 15.
Theorem prepare R r v g xs a c :
 Horizon R r v g xs a c ->
 let top:=brief (full4 5 v g) in
 feed64=shift4 5 2 v /\
 ready_at 1 1 true bottom5 R 3 12 13 3 14 15 0 8 1 64 top c 100 15 scale256.
Proof.
 intros (Tail & Len & Bound & H) top.
 assert (T:dated created 3 top).
 { split;[change (0<3);lia|]. split;reflexivity. }
 assert (M:extraCount 1 64=1) by (vm_compute;reflexivity).
 destruct (ready_stack 1 count5 bottom5 R r 32 17 xs a v 3 2 (full4 5 v g) c 3 3 14 15 0 8 64 1
   ltac:(clear;lia) ltac:(clear;lia) M eq_refl eq_refl Len (proj1 (full_shape _ _ _)) T H) as [Entry Eq].
 destruct (fourth_tests 5 scale256 v g 0 ltac:(clear;lia) (proj1 H) (conj enough_scale last_separation5)
   (proj1 Bound) (proj2 Bound) lifts_at_five) as [Pay Test].
 split;[exact Eq|].
 unfold ready_at. cbv zeta. rewrite no_top_visit.
 split;[exact M|]. split;[reflexivity|]. split;[exact (proj2 (proj2 sync_examples))|].
 split;[intros i I0;exact (three_rows_five i ltac:(lia))|].
 split;[clear;lia|]. split;[clear;lia|]. split;[clear;lia|].
 split;[exact full_window|]. split;[exact (Nat.le_trans 768 1024 count5 ltac:(clear;lia) room1024)|].
 split;[exact room_contact|]. split;[exact I|].
 change (summit 2 (table_at (level 1) 3 12 13 3 14 15 0)
   (established 8 1 1) 64 (currentR (level 1) 8 64) 15=shift4 5 2 v) in Eq.
 rewrite Eq.
 split;[exact Pay|]. split;[exact Test|]. split;[exact sizes_five|].
 exact (conj Entry Tail).
Qed.
End lin3e349_prepare.

Module lin3e348_five.
Import lin3e20_zone lin3e259_block lin3e283_live lin3e312_dates lin3e288_higher lin3e251_size String lin3e319_cut lin3e38_lvl lin3e221_start
 lin3e341_stored lin3e290_sizes lin3e346_dated lin3e347_join lin3e348_row lin3e348_offer lin3e297_offer lin3e288_group lin3e292_five lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma end_points n : 0<=n ->
 256*4^n=2^(2*n+8) /\ 512*4^n=2^(2*n+9).
Proof.
 intro H. replace (4^n) with (2^(2*n)) by (rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite !Z.pow_add_r by lia. split;ring.
Qed.
Local Opaque Z.pow.
Theorem settles_five u : settles (PL 5 3) scale256 u -> price121 u.
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712) by (vm_compute;reflexivity).
 pose proof size256 as Size.
 assert (E:Z.of_nat (scale256+S (Pnx (PL 5 3)))=7007444) by (unfold Pnx;lia).
 unfold settles. cbv zeta. rewrite p4_eq,E.
 destruct (end_points 7007444 ltac:(lia)) as [X Y]. rewrite X,Y. exact (fun H=>H).
Qed.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA currentR DatedInv lin3e298_table.terminal_input new_offer.
Lemma offer80 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp80 80 top c ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 loaded high5 top -> paid_window high5 scale256 top ->
 price121 (new_offer high5 (feed5 stamp80 80) top).
Proof.
 intros T S0 L W.
 destruct (read_high l Rt top c stamp80 80 64 (entry_count 1 1 0) eq_refl eq_refl T S0)
   as (D & K & F & u & <- & I0 & R & A).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 apply settles_five.
 exact (row_offer high5 _ u _ _ _ _ D K Reg Gates (proj1 high_res)
  (regPL 5 4 ltac:(clear;lia)) I0 R eq_refl A eq_refl F L sizes_five W).
Qed.
End lin3e348_five.

Module lin3e349_answer.
Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e257_gate lin3e257_budget lin3e289_level lin3e268_profile lin3e254_loop lin3e251_size String
 lin3e38_lvl lin3e341_stored lin3e348_amount lin3e292_five lin3e274_five lin3e275_five lin3e349_prepare lin3e348_fourth lin3e254_series
 lin3e272_bounds lin3e274_fields lin3e254_affine lin3e296_guard lin3e294_result lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition result64 v g :=
 let z:=output 5 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15 in
 lin3e294_result.finish high5 feed64 z scale256.
Local Opaque lin3e257_exit.exitR fourth_out lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma high_exit v :
 series4 5 v 3 -> outR high5 (shift4 5 2 v) 1=fourth_out 5 v.
Proof.
 intro S0. unfold outR,high5. cbn [higher d4K dlam dkap].
 exact (proj2 (proj2 (proj2 (proj2 (fourth_bounds 5 v S0))))).
Qed.
Local Opaque lin3e292_send.amount lin3e292_send.choice shift4 lin3e271_full.train_cost lin3e274_gap.savedGap lin3e230_cost.thirdGap scale256.
Lemma response v g :
 series4 5 v 3 -> (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z ->
 feed64=shift4 5 2 v -> (Z.of_nat g mod 4=0)%Z ->
 fst (result64 v g)=false /\
 window4 scale256 (S (Pnx (PL 5 3))) (snd (result64 v g)-2)%N.
Proof.
 intros S0 [L U] E M.
 pose proof (fourth_window 5 scale256 v g ltac:(clear;lia) S0 sizes_five
    (conj enough_scale last_separation5) L U M) as W.
 pose proof (high_exit v S0) as X.
 unfold result64. cbv zeta. rewrite no_top_visit,E,fourth_fields.
 cbn [lin3e294_result.finish fst snd].
 rewrite X. exact W.
Qed.
End lin3e349_answer.

Module lin3e349_suffix.
Import lin3b2_rle lin3e20_zone lin3e221_loop lin3e259_block lin3e283_live lin3e283_request lin3e287_level lin3e284_period lin3e288_profile
 lin3e251_size String lin3e319_cut lin3e38_lvl lin3e328_opening lin3e221_start lin3e341_stored lin3e290_sizes lin3e298_table lin3e346_dated
 lin3e281_clear lin3e347_word lin3e348_row lin3e348_amount lin3e297_offer lin3e288_group lin3e348_five lin3e347_join lin3e293_walk lin3e292_choose
 lin3e349_answer lin3e336_front lin3e344_word lin3e299_loose lin3e306_gap.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque terminal_input lin3e268_profile.higher table_at currentR lin3e137_cnt.cntA DatedInv lin3e290_peak.fits_at new_offer price121.
Lemma offer_step R v mid :
 DatedInv 1 count5 bottom5 R stack5 8 stamp80 80 v mid ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 loaded high5 v -> paid_window high5 scale256 v ->
 let D:=table_at (level 1) 3 12 13 3 14 15 0 in
 let z:=delayed 8 1 1 1 in let t:=16*1+cycle_length 1 in
 price121 (new_offer (D (S 1)) (terminal_input (S 1) D z t (currentR (level 1) 8 t)) v).
Proof.
 intros H F L W. cbv zeta. pose proof (offer80 bottom5 R v mid H F L W) as M.
 unfold feed5,D5,standard,stamp80,high5 in M.
 unfold table_at at 1. cbn [profile]. exact M.
Qed.
Lemma solve_suffix o u R :
 short_gap outer5 u -> afterWord o (sizeAt o (S outer5) scale256)=den R 0inf ->
 o=false -> price121 u ->
 rest_classes last_one (runsZ outer5 [loose outer5 u] R).
Proof.
 intros Gap W -> E. destruct sizes121 as (H & L & A & B).
 exact (close_tail _ scale256 _ _ H L (exact121 u Gap E) W A B).
Qed.
Lemma response_fields v g z :
 window4 scale256 (S (Pnx (PL 5 3))) (snd (result64 v g)-2)%N ->
 paid_window high5 scale256 (empty_top z (snd (result64 v g))).
Proof. exact (fun H=>H). Qed.
End lin3e349_suffix.
