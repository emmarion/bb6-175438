(* 41 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e222_to_e364_carry
 e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_h81_walk e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e264_to_e297_weight
 e267_to_e581_range e272_to_e317_one e272_to_h69_last e275_to_e348_fourth e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e289_to_f80_f31_ten
 e292_to_e624_price e293_to_e294_edge e293_to_e347_tail e304_to_e309_five e305_to_e312_root e307_to_xi2_seed e309_factors_to_numbers e30_to_e40_chk
 e313_entry_to_entry e313_to_e593_input e315_to_e316_place e318_to_e675_turn e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e40_to_e108_tow
 e74_to_e196_spill e83_to_e89_tokj m1_to_m2_reent.
From L3 Require lin3e295_cost lin3e312_cycle.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e274_fields.
Import lin3e39_inst lin3e34_tr lin3e230_cost lin3e42_fast lin3e213_train lin3e274_return lin3e40_w4 lin3e251_deposit lin3e271_full lin3e274_gap
 lin3e272_bounds lin3e272_pass lin3e272_lift lin3e267_law lin3e254_series lin3e254_affine lin3e254_loop lin3e253_space lin3e41_fin lin3e257_gate
 lin3e257_budget lin3e273_local lin3e93_sweep.
Local Open Scope Z_scope.
Definition fourthD ka k := d4K ka (ka+9) (S (ka+9)) k.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL
 lin3e270_range.span.
Lemma fourth_fields ka v b :
 brief (full4 ka v b) =
 (1%nat,six4 ka,Some (train_cost (front4 ka) v (shift4 ka 1 v)),
    Some (savedGap (front4 ka) v b)).
Proof.
 unfold savedGap. rewrite <-nat_N_Z. reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL
 lin3e270_range.span.
Lemma fourth_cap ka v : series4 ka v 3 -> fourth_out ka v<=M4K ka.
Proof.
 intro S0. destruct (S0 0%nat ltac:(lia)) as ((_ & B & U) & _).
 assert (B0:0<=v) by (change (lo4K ka<=v) in B;unfold lo4K in B;lia).
 pose proof (proj2 (S0 3%nat ltac:(lia))) as V.
 unfold capS in V. cbn [length] in V. rewrite !Z.pow_0_r,!Z.mul_1_l in V.
 assert (L:4<=lamT 2) by (vm_compute;discriminate).
 exact (proj1 (proj2 (proj2 (three_steps (lamT 2) (kapT ka 2) (M4K ka) v
   (shift4 ka 1 v) (shift4 ka 2 v) (shift4 ka 3 v) L B0
   eq_refl eq_refl eq_refl U V)))).
Qed.
Local Opaque lin3e9_unit.KR lin3e229_hit.hitValue train_cost lin3e39_link.scG lin3e257_exit.exitR shift4 fourth_out lamT kapT.
Lemma paid_fourth ka e v b k :
 (3<=ka)%nat -> (front4 ka+front4 ka+7<=e)%nat -> p4 e<=3*Z.of_nat b ->
 series4 ka v 3 ->
 frozenLifts (contactWidth ka) (ka+9) k (target ka 1) ->
 payable (fourthD ka k) (shift4 ka 2 v) (brief (full4 ka v b)).
Proof.
 intros K L B H F.
 destruct (fourth_bounds ka v H) as (R & _ & _ & _ & E).
 destruct (fourth_pass ka v k K H F) as (A & U & W).
 rewrite fourth_fields. cbn [payable].
 set (d:=fourthD ka k).
 assert (EX:outR d (shift4 ka 2 v) 1=fourth_out ka v) by exact E. rewrite EX.
 split;[exact (fourth_cap ka v H)|].
 split.
 - refine (conj A (conj U _)). apply orb_true_iff. right. exact W.
 - split.
   + change (0<=thirdGap (front4 ka) (savedGap (front4 ka) v b)).
     pose proof (saved_fourth ka e v b K L B H). pose proof (four_pos e). lia.
   + assert (T:4*M4K ka<=4^Z.of_nat (front4 ka)).
     { rewrite front_eq. unfold M4K. lia. }
     exact (return_reserve (front4 ka) (M4K ka) (fourth_out ka v)
       (train_cost (front4 ka) v (shift4 ka 1 v)) (regA_PL ka 3 K)
       T (Z.le_trans _ _ _ (proj1 R) (proj2 R)) U).
Qed.
End lin3e274_fields.

Module lin3e295_entry.
Import lin3e277_rows lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age lin3e38_up lin3e137_cnt lin3e228_loop
 lin3e264_step lin3e273_local lin3e255_base lin3e263_rule lin3e41_fin lin3e38_k2 lin3e257_measured lin3e270_complete lin3e221_loop lin3e258_scale
 lin3e289_level lin3e289_lower lin3e284_period lin3e283_request lin3e288_table lin3e287_test lin3e294_gate lin3e263_period lin3e287_level
 lin3e257_jump lin3e295_lift lin3e295_tower lin3e295_cost.
Local Open Scope nat_scope.
Local Opaque buildAt payable lin3e227_relay.balanceAt last_counter timed cntA TInv.
Theorem entry_prices n irr l Rt v x u y a j w A b Q top c m look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let ds:=layout d f p b Q in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let z:=output ka v x u y a j w A b m 0 Q top i in let final:=currentR ka A (Q+i) in
 let h:=summit (S m) D mode Q r i in
 extraCount b Q=m -> Q+i+1=16*b+cycle_length m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) D ->
 2<=A -> window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A Q<=N -> compactInv n N l Rt d f p A b Q top c ->
 lower_sizes (S m) D mode Q r i -> payable (D (S m)) h z -> lin3e277_rows.last_test (D (S m)) h z ->
 cost ka v x u y a j w A b m 0 Q top i /\
 edge_test (S m) D mode (Q+i) final z /\
 last_counter (S m) D mode (Q+i) final=h.
Proof.
 intros ka N d f p D ds mode r z final h C Date Y G B0 Win L H Lower Pay Last.
 assert (K0:3<=ka) by (unfold ka,level;lia).
 assert (E:D 0::row_tail (S m) D=ds).
 { unfold ds,layout,D,table_at. rewrite profile_tail,C. reflexivity. }
 assert (Z:extra ds d mode (Q+i)=[d]).
 { assert (Eq:Q+i=firstTime (length (d::f::map p (seq 0 (extraCount b Q)))) b).
   { cbn [length]. rewrite map_length,seq_length,C. unfold firstTime,cycle_length in *. lia. }
   unfold ds,layout. rewrite Eq. exact (proj1 (first_growth d f _ d A b)). }
 pose proof (level_profile (S n) irr Q A b a j w v x u y L) as T.
 cbv zeta in T. replace (S n+3) with ka in T by (unfold ka,level;lia).
 change (TowD ds) in T.
 set (ss:=buildAt ds mode Q r top).
 change (timed ds ss mode Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c) in H.
 destruct H as (X & B & Al & _).
 rewrite <-E in T,X,B,Z.
 destruct ss as [|s t];[contradiction|].
 assert (K:fixedClass (D 0)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 split;[exact (summit_cost (S m) D mode Q r i top s t T K B F X G Y Lower Pay)|].
 destruct (summit_correct (S m) D mode Q r i top s t d T K B F X G Y Z Lower) as [Fits Same].
 assert (Eq:final=affineAt (D 0) r i).
 { refine (initial_feed ka v A Q look (S i) K0 B0 _ i (le_n _)).
   replace (S i-1) with i by lia. exact Win. }
 rewrite Eq. split;[|exact Same]. unfold edge_test. rewrite Same. exact (conj Fits (conj Pay Last)).
Qed.
End lin3e295_entry.

Module lin3e295_room.
Import lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age lin3e38_up lin3e137_cnt
 lin3e228_loop lin3e264_step lin3e259_index lin3e255_base lin3e41_fin lin3e259_linked lin3e257_counts lin3e38_k2 lin3e257_measured lin3e259_shape
 lin3e270_complete lin3e221_loop lin3e284_period lin3e287_level lin3e290_middle lin3e290_capacity lin3e295_lift.
Local Open Scope nat_scope.
Lemma last_quarter Q b m i :
 clockAt Q=0 -> Q+i+1=16*b+cycle_length m -> S i/4=S (i/4).
Proof.
 unfold clockAt,cycle_length. intros C E. rewrite Nat.pow_succ_r' in E.
 pose proof (Nat.div_mod Q 4 ltac:(lia)).
 pose proof (Nat.div_mod i 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound i 4 ltac:(lia)).
 assert (Eq:S i=S (i/4)*4) by lia. rewrite Eq,Nat.div_mul by lia. reflexivity.
Qed.
Definition above_two m (D:nat->ldat) mode Q r i :=
 let u:=prior_income (D 0) mode Q r in let hi:=older mode in let T:=upperTime mode Q in
 match m with
 | 0=>True
 | S k=>lower_sizes k (fun j=>D (S (S j))) (older hi) (upperTime hi T)
       (prior_income (D 1) hi T u) (i/4/4)
 end.
Local Opaque buildAt lin3e273_local.payable lin3e227_relay.balanceAt cntA TInv lin3e290_peak.fits_at lin3e259_origin.incoming higher.
Lemma lower_room n irr l Rt v x u y a j w A b Q top c m look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let ds:=layout d f p b Q in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 Q+i+1=16*b+cycle_length m -> clockAt Q=0 -> 2<=A -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A Q<=N -> compactInv n N l Rt d f p A b Q top c ->
 headroom A Q (S i) look -> above_two m D mode Q r i ->
 lower_sizes (S m) D mode Q r i.
Proof.
 intros ka N d f p D ds mode r Date Clock B0 J Win L H Room High.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (V:window ka (indexAt A Q) (waitingAt A Q) (S i-1+look))
   by (replace (S i-1) with i by lia;exact Win).
 split;[exact (bottom_bound ka v A Q b (S i) look K B0 J (proj1 Room) V)|].
 destruct m as [|m];[exact I|]. split;[|exact High].
 pose proof (level_profile (S n) irr Q A b a j w v x u y L) as T.
 cbv zeta in T. replace (S n+3) with ka in T by (unfold ka,level;lia).
 change (TowD ds) in T.
 set (ss:=buildAt ds mode Q r top).
 change (timed ds ss mode Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c) in H.
 destruct H as (X & B & Al & _).
 destruct ss as [|s t];[contradiction|]. destruct X as [Y X]. destruct t as [|z t];[contradiction|].
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 T)) B) as (u0 & Init).
 pose proof (proj2 (linked_summary _ _ _ _ _ (proj1 T) (hres2_K ka K) (proj1 Init) F)) as E.
 destruct (proj2 Y) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
 rewrite P,M,Clock in E.
 change (prior_income (D 0) mode Q r=u0) in E.
 rewrite E.
 pose proof (middle_bound ka v x u y A Q b (S i) look s u0 K (proj1 B) F
    (proj1 Init) Y Clock V Room) as Mid.
 rewrite (last_quarter Q b (S m) i Clock Date) in Mid.
 replace (upperTime mode Q) with (Q/4) by (unfold upperTime,mode;cbn [omitted];lia).
 exact Mid.
Qed.
End lin3e295_room.

Module lin3e295_block.
Import lin3e277_rows lin3e41_tow lin3e255_depth lin3e259_block lin3e264_layout lin3e268_profile lin3e263_age lin3r_rules lin3b2_rle lin3e137_cnt
 lin3e228_loop lin3e264_step lin3e273_local lin3e20_zone lin3e41_fin lin3e257_measured lin3e221_loop lin3m2_ahalf lin3e281_clear lin3e292_room
 lin3e292_choose lin3e293_walk lin3e289_level lin3e289_lower lin3e283_live lin3e284_period lin3e283_request lin3e288_table lin3e284_shelf
 lin3e294_result lin3e294_edge lin3e287_level lin3e290_middle lin3e295_lift lin3e295_entry lin3e295_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque compactInv cost output cntA lin3e273_turn.fees higher finish lin3e294_gate.last_counter lin3e294_gate.edge_test lin3e263_scheme.buildAt
 DatedInv lin3e293_unwind.receipt lin3e277_live.stop_turn.
Theorem entry_block depth m n irr l Rt v x u y a j w A b Q top c look i span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=finish (D (S m)) tokenIn z span in
 extraCount b Q=m -> Q+i+1=16*b+cycle_length m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) D ->
 3<=depth -> i<turns depth -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> headroom A Q (S i) look ->
 above_two m D mode Q r i -> payable (D (S m)) tokenIn z ->
 lin3e277_rows.last_test (D (S m)) tokenIn z -> separation q span ->
 compactInv n N l Rt d f p A b Q top c -> WOv (S (S span)) *> 0inf=den Rt 0inf ->
 2*pairsAt A (Q+i+1)=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R dst, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (span+q)<=Z.of_N (snd answer-2))%Z /\
 c -[tm]->+ dst /\
 DatedInv n N l R (shelf d f p m) A (delayed A b m 1) (Q+i+1) (empty_top z (snd answer)) dst.
Proof.
 intros ka N d f p D mode r q z tokenIn answer C Date Sync U Hd I0 B L W V J Room High Pay Last Sep H Tail.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 pose proof (lower_room n irr l Rt v x u y a j w A b Q top c m look i Date
    (proj1 (proj1 Sync)) B W V Bound H Room High) as Low.
 destruct (entry_prices n irr l Rt v x u y a j w A b Q top c m look i C Date Sync U B V Bound H Low Pay Last)
   as (Cost & Edge & Same).
 pose proof (arithmetic_edge depth m n irr l Rt v x u y a j w A b Q top c look i span
    C Date Sync U Hd I0 B L W V J Cost Edge Sep H Tail) as Run.
 cbv zeta in Run,Same. rewrite Same in Run. exact Run.
Qed.
End lin3e295_block.

Module lin3e296_guard.
Import lin3e277_rows lin3e273_local lin3e257_exit lin3e289_level lin3e289_lower lin3e272_lift lin3e276_stop lin3e271_full lin3e274_gap
 lin3e251_deposit lin3e254_affine lin3e254_loop lin3e20_zone lin3e39_inst lin3e42_fast lin3e254_series lin3e257_budget lin3e274_fields lin3e272_bounds
 lin3e275_narrow lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque shift4 fourth_out full4 exitR train_cost.
Theorem fourth_tests ka t v b k :
 (3<=ka)%nat -> series4 ka v 3 ->
 (front4 ka+front4 ka+7<=t /\ t+3<=Pnx (front4 ka))%nat ->
 (p4 t<=3*Z.of_nat b)%Z -> (Z.of_nat b<=96*p4 t)%Z ->
 frozenLifts (contactWidth ka) (ka+9) k (lin3e267_law.target ka 1) ->
 payable (fourthD ka k) (shift4 ka 2 v) (brief (full4 ka v b)) /\
 lin3e277_rows.last_test (fourthD ka k) (shift4 ka 2 v) (brief (full4 ka v b)).
Proof.
 intros K H L U V F. split;[exact (paid_fourth ka t v b k K (proj1 L) U H F)|].
 rewrite fourth_fields.
 assert (J:(5<=front4 ka)%nat) by
   (exact (Nat.le_trans 5 976 _ ltac:(clear;lia) (proj1 (proj1 (regA_PL ka 3 K))))).
 destruct (fourth_bounds ka v H) as (_ & _ & _ & _ & E).
 change (5<=front4 ka /\ short_input (front4 ka)
    (exitR (lamT 2) (kapT ka 2) (shift4 ka 2 v) 1)
    (train_cost (front4 ka) v (shift4 ka 1 v)) (savedGap (front4 ka) v b)).
 rewrite E. exact (conj J (conj (proj2 (narrow_fourth ka v K H)) (proj2 (fourth_gap ka t v b K H L U V)))).
Qed.
Local Opaque lin3e287_test.first_input.
Lemma no_top_visit ka w x u y a j e A skip Q top :
 output ka w x u y a j e A skip 1 0 Q top 15=top.
Proof. unfold output. cbn [result_at]. reflexivity. Qed.
End lin3e296_guard.

Module lin3e296_ready.
Import lin3e277_rows lin3e259_block lin3e264_layout lin3e137_cnt lin3e264_step lin3e273_local lin3e257_measured lin3e289_level lin3e289_lower
 lin3e284_period lin3e288_table lin3e287_level lin3e290_middle lin3e295_lift lin3e295_room lin3e292_room lin3b2_rle lin3m2_ahalf lin3e20_zone
 lin3e228_loop lin3e221_loop lin3e41_tow lin3e41_fin lin3e283_request lin3e268_profile lin3e263_age.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ready_at m n irr l Rt v x u y a j w A b Q top c look i span :=
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 extraCount b Q=m /\ Q+i+1=16*b+cycle_length m /\
 synced (S m) (delayed A b m 0) Q i /\ uniform (S m) D /\
 2<=A /\ 16*b<=Q /\ 2<=look /\
 window ka (indexAt A Q) (waitingAt A Q) (i+look) /\
 2*pairsAt A (Q+i+1)<=N /\ headroom A Q (S i) look /\
 above_two m D mode Q r i /\ lin3e273_local.payable (D (S m)) tokenIn z /\
 lin3e277_rows.last_test (D (S m)) tokenIn z /\ separation q span /\
 compactInv n N l Rt d f p A b Q top c /\ WOv (S (S span)) *> 0inf=den Rt 0inf.
End lin3e296_ready.

Module lin3e298_depth.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e41_tow lin3e41_fin lin3e255_depth lin3e259_block lin3e268_profile lin3e257_measured lin3e263_age
 lin3e137_cnt lin3e20_zone lin3e281_clear lin3e292_choose lin3e293_walk lin3e293_depth lin3e289_level lin3e283_live lin3e283_request lin3e287_level
 lin3e284_shelf lin3e294_result lin3e295_lift lin3e295_block lin3e296_ready lin3e298_next lin3e93_sweep.
Local Open Scope nat_scope.
Definition ReturnBlock depth := forall m n irr l Rt v x u y a j w A b Q top c look i span,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 2*pairsAt A (Q+i+1)=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R dst, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (span+q)<=Z.of_N (snd answer-2))%Z /\
 c -[tm]->+ dst /\
 DatedInv n N l R (shelf d f p m) A (delayed A b m 1) (Q+i+1) (empty_top z (snd answer)) dst /\
 exception ka v x u y a j w A b m (empty_top z (snd answer)) span.
Definition DepthInv depth := DirectDepthInv depth /\ ReturnBlock depth.
Local Opaque DatedInv empty_top lin3e264_step.compactInv higher exception lin3e294_result.finish cntA.
Theorem returns_all depth : ReturnBlock depth.
Proof.
 intros m n irr l Rt v x u y a j w A b Q top c look i span.
 intros ka N d f p D mode r q z tokenIn answer K I0
   (C & Date & Sync & U & B & L & W & V & J & Room & High & Pay & Last & Sep & H & Tail).
 destruct (entry_block depth m n irr l Rt v x u y a j w A b Q top c look i span
   C Date Sync U K I0 B L W V J Room High Pay Last Sep H Tail)
   as (N1 & N2 & R & dst & Right & Amount & Band & Run & End).
 split;[exact N1|]. split;[exact N2|]. exists R,dst.
 split;[exact Right|]. split;[exact Amount|]. split;[exact Band|]. split;[exact Run|].
 split;[exact End|]. rewrite Date in End,J.
 exact (next_exception n irr l R v x u y a j w A b m z tokenIn span dst Pay Last Sep J End).
Qed.
Theorem depth_successor depth :
 3<=depth -> DepthInv depth -> DepthInv (S depth).
Proof.
 intros K [Direct _]. exact (conj (direct_successor depth K Direct) (returns_all _)).
Qed.
Theorem each_depth depth : 3<=depth -> DepthInv depth.
Proof.
 intro K. induction K.
 - exact (conj (direct_induction 3 (le_n _)) (returns_all 3)).
 - apply depth_successor;assumption.
Qed.
End lin3e298_depth.

Module lin3e310_depth.
Import lin3r_rules lin3e41_fin lin3e259_index lin3e263_age lin3e259_block lin3e221_loop lin3e264_layout lin3e255_depth lin3e283_live lin3e283_request
 lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e290_peak
 lin3e290_sizes lin3e298_depth lin3e310_span lin3e310_payment.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition SizedEndpoint depth :=
 forall n irr l Rt v x u y a j w A b m s Q top c,
 let q:=turns depth in let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 (49<=markerAt A (Q+(q-1)) \/ 5<=ka) ->
 sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^depth /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv output cntA due fits_at.
Theorem sized_endpoint depth : lin3e298_depth.DepthInv depth -> SizedEndpoint depth.
Proof.
 intros [[[[Span [Law _]] _] _] _]
  n irr l Rt v x u y a j w A b m s Q top c q ka N d f p ds z B L M U Y G Mark S0 T.
 assert (Root:fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q)
  by exact (proj1 S0).
 assert (P:0<q) by (unfold q,turns;pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia).
 destruct (dated_start n N l Rt ds A z Q top c T) as [E H].
 destruct (root_block n irr A Q q v 1 b B E H P Mark Root) as [W J].
 assert (Bound:2*pairsAt A Q<=N) by (unfold N;clear -J;unfold pairsAt in *;lia).
 pose proof (proj2 (size_bill n irr l Rt v x u y a j w A b m s Q top c q
   B M Y G Bound T) S0) as Test.
 exact (Law n irr l Rt v x u y a j w A b m s Q top c 2
   B L M U Y G (le_n _) W J Test T).
Qed.
Definition SizedDepth d := lin3e298_depth.DepthInv d /\ SizedEndpoint d.
Theorem sized_successor d :
 3<=d -> SizedDepth d -> SizedDepth (S d).
Proof.
 intros D [Base _]. pose proof (lin3e298_depth.depth_successor _ D Base) as H.
 exact (conj H (sized_endpoint _ H)).
Qed.
Theorem all_sized d : 3<=d -> SizedDepth d.
Proof.
 intro D. induction D.
 - pose proof (lin3e298_depth.each_depth 3 (le_n _)) as H.
   exact (conj H (sized_endpoint _ H)).
 - apply sized_successor;assumption.
Qed.
End lin3e310_depth.

Module lin3e312_charge.
Import lin3e41_fin lin3e259_block lin3e221_loop lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured
 lin3e284_shelf lin3e284_period lin3e287_level lin3e288_table lin3e228_loop lin3e284_flow lin3e310_payment lin3e307_dates lin3e312_root lin3e312_block
 lin3e289_level lin3e312_dates lin3e312_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv lin3e290_sizes.sized block_prices output cntA fields cost.
Theorem cycle_payments n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 2<=A -> q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+2) ->
 DatedInv n N l Rt ds A z Q top c ->
 (charges q ka ds (p m) A z Q top <-> block_prices ka A b m Q q) /\
 (block_prices ka A b m Q q ->
   fields q ka ds (p m) A z Q top=output ka v x u y a j w A b m (S k) Q top q).
Proof.
 intros ka N d f p ds z Q B U G W T.
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as J.
 pose proof (aligned_cycle A b m (S k) q U) as Y.
 pose proof (entry_count b m k) as M.
 destruct (cost_equivalence n irr l Rt v x u y a j w A b m (S k) Q top c 2 q
    B M Y G W J T) as [F Eq].
 pose proof (size_bill n irr l Rt v x u y a j w A b m (S k) Q top c q B M Y G J T) as R.
 pose proof (cycle_numbers n irr l Rt v x u y a j w A b m k top c q T) as V.
 split.
 - exact (iff_trans F (iff_trans R V)).
 - intro H. exact (Eq (proj2 R (proj2 V H))).
Qed.
Lemma last_charge q ka ds e A z Q top :
 charges q ka ds e A z Q top -> ~charges (S q) ka ds e A z Q top ->
 ~canPay ds e z (Q+q) (currentR ka A (Q+q)) (fields q ka ds e A z Q top).
Proof.
 intros H F P. apply F. intros i L.
 destruct (lt_dec i q) as [Y|N];[exact (H i Y)|].
 replace i with q by lia. exact P.
Qed.
End lin3e312_charge.

Module lin3e312_boundary.
Import lin3r_rules lin3e41_fin lin3e263_age lin3e259_block lin3e221_loop lin3e255_run lin3e283_test lin3e283_live lin3e283_request lin3e268_profile
 lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level lin3e288_table lin3e284_flow lin3e309_factors lin3e310_payment
 lin3e312_test lin3e307_dates lin3e312_root lin3e310_span lin3e289_level lin3e312_cycle lin3e312_charge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv output fields block_prices local_price currentR charges cntA canPay.
Theorem first_refusal n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 5<=ka -> 2<=A -> 0<q -> S q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 block_prices ka A b m Q q -> ~block_prices ka A b m Q (S q) ->
 local_price ka 0 (established A 1 b) Q (root_value ka A Q) (S q) ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 ~canPay ds (p m) z (Q+q) (currentR ka A (Q+q)) out /\
 exists dst, c -[tm]->+ dst /\ DatedInv n N l Rt ds A z (Q+q) out dst.
Proof.
 intros ka N d f p ds z Q out K B P U G Good Bad Base T.
 assert (L:q<cycle_length m) by lia.
 destruct (cycle_prefix n irr l Rt v x u y a j w A b m k top c q
  K B (conj P L) G Good T) as [C Path].
 split;[exact C|]. split;[|exact Path].
 destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
 pose proof (proj1 (root_local ka v A b Q (S q) ltac:(lia)) Base) as Fit.
 pose proof (proj1 (root_block n irr A Q (S q) v 1 b B E H ltac:(lia)
   (or_intror K) Fit)) as W.
 pose proof (window_shrink _ _ _ _ (q-1+2) W ltac:(lia) ltac:(lia)) as W0.
 destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c q B L G W0 T) as [I O].
 destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c (S q) B U G W T) as [J _].
 assert (No:~charges (S q) ka ds (p m) A z Q top) by (intro C1;exact (Bad (proj1 J C1))).
 pose proof (last_charge q ka ds (p m) A z Q top (proj2 I Good) No) as Miss.
 assert (R:fields q ka ds (p m) A z Q top=out) by exact (O Good).
 rewrite <-R. exact Miss.
Qed.
End lin3e312_boundary.

Module lin3e312_local.
Import lin3e259_index lin3e263_age lin3e312_test lin3e311_bounds lin3e311_visits.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque weight1 weight2 lin3e302_test.fits_weight lin3e304_many.threshold lin3e39_inst.lamT.
Lemma middle_pass q : q<=12 ->
 local_price 5 1 (established 2 0 1) 36 weight1 q.
Proof.
 intros H Q. apply middle_early;[|lia].
 change (markerAt 2 (36+(q-1))<=24). unfold markerAt.
 assert (B:(36+(q-1)+1)/2<25) by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.
Lemma middle_miss : ~local_price 5 1 (established 2 0 1) 36 weight1 13.
Proof.
 intro H. apply middle_late. exact (H ltac:(clear;lia)).
Qed.
Lemma upper_pass q : q<=3 -> local_price 5 2 created 8 weight2 q.
Proof.
 intros H Q. apply top_early;[|lia].
 change ((8+(q-1)-1)/2<=4).
 assert (B:(8+(q-1)-1)/2<5) by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.
End lin3e312_local.

Module lin3e312_cut.
Import lin3e263_age lin3e309_factors lin3e312_test lin3e311_bounds lin3e312_root lin3e312_local.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma weight_zero : root_value 5 8 144=weight0.
Proof. unfold weight0. reflexivity. Qed.
Local Opaque root_value local_price pass_weight weight0 weight1 weight2.
Lemma five_three q :
 block_prices 5 8 1 1 144 q <->
 local_price 5 0 (established 8 1 1) 144 weight0 q /\
 local_price 5 1 (established 2 0 1) 36 weight1 (q/4) /\
 local_price 5 2 created 8 weight2 (q/4/4).
Proof.
 unfold block_prices. rewrite weight_zero.
 cbn [prices_fit].
 change (older (established 8 1 1)) with (established 2 0 1).
 change (upperTime (established 8 1 1) 144) with 36.
 rewrite weight_one,weight_two. reflexivity.
Qed.
Theorem five_cutoff q : block_prices 5 8 1 1 144 q <-> q<=51.
Proof.
 rewrite five_three, five_first. split.
 - intros [B [M T]]. destruct (le_dec q 51);[assumption|].
   assert (q=52) by lia. subst q. exfalso. exact (middle_miss M).
 - intro B. split;[lia|].
   assert (L:q/4<13) by (apply Nat.div_lt_upper_bound;lia).
   split;[apply middle_pass;lia|]. apply upper_pass.
   assert (G:q/4/4<4) by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.
Theorem first_miss :
 block_prices 5 8 1 1 144 51 /\ ~block_prices 5 8 1 1 144 52 /\
 local_price 5 0 (established 8 1 1) 144 weight0 52 /\
 ~local_price 5 1 (established 2 0 1) 36 weight1 13 /\
 local_price 5 2 created 8 weight2 3.
Proof.
 split;[exact (proj2 (five_cutoff 51) (le_n _))|].
 split;[intro B;pose proof (proj1 (five_cutoff 52) B) as H;clear -H;lia|].
 split;[exact (proj2 (five_first 52) (le_n _))|].
 exact (conj middle_miss (upper_pass 3 (le_n _))).
Qed.
End lin3e312_cut.

Module lin3e312_five.
Import lin3r_rules lin3e41_fin lin3e263_age lin3e259_block lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt
 lin3e257_measured lin3e284_shelf lin3e309_factors lin3e312_test lin3e312_cut lin3e289_level lin3e288_higher lin3e312_boundary.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv output canPay cntA currentR local_price root_value.
Theorem five_boundary l Rt top c :
 let p:=higher 5 14 15 0 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) p 1 in
 let z:=delayed 8 1 1 2 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 ~canPay ds (p 1) z 195 (currentR 5 8 195) out /\
 exists dst, c -[tm]->+ dst /\ DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out dst.
Proof.
 intros p ds z out T.
 assert (B:local_price 5 0 (established 8 1 1) 144 (root_value 5 8 144) 52).
 { rewrite weight_zero. exact (proj1 (proj2 (proj2 first_miss))). }
 exact (proj2 (first_refusal 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 51
   (le_n 5) ltac:(clear;lia) ltac:(clear;lia) ltac:(change (52<64);clear;lia)
   (fun i H=>three_rows_five i ltac:(clear -H;lia)) (proj1 first_miss) (proj1 (proj2 first_miss)) B T)).
Qed.
End lin3e312_five.

Module lin3e313_column.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e258_forecast lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e257_counts lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e313_peel.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint transmit h (D:nat->ldat) z Q r : Prop :=
 match h with
 | 0 => fullAt Q=false
 | S j => fullAt Q=true /\ lost z<=Q/4 /\ due_here (D 0) z Q r /\
          transmit j (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Fixpoint target h (D:nat->ldat) z Q r : ldat * Z * nat :=
 match h with
 | 0 => (D 0,r,countAt (source z) Q)
 | S j => target j (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Definition within (x:ldat*Z*nat) :=
 let '(d,r,n):=x in (outR d r n<=dM d)%Z.
Definition witnessed (x:ldat*Z*nat) (ss:list lst) h :=
 let '(d,r,n):=x in
 LvD d /\ exists st, nth_error ss h=Some st /\ InvLd d st /\
 Firstd d r (rsOf st) /\ length (rsOf st)=n.
Local Opaque next_cash due_here within canPay lin3e288_class.regular Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub
 Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc
 lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem column h (D:nat->ldat) ds e st t z Q r top :
 let rows:=D 0::row_tail (S h) D ++ ds in
 let x:=target h D z Q r in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform (S h) D -> transmit h D z Q r ->
 witnessed x (st::t) h /\ (canPay rows e z Q r top <-> within x).
Proof.
 revert D st t z Q r. induction h as [|h IH];intros D st t z Q r rows x L K T R X G U;
 destruct t as [|hi t];[destruct X as [_ X];contradiction| |destruct X as [_ X];contradiction|];
 destruct (G 0 (Nat.lt_0_succ _)) as [W F].
 - pose proof (peel_payment (D 0) (D 1) ds e st hi t z Q r top L K T R X W F) as P.
   change (fullAt Q=false) in U. cbv zeta in P. rewrite U in P.
   split.
   + split;[exact (proj1 L)|]. exists st. refine (conj eq_refl (conj (proj1 T) (conj R _))).
     rewrite <-marker_brief. exact (proj2 (proj2 (proj1 X))).
   + split;[intro A;exact (proj1 (proj1 P A))|intro A;exact (proj2 P (conj A I))].
 - set (D':=fun i=>D (S i)).
   pose proof (peel_payment (D 0) (D 1) (row_tail (S h) D' ++ ds) e st hi t z Q r top
      L K T R X W F) as P.
   destruct U as (Full & Age & M & U). cbv zeta in P. rewrite Full in P.
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 (proj1 X)) as [C N]. rewrite marker_brief in N. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,N in E.
   assert (J:next_cash (D 0) z Q r=u) by exact (proj2 E).
   rewrite <-J in Init.
   destruct (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) (proj2 X)
     (fun i H=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H)) U) as [A B].
   assert (Et:forall x0 x1 x2 x3 x4,target (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [target] in (target (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold target at 1;cbv beta iota;reflexivity). assert (Ex:x=target h D' (over z) (age z Q) (next_cash (D 0) z Q r)) by exact (Et h D z Q r). rewrite <-Ex in A,B. clearbody x.
   split.
   + destruct x as [[d a] n]. exact A.
   + split.
     * intro H. exact (proj1 B (proj2 (proj2 (proj1 P H)))).
     * intro H. exact (proj2 P (conj M (conj Age (proj2 B H)))).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP.
End lin3e313_column.

Module lin3e313_travel.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e258_scale lin3e283_age lin3e283_scheme lin3e287_test lin3e288_table lin3e313_peel lin3e313_column
 lin3e313_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_target (x:ldat*Z*nat) rows ss h Rt dst :=
 let '(d,r,n):=x in
 exists ds st t, skipn h rows=d::ds /\ skipn h ss=st::t /\
 entered d ds st t r Rt dst.
Definition trip h c dst := (h=0 /\ c=dst) \/ c -[tm]->+ dst.
Local Opaque next_cash entered due_here.
Theorem travel h (D:nat->ldat) ds st t z Q r top Rt c :
 let tail:=row_tail (S h) D ++ ds in let rows:=D 0::tail in
 let x:=target h D z Q r in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform (S h) D -> transmit h D z Q r ->
 entered (D 0) tail st t r Rt c ->
 exists dst, trip h c dst /\ at_target x rows (st::t) h Rt dst.
Proof.
 revert D st t z Q r c. induction h as [|h IH];intros D st t z Q r c tail rows x L K T R X G U Start.
 - exists c. split;[left;auto|]. exists tail,st,t. exact (conj eq_refl (conj eq_refl Start)).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   set (D':=fun i=>D (S i)).
   destruct U as (Full & Age & M & U).
   destruct (G 0 (Nat.lt_0_succ _)) as [W F].
   destruct (enter_next (D 0) (D 1) (row_tail (S h) D' ++ ds) st hi t z Q r top Rt c
      L K T R X W F Full M Start) as [A [mid [Path J]]].
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r) mid
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     A (proj2 X) (fun i H=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H)) U J)
     as (dst & Path' & End).
   exists dst. split;[|exact End]. right. destruct Path' as [[_ <-]|P];[exact Path|].
   exact (progress_trans _ _ _ _ Path P).
Qed.
End lin3e313_travel.

Module lin3e313_stop.
Import lin3e9_unit lin3e41_tow lin3e38_up lin3e257_gate lin3e258_scale lin3e259_block lin3e221_loop lin3e227_relay lin3e283_scheme lin3e283_test
 lin3e283_live lin3e257_measured lin3e287_test lin3e288_table lin3e20_zone lin3e38_k2 lin3e223_place lin3e313_column lin3e313_index lin3e230_enter
 lin3e223_eight lin3e222_child lin3e230_loop lin3e313_entry lin3e313_travel.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem relay_input n N k i t l Rt d ds row rows c :
 let ka:=level n in
 dP d=upperP ka ->
 Relay n N k i t l (denZ (upperP ka) (zoneT (d::ds) (row::rows) []) Rt) c ->
 entered d ds row rows (balanceAt ka i t) Rt c.
Proof.
 intros ka Size (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z).
 { unfold R,gap. fold ka in D. lia. }
 unfold entered. rewrite Size. exists (relayLeft ka N k i t l),u,x,R.
 refine (conj T (conj E _)).
 unfold upAt,R,ascent. rewrite Nat2N.id,upperSize,lin3d31_orbit.phiO_N. reflexivity.
Qed.
Definition oversize (x:ldat*Z*nat) ss h :=
 let '(d,r,n):=x in
 (dM d<outR d r n)%Z /\
 exists st, nth_error ss h=Some st /\ length (rsOf st)=n /\
 crossing d r st (first_bad d r n).
Lemma oversize_at x ss h :
 witnessed x ss h -> ~within x -> oversize x ss h.
Proof.
 destruct x as [[d r] n]. intros [L [st [I0 [A [F <-]]]]] N.
 apply Z.nle_gt in N. split;[exact N|]. exists st.
 exact (conj I0 (conj eq_refl (first_crossing _ _ _ L A F N))).
Qed.
Local Opaque entered first_bad oversize at_target target uniform transmit.
Theorem refused_column h (D:nat->ldat) ds e n N l Rt A z Q top c :
 let ka:=level n in let r:=currentR ka A Q in
 let tail:=row_tail (S h) D ++ ds in let rows:=D 0::tail in
 let ss:=rows_at rows z Q r top in let x:=target h D z Q r in
 (exists v, D 0=lowD ka v) -> TowD rows -> uniform (S h) D ->
 transmit h D z Q r -> ~canPay rows e z Q r top ->
 DatedInv n N l Rt rows A z Q top c ->
 oversize x ss h /\
 exists dst, trip h c dst /\ at_target x rows ss h Rt dst.
Proof.
 intros ka r tail rows ss x [v V] L G U N0 [X T].
 fold ka r ss in X,T. destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 destruct (column h D ds e st t z Q r top L K (proj1 T) R X G U) as [W B].
 split;[exact (oversize_at x _ h W (fun H=>N0 (proj2 B H)))|].
 exact (travel h D ds st t z Q r top Rt c L K (proj1 T) R X G U
   (relay_input n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
     (D 0) tail st t c ltac:(rewrite V;reflexivity) (proj2 (proj2 T)))).
Qed.
End lin3e313_stop.

Module lin3e313_five.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured
 lin3e284_shelf lin3e309_five lin3e312_block lin3e289_level lin3e288_higher lin3e288_profile lin3e312_five lin3e313_peel lin3e313_column
 lin3e313_travel lin3e313_stop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition middle_cash := next_cash (lowD 5 3) (delayed 8 1 1 2) 195 (currentR 5 8 195).
Definition rejected_row := (d3K 5 12 13 3,middle_cash,24).
Local Opaque currentR due_here next_cash DatedInv lin3e283_test.canPay cntA oversize at_target output.
Lemma five_send :
 transmit 1 (standard 5 3 3 0) (delayed 8 1 1 2) 195 (currentR 5 8 195).
Proof.
 split;[reflexivity|]. split;[exact (Nat.le_0_l _)|].
 split;[exact (proj2 (five_root 195) (le_n _))|reflexivity].
Qed.
Theorem five_middle l Rt top c :
 let p:=higher 5 14 15 0 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) p 1 in
 let z:=delayed 8 1 1 2 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 let ss:=rows_at ds z 195 (currentR 5 8 195) out in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 oversize rejected_row ss 1 /\
 exists mid dst, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 mid -[tm]->+ dst /\ at_target rejected_row ds ss 1 Rt dst.
Proof.
 intros p ds z out ss B.
 destruct (five_boundary l Rt top c B) as (N & mid & P & T).
 pose proof (dated_budget 1 (cntA 2 true) l Rt ds 8 z 195 out mid T) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 destruct (refused_column 1 (standard 5 3 3 0) [] (p 1) 1 (cntA 2 true) l Rt
   8 z 195 out mid (ex_intro _ 3 eq_refl) L (fun i H=>three_rows_five i (le_S _ _ H))
   five_send N T) as (C & dst & [[E _]|Path] & End);[discriminate|].
 split;[exact C|]. exists mid,dst. exact (conj P (conj T (conj Path End))).
Qed.
End lin3e313_five.

Module lin3e314_clock.
Import lin3e41_tow lin3e257_gate lin3e259_index lin3e263_age lin3e263_rule lin3e283_age lin3e285_index lin3e289_lower lin3e313_peel.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint internal n z Q :=
 match n with
 | 0 => fullAt Q=false
 | S k => fullAt Q=true -> lost z<=Q/4 /\ internal k (over z) (age z Q)
 end.
Theorem before_end n z Q q :
 lin3e289_lower.synced n z Q (S q) -> internal n z (Q+q).
Proof.
 revert z Q q. induction n as [|n IH];intros z Q q Y.
 - cbn [lin3e289_lower.synced] in Y. cbn [internal]. unfold fullAt. apply Nat.eqb_neq.
   unfold clockAt in *. rewrite Nat.add_mod by lia.
   rewrite (Nat.mod_small q 4) by lia. rewrite Nat.mod_small by lia. lia.
 - destruct Y as [R Y]. cbn [internal]. unfold fullAt. rewrite Nat.eqb_eq. intro H.
   pose proof (Nat.div_mod q 4 ltac:(lia)) as D.
   pose proof (Nat.mod_upper_bound q 4 ltac:(lia)) as B.
   assert (M:q mod 4=3).
   { pose proof (clock_position Q (q/4) (q mod 4) (proj1 R) B) as C.
     rewrite <-D,H in C. symmetry. exact C. }
   assert (E:q=4*(q/4)+3) by lia.
   split.
   + eapply Nat.le_trans;[exact (proj2 R)|]. apply Nat.div_le_mono;lia.
   + rewrite E at 1. rewrite upper_position by exact R.
     apply IH. replace (S q/4) with (S (q/4)) in Y;[exact Y|].
     replace (S q) with (S (q/4)*4) at 1 by lia. rewrite Nat.div_mul by lia. reflexivity.
Qed.
Definition small_here d z Q r :=
 (outR d r (countAt (source z) Q) <=? dM d)%Z.
Fixpoint reject_height n (D:nat->ldat) z Q r :=
 match n with
 | O => O
 | S k => if small_here (D 0) z Q r then
    S (reject_height k (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r))
    else O
 end.
Lemma small_iff d z Q r : small_here d z Q r=true <-> due_here d z Q r.
Proof. exact (Z.leb_le _ _). Qed.
End lin3e314_clock.

Module lin3e314_here.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e257_budget lin3e263_age lin3e259_shape lin3e263_scheme lin3e283_age lin3e313_peel lin3e313_entry
 lin3e313_travel lin3e313_stop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition located x h rows ss Rt c :=
 oversize x ss h /\
 exists dst, trip h c dst /\ at_target x rows ss h Rt dst.
Local Opaque oversize entered due_here.
Lemma here d ds st t z Q r Rt c :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 dated (source z) Q (brief st) ->
 entered d ds st t r Rt c -> ~due_here d z Q r ->
 located (d,r,countAt (source z) Q) 0 (d::ds) (st::t) Rt c.
Proof.
 intros L I0 R [_ [_ M]] A N. rewrite marker_brief in M.
 split.
 - apply oversize_at;[|exact N]. split;[exact L|].
   exists st. exact (conj eq_refl (conj I0 (conj R M))).
 - exists c. split;[left;auto|]. exists ds,st,t. exact (conj eq_refl (conj eq_refl A)).
Qed.
Lemma located_up x h rows ss Rt c mid d st :
 c -[tm]->+ mid -> located x h rows ss Rt mid ->
 located x (S h) (d::rows) (st::ss) Rt c.
Proof.
 destruct x as [[f a] n]. intros P [B [dst [Y A]]]. split;[exact B|].
 exists dst. split;[|exact A]. right. destruct Y as [[_ <-]|T];[exact P|].
 exact (progress_trans _ _ _ _ P T).
Qed.
End lin3e314_here.

Module lin3e314_select.
Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e259_shape lin3e258_scale lin3e263_scheme lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test
 lin3e287_test lin3e288_table lin3e313_peel lin3e313_column lin3e313_entry lin3e314_here lin3e314_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque small_here entered next_cash target located lin3e273_local.payable.
Theorem locate n (D:nat->ldat) e st t z Q r top Rt c :
 let ds:=row_tail n D in let rows:=D 0::ds in
 let h:=reject_height n D z Q r in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform n D -> internal n z Q -> entered (D 0) ds st t r Rt c ->
 ~canPay rows e z Q r top ->
 h<=n /\ located (target h D z Q r) h rows (st::t) Rt c.
Proof.
 revert D st t z Q r c. induction n as [|n IH];intros D st t z Q r c ds rows h L K T R X G W Start No.
 - split;[exact (le_n _)|]. refine (here (D 0) ds st t z Q r Rt c
    (proj1 L) (proj1 T) R (proj1 X) Start _).
   destruct X as [B [_ <-]]. change (fullAt Q=false) in W. intro Small.
   apply No. cbn [rows ds row_tail canPay valueAt]. rewrite W. split;[|exact I].
   destruct B as [_ [C M]]. rewrite brief_phase in C. rewrite marker_brief in M.
   unfold fullAt in W. apply Nat.eqb_neq in W. rewrite <-C in W.
   unfold due_here in Small. rewrite <-M in Small.
   destruct st as [[[rs H] [g|]] [gf|]];[exact (False_rect _ (W eq_refl))|..];
     exact (conj Small I).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   set (D':=fun i=>D (S i)).
   destruct (G 0 (Nat.lt_0_succ _)) as [V F].
   unfold h. assert (Eh:forall x0 x1 x2 x3 x4,reject_height (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [reject_height] in (reject_height (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold reject_height at 1;cbv beta iota;reflexivity). rewrite Eh. destruct (small_here (D 0) z Q r) eqn:A.
   + apply small_iff in A.
     pose proof (peel_payment (D 0) (D 1) (row_tail n D') e st hi t z Q r top L K T R X V F) as P.
     cbv zeta in P. destruct (fullAt Q) eqn:B;[|exact (False_rect _ (No (proj2 P (conj A I))))].
     destruct (W B) as [Age J].
     destruct (enter_next (D 0) (D 1) (row_tail n D') st hi t z Q r top Rt c
        L K T R X V F B A Start) as [H [mid [Path Enter]]].
     pose proof (proj1 (proj2 L)) as Ch.
     destruct (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r) mid
       (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
       H (proj2 X) (fun i H0=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H0)) J Enter
       (fun Y=>No (proj2 P (conj A (conj Age Y))))) as [Bound Result].
     assert (Et:forall x0 x1 x2 x3 x4,target (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [target] in (target (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold target at 1;cbv beta iota;reflexivity). rewrite Et. exact (conj (le_n_S _ _ Bound) (located_up _ _ _ _ Rt c mid (D 0) st Path Result)).
   + split;[exact (Nat.le_0_l _)|]. refine (here (D 0) ds st (hi::t) z Q r Rt c
       (proj1 L) (proj1 T) R (proj1 X) Start _).
     intro B. apply small_iff in B. congruence.
Qed.
End lin3e314_select.

Module lin3e314_dated.
Import lin3e41_tow lin3e38_up lin3e258_scale lin3e259_block lin3e221_loop lin3e283_scheme lin3e283_test lin3e283_live lin3e257_measured lin3e287_test
 lin3e288_table lin3e38_k2 lin3e313_column lin3e313_stop lin3e314_here lin3e314_clock lin3e314_select.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque target lin3e313_entry.entered located.
Theorem dated_location k (D:nat->ldat) e n N l Rt A z Q top c :
 let ka:=level n in let r:=currentR ka A Q in
 let rows:=D 0::row_tail k D in let ss:=rows_at rows z Q r top in
 let h:=reject_height k D z Q r in
 (exists v, D 0=lowD ka v) -> TowD rows -> uniform k D ->
 internal k z Q -> ~canPay rows e z Q r top ->
 DatedInv n N l Rt rows A z Q top c ->
 h<=k /\ located (target h D z Q r) h rows ss Rt c.
Proof.
 intros ka r rows ss h [v V] L G U N0 [X T].
 fold ka r ss in X,T. destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 exact (locate k D e st t z Q r top Rt c L K (proj1 T) R X G U
   (relay_input n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
     (D 0) (row_tail k D) st t c ltac:(rewrite V;reflexivity) (proj2 (proj2 T))) N0).
Qed.
End lin3e314_dated.

Module lin3e314_price.
Import lin3e263_age lin3e289_lower lin3e302_test lin3e312_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma zero_result n D z Q r top : result_at n D z Q r top 0=top.
Proof.
 revert D z Q r. induction n as [|n IH];intros D z Q r;[reflexivity|].
 assert (EqS0_0:forall x0_ x1_ x2_ x3_ x4_ x5_ x6_,result_at (S x0_) x1_ x2_ x3_ x4_ x5_ x6_=ltac:(let t:=eval cbn [result_at] in (result_at (S x0_) x1_ x2_ x3_ x4_ x5_ x6_) in exact t)) by (intros;reflexivity). rewrite ?EqS0_0. cbv beta. clear EqS0_0. apply IH.
Qed.
Lemma zero_price n ka i mode Q V : prices_fit ka i n mode Q V 0.
Proof.
 revert i mode Q V. induction n as [|n IH];intros i mode Q V.
 - intro H. inversion H.
 - split;[intro H;inversion H|]. apply IH.
Qed.
Lemma price_dec n ka i mode Q V q :
 {prices_fit ka i n mode Q V q}+{~prices_fit ka i n mode Q V q}.
Proof.
 assert (C:forall j z a v k,{local_price ka j z a v k}+{~local_price ka j z a v k}).
 { intros j z a v [|k];[left;intro H;inversion H|].
   unfold local_price,fits_weight. match goal with
   | |- sumbool (_ -> (?x < ?y)%Z) _ => destruct (Z_lt_dec x y) as [B|B]
   end;[left;auto|right;intro H;exact (B (H (Nat.lt_0_succ _)))]. }
 revert i mode Q V q. induction n as [|n IH];intros i mode Q V q;[apply C|].
 destruct (C i mode Q V q) as [H|H];[|right;exact (fun T=>H (proj1 T))].
 destruct (IH (S i) (older mode) (upperTime mode Q) (pass_weight ka i mode Q V) (q/4))
   as [T|T];[left;exact (conj H T)|right;exact (fun U=>T (proj2 U))].
Defined.
End lin3e314_price.

Module lin3e314_root.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e258_scale lin3e259_block lin3e221_loop lin3e283_scheme lin3e283_test lin3e283_live lin3e283_request
 lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_lifts lin3e288_class lin3e287_level lin3e288_table lin3e38_k2
 lin3e307_dates lin3e312_root lin3e289_level lin3e312_cycle lin3e313_peel lin3e313_travel lin3e314_price.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque canPay due_here lin3e273_local.payable.
Lemma must_fit d f ds e z Q r top st t :
 let rows:=d::f::ds in
 TowD rows -> fixedClass d -> TInv rows (st::t) -> Firstd d r (rsOf st) ->
 scheduled rows (st::t) z Q top -> regular d -> lin3e288_lifts.gates d ->
 canPay rows e z Q r top -> due_here d z Q r.
Proof.
 intros rows L K T R X W G Pay. destruct t as [|hi t];[destruct X as [_ X];contradiction|].
 exact (proj1 (proj1 (peel_payment d f ds e st hi t z Q r top L K T R X W G) Pay)).
Qed.
Theorem root_payment n N l Rt v f ds e A z Q top c :
 let ka:=level n in let d:=lowD ka v in let rows:=d::f::ds in
 TowD rows -> regular d -> lin3e288_lifts.gates d ->
 DatedInv n N l Rt rows A z Q top c ->
 canPay rows e z Q (currentR ka A Q) top ->
 due_here d z Q (currentR ka A Q).
Proof.
 intros ka d rows L W G [X T].
 fold ka in X,T. set (ss:=rows_at rows z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 exact (must_fit d f ds e z Q _ top st t L (hres2_K ka ltac:(unfold ka,level;lia))
   (proj1 T) (proj2 (proj1 (proj2 T))) X W G).
Qed.
Lemma paid_prefix n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 5<=ka -> 2<=A -> q<cycle_length m ->
 uniform (S m) (table_at ka v x u y a j w) ->
 block_prices ka A b m Q q ->
 DatedInv n N l Rt ds A z Q top c ->
 exists dst, trip q c dst /\ DatedInv n N l Rt ds A z (Q+q) out dst.
Proof.
 intros ka N d f p ds z Q out K B U G Good T.
 destruct q as [|q].
 - exists c. split;[left;auto|]. unfold out,output. rewrite zero_result,Nat.add_0_r. exact T.
 - destruct (cycle_prefix n irr l Rt v x u y a j w A b m k top c (S q)
     K B (conj (Nat.lt_0_succ _) U) G Good T) as [_ [dst [Path End]]].
   exists dst. split;[right;exact Path|exact End].
Qed.
End lin3e314_root.

Module lin3e314_miss.
Import lin3e41_fin lin3e257_gate lin3e259_block lin3e221_loop lin3e255_run lin3e283_scheme lin3e283_test lin3e283_live lin3e283_request
 lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_test lin3e287_level lin3e288_table lin3e284_flow
 lin3e309_link lin3e310_payment lin3e307_dates lin3e312_root lin3e312_block lin3e310_span lin3e289_level lin3e312_dates lin3e312_charge lin3e309_cost
 lin3e313_peel lin3e313_column lin3e313_travel lin3e314_here lin3e314_clock lin3e314_dated lin3e314_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv canPay located output block_prices fields cntA reject_height.
Lemma due_root ka v A b m s Q :
 due_here (lowD ka v) (delayed A b m s) Q (currentR ka A Q) -> root_fits ka A Q.
Proof. unfold due_here,outR,root_fits. exact (fun H=>H). Qed.
Theorem arithmetic_miss n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 5<=ka -> 2<=A -> S q<cycle_length m -> uniform (S m) D ->
 block_prices ka A b m Q q -> ~block_prices ka A b m Q (S q) ->
 DatedInv n N l Rt ds A z Q top c ->
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 located (target h D z (Q+q) r) h ds ss Rt mid.
Proof.
 intros ka N d f p ds z Q D K B U G Good Bad T out r ss h.
 assert (Lo:q<cycle_length m) by lia.
 destruct (paid_prefix n irr l Rt v x u y a j w A b m k top c q K B Lo G Good T)
   as (mid & Path & End).
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as Budget.
 pose proof (entry_count b m k) as M.
 pose proof (shelf_ok n irr Q A b a j w v x u y m M Budget) as L.
 assert (No:~canPay ds (p m) z (Q+q) r out).
 { intro P. destruct (G 0 (Nat.lt_0_succ _)) as [W F].
   pose proof (root_payment n N l Rt v f (map p (seq 0 m)) (p m) A z (Q+q) out mid L W F End P) as R.
   destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
   pose proof (proj2 (root_date ka A Q q v 1 b ltac:(clear -K;lia) B E) (due_root ka v A b m (S k) (Q+q) R)) as Fit.
   pose proof (proj1 (root_block n irr A Q (S q) v 1 b B E H (Nat.lt_0_succ _)
     (or_intror K) Fit)) as Win.
   pose proof (window_shrink _ _ _ _ (q-1+2) Win ltac:(lia) ltac:(lia)) as W0.
   destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c q B Lo G W0 T) as [I O].
   destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c (S q) B U G Win T) as [J _].
   pose proof (last_charge q ka ds (p m) A z Q top (proj2 I Good)
     (fun C=>Bad (proj1 J C))) as Miss.
   assert (Eq:fields q ka ds (p m) A z Q top=out) by exact (O Good).
   rewrite Eq in Miss. exact (Miss P). }
 assert (S0:D 0::row_tail (S m) D=ds).
 { unfold D,table_at. rewrite profile_tail. reflexivity. }
 pose proof (dated_location (S m) D (p m) n N l Rt A z (Q+q) out mid) as Y.
 cbv zeta in Y. rewrite S0 in Y.
 destruct (Y (ex_intro _ v eq_refl) L G
   (before_end _ _ _ _ (aligned_cycle A b m (S k) (S q) U)) No End) as [J C].
 split;[exact J|]. exists mid. exact (conj Path (conj End C)).
Qed.
End lin3e314_miss.

Module lin3e314_split.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition span_test w :=
 forall (P:nat->Prop), (forall i,{P i}+{~P i}) ->
 forall a b, a<=b -> b<=a+w -> P a ->
 (forall i,a<=i<=b -> P i) \/
 exists q, a<=q<b /\ (forall i,a<=i<=q -> P i) /\ ~P (S q).
Lemma test_one : span_test 1.
Proof.
 intros P D a b L U H. destruct (D b) as [T|T].
 - left. intros i I0. assert (i=a \/ i=b) by lia. destruct H0 as [->| ->];assumption.
 - right. exists a. assert (b=S a) by (destruct (Nat.eq_dec b a);[subst;contradiction|lia]).
   subst b. split;[lia|]. split;[intros i I0;replace i with a by lia;exact H|exact T].
Qed.
Theorem test_twice w : span_test w -> span_test (w+w).
Proof.
 intros Half P D a b L U H.
 destruct (le_dec b (a+w)) as [B|B];[exact (Half P D a b L B H)|].
 destruct (Half P D a (a+w) ltac:(lia) (le_n _) H) as [Left|[q [I0 [Good Bad]]]].
 - destruct (Half P D (a+w) b ltac:(lia) ltac:(lia) (Left (a+w) ltac:(lia)))
     as [Right|[q [J [Good Bad]]]].
   + left. intros i X. destruct (le_dec i (a+w));[apply Left|apply Right];lia.
   + right. exists q. split;[lia|]. split;[|exact Bad].
     intros i X. destruct (le_dec i (a+w));[apply Left|apply Good];lia.
 - right. exists q. split;[lia|exact (conj Good Bad)].
Qed.
End lin3e314_split.

Module lin3e314_depth.
Import lin3e41_fin lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile
 lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level lin3e288_table lin3e309_factors lin3e310_depth lin3e307_dates
 lin3e312_root lin3e289_level lin3e313_column lin3e313_travel lin3e314_here lin3e314_clock lin3e314_price lin3e314_root lin3e314_miss lin3e314_split.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition SplitBlock depth :=
 forall n irr l Rt v x u y a j w A b m k top c t,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 let P:=block_prices ka A b m Q in
 5<=ka -> 2<=A -> t<=turns depth -> t<cycle_length m -> uniform (S m) D ->
 DatedInv n N l Rt ds A z Q top c ->
 ((forall i,i<=t -> P i) /\ 2*pairsAt A (Q+t)=2*pairsAt A Q+8*t /\
  exists dst, trip t c dst /\
    DatedInv n N l Rt ds A z (Q+t) (output ka v x u y a j w A b m (S k) Q top t) dst)
 \/
 exists q,q<t /\ (forall i,i<=q -> P i) /\ ~P (S q) /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 located (target h D z (Q+q) r) h ds ss Rt mid.
Local Opaque block_prices located DatedInv output reject_height currentR.
Theorem split_block depth : span_test (turns depth) -> SplitBlock depth.
Proof.
 intros Test n irr l Rt v x u y a j w A b m k top c t ka N d f p ds z Q D P K B L W G T.
 assert (Dec:forall i,{P i}+{~P i}).
 { intro i. exact (price_dec (S m) ka 0 (established A 1 b) Q (root_value ka A Q) i). }
 assert (Start:P 0).
 { exact (zero_price (S m) ka 0 (established A 1 b) Q (root_value ka A Q)). }
 destruct (Test P Dec 0 t (Nat.le_0_l _) L Start) as [H|[q [[_ M] [Good Bad]]]].
 - left. split;[intros i I0;exact (H i (conj (Nat.le_0_l _) I0))|].
   split;[unfold pairsAt;lia|].
   exact (paid_prefix n irr l Rt v x u y a j w A b m k top c t
     K B W G (H t (conj (Nat.le_0_l _) (le_n _))) T).
 - right. exists q. split;[exact M|]. split;[intros i I0;exact (Good i (conj (Nat.le_0_l _) I0))|].
   split;[exact Bad|]. split;[unfold pairsAt;lia|].
   exact (arithmetic_miss n irr l Rt v x u y a j w A b m k top c q
     K B ltac:(clear -M W;lia) G (Good q (conj (Nat.le_0_l _) (le_n _))) Bad T).
Qed.
Definition DepthInv depth :=
 SizedDepth depth /\ span_test (turns depth) /\ SplitBlock depth.
Theorem depth_successor depth :
 3<=depth -> DepthInv depth -> DepthInv (S depth).
Proof.
 intros K [Law [Test _]].
 assert (T:span_test (turns (S depth))) by (rewrite double_turns by exact K;exact (test_twice _ Test)).
 exact (conj (sized_successor depth K Law) (conj T (split_block _ T))).
Qed.
Theorem all_depths depth : 3<=depth -> DepthInv depth.
Proof.
 intro K. induction K.
 - exact (conj (all_sized 3 (le_n _)) (conj test_one (split_block 3 test_one))).
 - exact (depth_successor _ K IHK).
Qed.
End lin3e314_depth.

Module lin3e314_nine.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured
 lin3e284_shelf lin3e312_root lin3e312_cut lin3e289_level lin3e288_higher lin3e288_profile lin3e313_column lin3e314_here lin3e314_clock lin3e314_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv cntA located reject_height target block_prices currentR output.
Lemma unique_cut q : block_prices 5 8 1 1 144 q ->
 ~block_prices 5 8 1 1 144 (S q) -> q=51.
Proof.
 rewrite !five_cutoff. lia.
Qed.
Theorem nine l Rt top c :
 let D:=standard 5 3 3 0 in let z:=delayed 8 1 1 2 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 let r:=currentR 5 8 195 in let ss:=rows_at ds z 195 r out in
 let h:=reject_height 2 D z 195 r in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 h<=2 /\ exists mid, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 located (target h D z 195 r) h ds ss Rt mid.
Proof.
 intros D z ds out r ss h T.
 destruct (proj2 (proj2 (all_depths 9 ltac:(clear;lia)))
    1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 63
    (le_n 5) ltac:(clear;lia) ltac:(change (63<=64);clear;lia)
    ltac:(change (63<64);clear;lia) (fun i I0=>three_rows_five i (le_S _ _ I0)) T)
   as [[All _]|[q [_ [Good [Bad [_ Rest]]]]]].
 - exfalso. exact (proj1 (proj2 first_miss) (All 52 ltac:(clear;lia))).
 - pose proof (unique_cut q (Good q (le_n _)) Bad) as E. subst q.
   destruct Rest as (B & mid & [[J _]|P] & End);[discriminate|].
   split;[exact B|]. exists mid. exact (conj P End).
Qed.
End lin3e314_nine.

Module lin3e314_row.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e283_age lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt
 lin3e257_measured lin3e284_shelf lin3e289_level lin3e288_profile lin3e313_peel lin3e313_travel lin3e313_stop lin3e313_five lin3e314_clock
 lin3e314_nine.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv currentR small_here output next_cash cntA.
Lemma second_refuses D z Q r :
 due_here (D 0) z Q r ->
 ~due_here (D 1) (over z) (age z Q) (next_cash (D 0) z Q r) ->
 reject_height 2 D z Q r=1.
Proof.
 intros A B. cbn [reject_height].
 rewrite (proj2 (small_iff _ _ _ _) A).
 destruct (small_here (D 1) (over z) (age z Q) (next_cash (D 0) z Q r)) eqn:E.
 - exfalso. exact (B (proj1 (small_iff _ _ _ _) E)).
 - reflexivity.
Qed.
Theorem selected_middle l Rt top c :
 let D:=standard 5 3 3 0 in let z:=delayed 8 1 1 2 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 let r:=currentR 5 8 195 in let ss:=rows_at ds z 195 r out in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 reject_height 2 D z 195 r=1 /\
 oversize rejected_row ss 1 /\
 exists mid dst, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 mid -[tm]->+ dst /\ at_target rejected_row ds ss 1 Rt dst.
Proof.
 intros D z ds out r ss T.
 assert (J:reject_height 2 D z 195 r=1).
 { pose proof (proj1 (proj1 (five_middle l Rt top c T))) as Bad.
   refine (second_refuses _ _ _ _ (proj1 (proj2 (proj2 five_send))) _).
   exact (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Bad H)). }
 split;[exact J|].
 destruct (proj2 (nine l Rt top c T)) as (mid & P & End & Loc).
 unfold D,z,r in J. rewrite J in Loc.
 destruct Loc as [M [dst [[[E _]|Path] A]]];[discriminate|].
 split;[exact M|]. exists mid,dst. exact (conj P (conj End (conj Path A))).
Qed.
End lin3e314_row.

Module lin3e315_join.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e313_column lin3e313_index lin3e313_entry lin3e313_travel lin3e315_cut
 lin3e315_run lin3e314_here.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_limit (x:ldat*Z*nat) h rows ss Rt dst :=
 let '(d,r,n):=x in let j:=first_bad d r n in
 exists ds st t, skipn h rows=d::ds /\ skipn h ss=st::t /\
 length (rsOf st)=n /\ fault d r st j /\
 length (rsOf (remaining st j))=n-j /\
 entered d ds (remaining st j) t (outR d r j) Rt dst.
Lemma row_id (ss:list lst) h st t :
 skipn h ss=st::t -> nth_error ss h=Some st.
Proof.
 revert ss. induction h;intros [|a ss] E;try discriminate.
 - injection E as -> _. reflexivity.
 - exact (IHh ss E).
Qed.
Local Opaque entered fault first_bad outR.
Theorem reach_limit x h rows ss Rt c :
 witnessed x ss h -> located x h rows ss Rt c ->
 exists mid dst, trip h c mid /\ at_target x rows ss h Rt mid /\
 mid -[tm]->* dst /\ at_limit x h rows ss Rt dst.
Proof.
 destruct x as [[d r] n]. intros [L [st [X [A [R B]]]]] [[N _] [mid [P Entry]]].
 pose proof Entry as Y. destruct Y as (ds & u & t & D & E & Start).
 pose proof (row_id ss h u t E) as Z0. rewrite X in Z0. injection Z0 as <-.
 subst n. destruct (reach_fault d ds st t r Rt mid L A R N Start) as [F [dst [Run End]]].
 exists mid,dst. refine (conj P (conj Entry (conj Run _))).
 exists ds,st,t. refine (conj D (conj E (conj eq_refl (conj F (conj _ End))))).
 destruct st as [[[rs G] a] b]. cbn [remaining rsOf fst]. rewrite skipn_length. reflexivity.
Qed.
End lin3e315_join.

Module lin3e315_witness.
Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e259_block
 lin3e221_loop lin3e283_age lin3e283_scheme lin3e283_live lin3e257_measured lin3e287_test lin3e38_k2 lin3e313_peel lin3e313_column.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque next_cash lin3e259_origin.incoming lin3e259_origin.recover lin3e257_budget.betweenD.
Lemma observe n (D:nat->ldat) st t z Q r top h :
 let rows:=D 0::row_tail n D in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 h<=n -> witnessed (target h D z Q r) (st::t) h.
Proof.
 revert n D st t z Q r. induction h as [|h IH];intros n D st t z Q r rows L K T R X H.
 - split;[exact (proj1 L)|]. exists st. refine (conj eq_refl (conj (proj1 T) (conj R _))).
   rewrite <-marker_brief. exact (proj2 (proj2 (proj1 X))).
 - destruct n as [|n];[lia|]. destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 (proj1 X)) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,M in E.
   assert (J:next_cash (D 0) z Q r=u) by exact (proj2 E).
   rewrite <-J in Init. set (D':=fun i=>D (S i)).
   pose proof (IH n D' hi t (over z) (age z Q) (next_cash (D 0) z Q r)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) (proj2 X) (le_S_n _ _ H)) as U.
   assert (Et:forall x0 x1 x2 x3 x4,target (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [target] in (target (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold target at 1;cbv beta iota;reflexivity). subst D'. rewrite <-(Et h D z Q r) in U.
   destruct (target (S h) D z Q r) as [[d x] i]. exact U.
Qed.
Theorem dated_witness k (D:nat->ldat) n N l Rt A z Q top c h :
 let ka:=level n in let r:=currentR ka A Q in
 let rows:=D 0::row_tail k D in let ss:=rows_at rows z Q r top in
 (exists v, D 0=lowD ka v) -> TowD rows ->
 DatedInv n N l Rt rows A z Q top c ->
 h<=k -> witnessed (target h D z Q r) ss h.
Proof.
 intros ka r rows ss [v V] L [X T] H.
 fold ka r ss in X,T. destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 exact (observe k D st t z Q r top h L K (proj1 T) R X H).
Qed.
End lin3e315_witness.

Module lin3e315_nine.
Import lin3r_rules lin3e313_travel.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA at_target.
Lemma trip_one a b : trip 1 a b -> a -[tm]->+ b.
Proof. intros [[H _]|P];[discriminate|exact P]. Qed.
End lin3e315_nine.

Module lin3e316_blocks.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e11_inv lin3e30_carry lin3e257_gate lin3e315_prefix lin3e315_cut lin3e315_run lin3e316_wide
 lin3e316_cross lin3e227_upper lin3e316_place lin3e32_lv2 lin3e259_trail lin3e259_shape lin3e257_budget lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition front_row d r j : lst :=
 (map (outR d r) (seq 0 j),(6*lin3e0_fastphi.LpF (dP d))%N,
  Some (Z.to_N (outR d r j-tollL (dP d))),None).
Definition old_tail d r (v:fields) j : lst :=
 let '(n,G,a,b):=v in (map (trailAt d r) (seq j (n-j)),G,a,b).
Theorem writes_exact d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 j<=length (rsOf st) -> written d r st j=map (outR d r) (seq 0 j).
Proof.
 intros L A F. induction j as [|j IH];intros J;[reflexivity|].
 assert (B:j<=length (rsOf st)) by lia.
 pose proof (proj1 (prefix_exit d st r j L A F B)) as E.
 rewrite seq_S,map_app. cbn [map Nat.add]. rewrite <-(IH B),<-E.
 unfold written,prefix_gaps,gapsOf.
 rewrite (first_more _ _ J),!map_app. cbn [map].
 rewrite lin3e11_inv.trR_snoc. apply trR_split.
Qed.
Theorem two_blocks d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> j<=length (rsOf st) ->
 replacement d r st j=front_row d r j /\
 remaining st j=old_tail d r (brief st) j.
Proof.
 intros L A F J. split.
 - unfold replacement,front_row. rewrite writes_exact by assumption. reflexivity.
 - pose proof (one_exact d r st L A F) as E. rewrite <-E at 1.
   rewrite <-marker_brief in J.
   destruct (brief st) as [[[n G] a] b]. cbn [markers] in J.
   cbn [rebuildOne remaining old_tail].
   replace n with (j+(n-j)) at 1 by lia. rewrite seq_app,map_app,skipn_app.
   rewrite length_map,length_seq,Nat.sub_diag,skipn_all2 by (rewrite length_map,length_seq;lia).
   reflexivity.
Qed.
Theorem prefix_action d st r j :
 LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 j<=length (rsOf st) -> place_guard d r j ->
 forall X, AscV (dP d) X r (incoming_zone d st j) (Z.to_N X)
     [lvOf (dP d) (front_row d r j)].
Proof.
 intros L W A F J T. rewrite <- (proj1 (two_blocks _ _ _ _ L A F J)).
 exact (proj2 (proj2 (partial_place d st r j L W A F J T))).
Qed.
End lin3e316_blocks.

Module lin3e316_truncate.
Import lin3e41_tow lin3e34_tr lin3e20_zone lin3e223_place lin3e255_base lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma truncate_data ds ss e st es ts :
 length ss=length ds ->
 TowD (ds++e::es) -> TInv (ds++e::es) (ss++st::ts) ->
 TowD ds /\ TInv ds ss /\ LvD e /\ InvLd e st.
Proof.
 revert ss. induction ds as [|d ds IH];intros [|s ss] H L I0;try discriminate.
 - exact (conj I (conj I (conj (proj1 L) (proj1 I0)))).
 - injection H as H.
   destruct (IH ss H (proj2 (proj2 L)) (proj2 (proj2 I0))) as (U & V & X).
   split;[|split;[|exact X]].
   + split;[exact (proj1 L)|]. split;[destruct ds;[exact I|exact (proj1 (proj2 L))]|exact U].
   + split;[exact (proj1 I0)|]. split;[|exact V].
     destruct ds,ss;try discriminate;[exact I|exact (proj1 (proj2 I0))].
Qed.
Lemma split_runs d ds s ss e es st ts Rt :
 let lower:=d::ds in let low:=s::ss in
 length ss=length ds -> TowD (lower++e::es) ->
 runsZ (dP d) (zoneT (lower++e::es) (low++st::ts) []) Rt =
 runsZ (dP d) (zoneT lower low [])
   (runsZ (dP e) (zoneT (e::es) (st::ts) []) Rt).
Proof.
 revert d s ss. induction ds as [|f ds IH];intros d s ss lower low H L;
   unfold lower,low;cbn [app zoneT];destruct (lvOf (dP d) s) as [[g a] b];cbn [runsZ].
 - destruct ss;[|discriminate]. cbn [app zoneT]. rewrite (proj1 (proj1 (proj2 L))). reflexivity.
 - destruct ss as [|u ss];[discriminate|]. injection H as H. cbn [app].
   rewrite <- (proj1 (proj1 (proj2 L))).
   exact (f_equal (fun x=>trailRuns g (runsA (dP d) a (runsB (dP d) b x)))
      (IH f u ss H (proj2 (proj2 L)))).
Qed.
Lemma truncate_tower n N k i t l Rt d ds s ss e es st ts c :
 let lower:=d::ds in let low:=s::ss in
 dP d=upperP (level n) -> length ss=length ds -> TowD (lower++e::es) ->
 TowerAt n N k i t l Rt (lower++e::es) (low++st::ts) c ->
 TowerAt n N k i t l (runsZ (dP e) (zoneT (e::es) (st::ts) []) Rt) lower low c.
Proof.
 intros lower low Size Len L [T [A R]].
 split;[exact (proj1 (proj2 (truncate_data lower low e st es ts (f_equal S Len) L T)))|].
 split;[exact A|]. unfold denZ in R |- *. rewrite <-Size in R |- *.
 unfold lower,low. rewrite <- (split_runs d ds s ss e es st ts Rt Len L). exact R.
Qed.
End lin3e316_truncate.

Module lin3e316_turn.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e34_tr lin3e20_zone lin3e316_wide lin3e316_place lin3e316_blocks lin3e299_pay lin3e228_loop
 lin3e223_cycle lin3e227_relay lin3e255_base lin3e255_tick lin3e221_loop lin3e316_relay lin3e316_truncate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition changed e u st j es ts Rt :=
 runsZ (dP e) [lvOf (dP e) (front_row e u j)] (behind e es st ts j Rt).
Theorem truncate_turn n N k i t l Rt a b v tail s ss e es st ts c look u j :
 let ka:=level n in let d:=root ka a b v in let ds:=d::tail in let low:=s::ss in let r:=balanceAt ka i t in
 length ss=length tail -> TowD (ds++e::es) -> wide e -> Firstd e u (rsOf st) ->
 full_payment ds low r (dP e) u -> j<=length (rsOf st) -> place_guard e u j ->
 window ka i t look -> 2*fourMore k<=N -> TowerAt n N k i t l Rt (ds++e::es) (low++st::ts) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l (changed e u st j es ts Rt)
   ds (reset_rows ds low r) dst.
Proof.
 intros ka d ds low r Len D W F Pay J Guard Win Count T.
 destruct (truncate_data ds low e st es ts (f_equal S Len) D (proj1 T)) as (L & _ & Lev & A).
 pose proof (truncate_tower n N k i t l Rt d tail s ss e es st ts c eq_refl Len D T) as Z0.
 rewrite (split_zone e es st ts j Rt) in Z0.
 exact (reply_step n N k i t l (behind e es st ts j Rt) a b v tail s ss c look (dP e) u
    (incoming_zone e st j) [lvOf (dP e) (front_row e u j)] L (f_equal S Len)
    (prefix_action e st u j Lev W A F J Guard) Pay Win Count Z0).
Qed.
End lin3e316_turn.

Module lin3e317_sent.
Import lin3e41_tow lin3e38_up lin3e257_counts lin3e257_free lin3e258_forecast lin3e259_shape lin3e283_scheme lin3e258_scale lin3e259_linked
 lin3e263_rule lin3e283_age lin3e313_peel lin3e314_clock lin3e287_test lin3e288_table lin3e283_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint sent h (D:nat->ldat) z Q r : Prop :=
 match h with
 | 0 => True
 | S j => fullAt Q=true /\ lost z<=Q/4 /\ due_here (D 0) z Q r /\
          sent j (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Local Opaque next_cash due_here canPay small_here Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat
 N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv
 lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Theorem sends n (D:nat->ldat) e st t z Q r top :
 let rows:=D 0::row_tail n D in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform n D -> internal n z Q -> ~canPay rows e z Q r top ->
 sent (reject_height n D z Q r) D z Q r.
Proof.
 revert D st t z Q r. induction n as [|n IH];intros D st t z Q r rows L K T R X G W No.
 - exact I.
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   set (D':=fun i=>D (S i)).
   destruct (G 0 (Nat.lt_0_succ _)) as [V F].
   cbn [reject_height]. destruct (small_here (D 0) z Q r) eqn:A;[|exact I].
   apply small_iff in A.
   pose proof (peel_payment (D 0) (D 1) (row_tail n D') e st hi t z Q r top L K T R X V F) as P.
   cbv zeta in P. destruct (fullAt Q) eqn:B;[|exact (False_rect _ (No (proj2 P (conj A I))))].
   destruct (W B) as [Age J].
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 (proj1 X)) as [C N]. rewrite marker_brief in N. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,N in E.
   assert (Eq:next_cash (D 0) z Q r=u) by exact (proj2 E).
   rewrite <-Eq in Init.
   exact (conj B (conj Age (conj A
      (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r)
       (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
       (initial_first _ _ _ _ _ Ch Init) (proj2 X)
       (fun i H0=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H0)) J
       (fun Y=>No (proj2 P (conj A (conj Age Y)))))))).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End lin3e317_sent.

Module lin3e317_prefix.
Import lin3e41_tow lin3e38_up lin3e299_pay lin3e259_shape lin3e283_scheme lin3e263_tick lin3e258_scale lin3e263_rule lin3e281_clear lin3e283_age
 lin3e313_peel lin3e313_column lin3e287_test lin3e288_table lin3e317_sent lin3e317_one.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint last_reset h (D:nat->ldat) z Q r :=
 match h with
 | 0=>carry_top (D 0) z Q r
 | S k=>last_reset k (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Definition cash h D z Q r := snd (fst (target h D z Q r)).
Definition amount h D z Q r := snd (target h D z Q r).
Local Opaque next_cash lin3e273_local.payable lin3e257_budget.betweenD lin3e258_forecast.forecast fullAt age.
Local Lemma target_S h D z Q r : target (S h) D z Q r=target h (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r).
Proof. transitivity (ltac:(let t:=eval unfold target in target in exact t) (S h) D z Q r);reflexivity. Qed.
Local Lemma reset_S h D z Q r : last_reset (S h) D z Q r=last_reset h (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r).
Proof. transitivity (ltac:(let t:=eval unfold last_reset in last_reset in exact t) (S h) D z Q r);reflexivity. Qed.
Theorem paid_prefix h (D:nat->ldat) es s ss st t z Q r top :
 let ds:=D 0::row_tail h D in let low:=s::ss in let e:=D (S h) in
 let rows:=ds++e::es in let all:=low++st::t in let u:=cash (S h) D z Q r in
 length ss=h -> TowD rows -> fixedClass (D 0) -> TInv rows all ->
 Firstd (D 0) r (rsOf s) -> scheduled rows all z Q top ->
 uniform (S h) D -> sent (S h) D z Q r ->
 Firstd e u (rsOf st) /\ length (rsOf st)=amount (S h) D z Q r /\
 full_payment ds low r (dP e) u /\
 scheduled ds (reset_rows ds low r) z (Q+1) (last_reset h D z Q r).
Proof.
 revert D s ss z Q r. induction h as [|h IH];intros D s ss z Q r ds low e rows all u Len L K T R X G [B [Y [Due Send]]];
 destruct ss as [|a ss];try discriminate;
 destruct (G 0 (Nat.lt_0_succ _)) as [V F];
 pose proof (proj1 (proj2 L)) as Ch.
 - destruct (send_one (D 0) e es s st t z Q r top L K T R X V F B Due)
    as (Next & Pay & Eq & Out).
   split;[exact Next|]. split.
   + rewrite <-marker_brief. exact (proj2 (proj2 (proj1 (proj2 X)))).
   + pose proof (proj1 X) as A.
     destruct (full_form _ _ _ A B) as (rs & H & g & gf & ->).
     split;[exact (conj Pay (conj (proj1 Ch) (eq_sym Eq)))|].
     split;[exact (dated_reset _ _ _ _ _ _ _ _ A)|].
     split;[reflexivity|exact (eq_trans (empty_fields _ _ _ _) Out)].
 - injection Len as Len. set (D':=fun i=>D (S i)).
   destruct (send_one (D 0) (D 1) (row_tail h D'++e::es) s a (ss++st::t) z Q r top L K T R X V F B Due)
    as (Next & Pay & Eq & Out).
   destruct (IH D' a ss (over z) (age z Q) (next_cash (D 0) z Q r) Len
      (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T)) Next (proj2 X)
      (fun i H0=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H0)) Send) as (R' & M & P & S0).
   unfold u,cash,amount in *. rewrite target_S,reset_S.
   refine (conj R' (conj M _)).
   pose proof (proj1 X) as A.
   destruct (full_form _ _ _ A B) as (rs & H & g & gf & ->).
   rewrite <-Eq in P,S0 |- *.
   split;[exact (conj Pay P)|]. split;[exact (dated_reset _ _ _ _ _ _ _ _ A)|].
   rewrite (age_full z Q B Y). exact S0.
Qed.
End lin3e317_prefix.

Module lin3e317_split.
Import lin3e41_tow lin3e34_tr lin3e257_gate lin3e228_loop lin3e221_loop lin3e259_block lin3e283_live lin3e263_age lin3e257_measured lin3e283_age
 lin3e313_peel lin3e287_test lin3e287_orbit lin3e310_payment lin3e310_span lin3e283_request lin3e137_cnt lin3e257_jump.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma tail_count h D : length (row_tail h D)=h.
Proof. revert D. induction h;intros D;[reflexivity|exact (f_equal S (IHh _))]. Qed.
Lemma tail_parts m h D : S h<=m ->
 exists es, row_tail m D=row_tail h D++D (S h)::es.
Proof.
 revert m D. induction h;intros [|m] D H;try (exfalso;lia).
 - eexists. reflexivity.
 - destruct (IHh m (fun i=>D (S i)) ltac:(lia)) as [es E].
   exists es. exact (f_equal (cons (D 1)) E).
Qed.
Lemma state_parts h (ss:list lst) : h<length ss ->
 exists a s t, length a=h /\ ss=a++s::t.
Proof.
 revert ss. induction h;intros [|x ss] H;try (exfalso;cbn in H;lia).
 - exists (@nil lst),x,ss. split;reflexivity.
 - destruct (IHh ss (proj2 (Nat.succ_lt_mono _ _) H)) as (a & s & t & E & ->).
   exists (x::a),s,t. split;[exact (f_equal S E)|reflexivity].
Qed.
Local Opaque currentR DatedInv.
Theorem paid_window n irr l Rt tail v A b m s Q top c :
 let z:=delayed A b m s in let ka:=level n in let d:=lowD ka v in
 let N:=cntA (S n) irr in
 5<=ka -> 2<=A -> LvD d -> due_here d z Q (currentR ka A Q) ->
 DatedInv n N l Rt (d::tail) A z Q top c ->
 window ka (indexAt A Q) (waitingAt A Q) 2 /\ 2*pairsAt A (Q+1)<=N.
Proof.
 intros z ka d N K B L R T.
 destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
 refine (root_block n irr A Q 1 v 1 b B E H (le_n _) (or_intror K) _).
 intros _. change (outR d (affineAt d (currentR ka A Q) 0)
       (countAt (source z) (Q+0))<=dM d)%Z.
 rewrite Nat.add_0_r,affine_zero by exact L. exact R.
Qed.
End lin3e317_split.

Module lin3e317_dated.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e316_wide lin3e316_place lin3e223_cycle lin3e227_relay lin3e221_loop lin3e259_block lin3e283_scheme
 lin3e283_live lin3e316_truncate lin3e316_turn lin3e257_measured lin3e258_scale lin3e287_test lin3e288_table lin3e317_sent lin3e317_prefix lin3e38_k2
 lin3e283_request lin3e137_cnt lin3e317_split.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition guard_at h D z Q r j :=
 wide (D h) /\ j<=amount h D z Q r /\ place_guard (D h) (cash h D z Q r) j.
Definition returned n N l Rt m D A z Q top c h j :=
 let ds:=D 0::row_tail m D in let r:=currentR (level n) A Q in
 let states:=rows_at ds z Q r top in
 exists es low st ts dst,
 row_tail m D=row_tail h D++D (S h)::es /\ length low=S h /\
 states=low++st::ts /\ length (rsOf st)=amount (S h) D z Q r /\
 c -[tm]->+ dst /\
 DatedInv n N l (changed (D (S h)) (cash (S h) D z Q r) st j es ts Rt)
    (D 0::row_tail h D) A z (Q+1) (last_reset h D z Q r) dst.
Local Opaque rows_at scheduled TInv lin3e228_free.Aligned balanceAt place_guard cash amount last_reset.
Theorem dated_place n irr l Rt m D v A b g y Q top c h j :
 let ka:=level n in let z:=delayed A b g y in let N:=cntA (S n) irr in
 let ds:=D 0::row_tail m D in let r:=currentR ka A Q in
 5<=ka -> 2<=A -> D 0=lowD ka v -> S h<=m ->
 TowD ds -> uniform m D -> sent (S h) D z Q r -> guard_at (S h) D z Q r j ->
 DatedInv n N l Rt ds A z Q top c ->
 returned n N l Rt m D A z Q top c h j.
Proof.
 intros ka z N ds r K B E Bound L G Send (W & J & Guard) H.
 pose proof (proj1 L) as LV. pose proof (proj1 (proj2 (proj2 Send))) as Due.
 unfold ds in H. rewrite E in LV,Due,H.
 destruct (paid_window n irr l Rt (row_tail m D) v A b g y Q top c K B LV Due H) as [Win Count].
 rewrite <-E in H.
 assert (P:pairsAt A (Q+1)=fourMore (pairsAt A Q)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight (indexAt A Q)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra (waitingAt A Q)) by (unfold waitingAt,twoExtra;lia).
 rewrite P in Count.
 unfold DatedInv in H. unfold returned. cbv zeta. fold ka r ds in H |- *.
 destruct H as [X U]. destruct (rows_at ds z Q r top) as [|s t];[contradiction|].
 pose proof (schedule_length _ _ _ _ _ X) as Len. unfold ds in Len.
 cbn [length] in Len. rewrite tail_count in Len.
 destruct (state_parts h t ltac:(lia)) as (ss & st & ts & Len0 & ->).
 destruct (tail_parts m h D Bound) as [es Split].
 unfold ds in L,X,U. rewrite Split in L,X,U.
 assert (F:Firstd (D 0) r (rsOf s)).
 { rewrite E in U |- *. exact (proj2 (proj1 (proj2 U))). }
 assert (K0:fixedClass (D 0)).
 { rewrite E. exact (hres2_K ka ltac:(lia)). }
 destruct (paid_prefix h D es s ss st ts z Q r top Len0 L K0 (proj1 U) F X
   (fun i H0=>G i (Nat.lt_le_trans _ _ _ H0 Bound)) Send) as (First & M & Pay & Next).
 rewrite <-M in J.
 assert (Size:length ss=length (row_tail h D)) by (rewrite tail_count;exact Len0).
 pose proof (proj1 (truncate_data (D 0::row_tail h D) (s::ss) (D (S h)) st es ts
     (f_equal S Size) L (proj1 U))) as LD.
 rewrite E in LD,L,U,Pay,Next.
 destruct (truncate_turn n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
   (ka+5) (ka+6) v (row_tail h D) s ss (D (S h)) es st ts c 2 (cash (S h) D z Q r) j
   Size L W First Pay J Guard Win Count U) as (dst & Path & Post).
 exists es,(s::ss),st,ts,dst.
 refine (conj Split (conj (f_equal S Len0) (conj eq_refl (conj M (conj Path _))))).
 rewrite E. refine (enter_dated n N l _ (ka+5) (ka+6) v _ _ A z (Q+1) _ dst LD Next _).
 rewrite P,I1,T1. exact Post.
Qed.
End lin3e317_dated.

Module lin3e317_miss.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e258_scale lin3e314_clock
 lin3e287_test lin3e288_table lin3e283_test lin3e317_sent lin3e38_k2 lin3e310_payment lin3e310_span lin3e283_request lin3e137_cnt lin3e317_dated
 lin3e314_miss lin3e314_root lin3e312_block lin3e312_charge lin3e312_dates lin3e312_root lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile
 lin3e287_level lin3e309_link lin3e255_run lin3e284_period lin3e284_flow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt output block_prices reject_height canPay.
Lemma dated_sends k D v e n N l Rt A z Q top c :
 let ka:=level n in let r:=currentR ka A Q in let rows:=D 0::row_tail k D in
 D 0=lowD ka v -> TowD rows -> uniform k D ->
 internal k z Q -> ~canPay rows e z Q r top ->
 DatedInv n N l Rt rows A z Q top c ->
 sent (reject_height k D z Q r) D z Q r.
Proof.
 intros ka r rows V L G U N0 [X T].
 fold ka r in X,T. destruct (rows_at rows z Q r top) as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 exact (sends k D e st t z Q r top L K (proj1 T) R X G U N0).
Qed.
Theorem return_at_miss n irr l Rt v x u y a j w A b m k top c q mid h cut :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 5<=ka -> 2<=A -> S q<cycle_length m -> uniform (S m) D ->
 block_prices ka A b m Q q -> ~block_prices ka A b m Q (S q) ->
 DatedInv n N l Rt ds A z Q top c ->
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in
 DatedInv n N l Rt ds A z (Q+q) out mid ->
 reject_height (S m) D z (Q+q) r=S h -> S h<=S m ->
 guard_at (S h) D z (Q+q) r cut ->
 returned n N l Rt (S m) D A z (Q+q) out mid h cut.
Proof.
 intros ka N d f p ds z Q D K B U G Good Bad T out r End Eq Bound Guard.
 assert (Lo:q<cycle_length m) by lia.
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as Budget.
 pose proof (entry_count b m k) as M.
 pose proof (shelf_ok n irr Q A b a j w v x u y m M Budget) as L.
 assert (No:~canPay ds (p m) z (Q+q) r out).
 { intro P. destruct (G 0 (Nat.lt_0_succ _)) as [W F].
   pose proof (root_payment n N l Rt v f (map p (seq 0 m)) (p m) A z (Q+q) out mid L W F End P) as R.
   destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
   pose proof (proj2 (root_date ka A Q q v 1 b ltac:(clear -K;lia) B E) (due_root ka v A b m (S k) (Q+q) R)) as Fit.
   pose proof (proj1 (root_block n irr A Q (S q) v 1 b B E H (Nat.lt_0_succ _)
     (or_intror K) Fit)) as Win.
   pose proof (window_shrink _ _ _ _ (q-1+2) Win ltac:(lia) ltac:(lia)) as W0.
   destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c q B Lo G W0 T) as [I O].
   destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c (S q) B U G Win T) as [J _].
   pose proof (last_charge q ka ds (p m) A z Q top (proj2 I Good)
     (fun C=>Bad (proj1 J C))) as Miss.
   assert (Fld:fields q ka ds (p m) A z Q top=out) by exact (O Good).
   rewrite Fld in Miss. exact (Miss P). }
 assert (S0:D 0::row_tail (S m) D=ds).
 { unfold D,table_at. rewrite profile_tail. reflexivity. }
 change (TowD ds) in L. rewrite <-S0 in End,No,L.
 refine (dated_place n irr l Rt (S m) D v A b m (S k) (Q+q) out mid h cut
    K B eq_refl Bound L G _ Guard End).
 rewrite <-Eq.
 exact (dated_sends (S m) D v (p m) n N l Rt A z (Q+q) out mid eq_refl L G
    (before_end _ _ _ _ (aligned_cycle A b m (S k) (S q) U)) No End).
Qed.
End lin3e317_miss.

Module lin3e318_path.
Import lin3r_rules lin3r_round lin3e41_tow lin3e38_up lin3e9_inv lin3e40_cross lin3e257_gate lin3e315_prefix lin3e315_cut lin3e316_wide lin3e316_cross
 lin3e313_entry lin3e313_column lin3e313_travel lin3e314_here lin3e315_join lin3e315_run lin3e318_three lin3e318_probe lin3e318_select.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem reach_choice d ds st t r Rt c :
 let j:=choice d r (length (rsOf st)) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> dM d<outR d r (length (rsOf st)) ->
 wide d -> rapid d -> entered d ds st t r Rt c ->
 decision d r (length (rsOf st)) /\
 exists dst, c -[tm]->* dst /\ entered d ds (remaining st j) t (outR d r j) Rt dst.
Proof.
 intros j D A F N W H0 (l & s & m & G & S0 & R & ->).
 pose proof (decide_place d st r D A F H0 N) as Z0. split;[exact Z0|].
 destruct Z0 as (_ & B & Ext & _).
 pose proof (proj1 (wide_prefix d st r j D W A F B Ext)) as V.
 pose proof (proj1 (prefix_exit _ _ _ j D A F B)) as E.
 destruct D as (HP & _ & (Hok & Hr & He) & _).
 rewrite <-R in V.
 destruct (crossU_run (dcl d) (dP d) Hok Hr ltac:(clear -He;lia) ltac:(clear -HP;lia)
   (prefix_gaps d st j) s m G S0 V) as (Bs & u & n & (_ & H & Path) & X & _).
 rewrite R,E in X. rewrite (den_prefix d ds st t j Rt).
 eexists. split;[exact (Path l _)|].
 exists (ls l (btoks Bs)),u,n,(geOf (dcl d) G (prefix_gaps d st j)).
 exact (conj H (conj X eq_refl)).
Qed.
Local Open Scope nat_scope.
Definition at_choice d r n h rows ss Rt dst :=
 let j:=choice d r n in
 exists ds st t, skipn h rows=d::ds /\ skipn h ss=st::t /\
 length (rsOf st)=n /\ length (rsOf (remaining st j))=n-j /\
 entered d ds (remaining st j) t (outR d r j) Rt dst.
Local Opaque entered decision outR choice.
Theorem reach_decision d r n h rows ss Rt c :
 witnessed (d,r,n) ss h -> located (d,r,n) h rows ss Rt c -> wide d -> rapid d ->
 decision d r n /\
 exists mid dst, trip h c mid /\ at_target (d,r,n) rows ss h Rt mid /\
 mid -[tm]->* dst /\ at_choice d r n h rows ss Rt dst.
Proof.
 intros [L [st [X [A [R B]]]]] [[N _] [mid [P Entry]]] W G.
 pose proof Entry as Y. destruct Y as (ds & u & t & D & E & Start).
 pose proof (row_id ss h u t E) as Z0. rewrite X in Z0. injection Z0 as <-.
 subst n. destruct (reach_choice d ds st t r Rt mid L A R N W G Start) as [F [dst [Run End]]].
 split;[exact F|]. exists mid,dst. refine (conj P (conj Entry (conj Run _))).
 exists ds,st,t. refine (conj D (conj E (conj eq_refl (conj _ End)))).
 destruct st as [[[rs G0] a] b]. cbn [remaining rsOf fst]. rewrite skipn_length. reflexivity.
Qed.
End lin3e318_path.

Module lin3e318_result.
Import lin3r_rules lin3e41_tow lin3e257_gate lin3e316_wide lin3e227_upper lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured
 lin3e283_age lin3e313_peel lin3e313_column lin3e287_test lin3e317_prefix lin3e317_dated lin3e313_travel lin3e314_here lin3e318_three lin3e318_probe
 lin3e315_witness lin3e318_select lin3e318_path.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Lemma target_S h D z Q r : target (S h) D z Q r=target h (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r).
Proof. transitivity (ltac:(let t:=eval unfold target in target in exact t) (S h) D z Q r);reflexivity. Qed.
Lemma target_row h D z Q r :
 target h D z Q r=(D h,cash h D z Q r,amount h D z Q r).
Proof.
 revert D z Q r. induction h;intros D z Q r;[reflexivity|].
 unfold cash,amount in *. rewrite target_S. apply IHh.
Qed.
Definition resolution n N l Rt m D A z Q top c h :=
 let r:=currentR (level n) A Q in let rows:=D 0::row_tail m D in
 let ss:=rows_at rows z Q r top in
 let d:=D h in let u:=cash h D z Q r in let b:=amount h D z Q r in
 let j:=choice d u b in
 wide d -> rapid d ->
 decision d u b /\
 (exists mid dst, trip h c mid /\ at_target (d,u,b) rows ss h Rt mid /\
   mid -[tm]->* dst /\ at_choice d u b h rows ss Rt dst) /\
 (forall g, h=S g -> (tollL (dP d)<=outR d u j)%Z ->
    returned n N l Rt m D A z Q top c g j).
Local Opaque currentR DatedInv returned choice outR located.
Theorem resolve n N l Rt m D v A z Q top c h :
 let r:=currentR (level n) A Q in let rows:=D 0::row_tail m D in
 let ss:=rows_at rows z Q r top in
 D 0=lowD (level n) v -> TowD rows ->
 DatedInv n N l Rt rows A z Q top c -> h<=m ->
 located (target h D z Q r) h rows ss Rt c ->
 (forall g cut, h=S g -> guard_at h D z Q r cut ->
   returned n N l Rt m D A z Q top c g cut) ->
 resolution n N l Rt m D A z Q top c h.
Proof.
 intros r rows ss V L T B At Step.
 pose proof (dated_witness m D n N l Rt A z Q top c h (ex_intro _ v V) L T B) as E.
 fold r rows ss in E. rewrite target_row in At,E.
 unfold resolution. cbv zeta. fold r rows ss. intros W H.
 destruct (reach_decision _ _ _ _ _ _ _ _ E At W H) as [Dec Path].
 refine (conj Dec (conj Path _)). intros g Eq Toll.
 destruct Dec as (_ & J & Ext & _).
 exact (Step g _ Eq (conj W (conj J (conj Ext Toll)))).
Qed.
End lin3e318_result.
