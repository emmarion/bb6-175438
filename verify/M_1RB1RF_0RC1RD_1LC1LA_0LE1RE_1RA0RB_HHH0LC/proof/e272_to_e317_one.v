(* 21 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e227_to_e610_mature e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_h81_walk e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e261_to_e355_merge e264_to_e297_weight e267_to_e581_range e272_to_e501_sheet
 e27_to_e28_merge e27_to_e38_up e28_to_e272_landing e292_account_to_send e292_to_e348_band e292_to_e624_price e293_to_e347_tail e305_to_e312_root
 e30_to_e40_chk e313_entry_to_entry e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e272_lift.
Import lin3e9_inv lin3e28_crit lin3e267_law lin3e251_deposit lin3e272_gate lin3e229_window lin3e246_five lin3e272_suffix.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Definition frozenLifts n h k T :=
 forall a,(a<4)%N ->
 frozenGate n h (S h) k
   (Z.to_N ((5*T+19) mod mZ h)+a*4^N.of_nat (S h))=true.
Lemma apply_lifts n h k T Y :
 0<=Y -> frozenLifts n h k T -> Y mod mZ h=(5*T+19) mod mZ h ->
 frozenGate n h (S h) k (Z.to_N Y mod 4^N.of_nat (S (S h)))=true.
Proof.
 intros P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S h)=Z.to_N ((5*T+19) mod mZ h))%N).
 { rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S h))) with (N.of_nat (S h)) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S h))%N (Z.to_N Y) _ ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
Definition contactWidth ka:=(2*S (front4 ka)+2)%nat.
Lemma width_five : N.of_nat (contactWidth 5)=2009428%N.
Proof.
 pose proof child_size5 as H. change (N.of_nat (S (front4 5))=1004713%N) in H.
 unfold contactWidth. rewrite Nat2N.inj_add,Nat2N.inj_mul,H. reflexivity.
Qed.
Lemma lifts_at_five : frozenLifts (contactWidth 5) (5+9) 0 (target 5 1).
Proof.
 intros a H. unfold frozenGate,freezeB,crB4,crB. rewrite width_five.
 assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
End lin3e272_lift.

Module lin3e288_profile.
Import lin3e35_kap lin3e41_tow lin3e38_lvl lin3e268_profile lin3e257_measured lin3e262_seed lin3e42_fast lin3e229_window lin3e20_zone lin3e288_lifts
 lin3e288_class lin3e287_level lin3e245_window lin3e288_table lin3e37_winc.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition standard ka v y w :=
 table_at ka v (ka+7) (ka+8) y (ka+9) (ka+10) w.
Lemma standard_shape ka v y w i :
 let d:=standard ka v y w i in
 dP d=PL ka (S i) /\ dh d=ka+5+2*i /\ djc d=S (dh d).
Proof.
 intros d. unfold d,standard,table_at,profile.
 destruct i as [|[|i]].
 - change (PL ka 1=PL ka 1 /\ ka+5=ka+5+2*0 /\ ka+6=S (ka+5)). lia.
 - change (PL ka 2=PL ka 2 /\ ka+7=ka+5+2*1 /\ ka+8=S (ka+7)). lia.
 - rewrite higher_size. split;[reflexivity|].
   destruct i as [|[|i]].
   + change (ka+9=ka+5+2*2 /\ ka+10=S (ka+9)). lia.
   + change (ka+11=ka+5+2*3 /\ ka+12=S (ka+11)). lia.
   + change (width ka (S (S i))=ka+5+2*S (S (S (S i))) /\
       S (width ka (S (S i)))=S (width ka (S (S i)))). unfold width. lia.
Qed.
Lemma standard_room ka i :
 3<=ka -> S (ka+5+2*i)<=PL ka (S i).
Proof.
 intro K. induction i as [|i IH].
 - change (S (ka+5+2*0)<=Pnx (PK ka)).
   unfold Pnx. pose proof (P_ka ka K). lia.
 - change (S (ka+5+2*S i)<=Pnx (PL ka (S i))). unfold Pnx. lia.
Qed.
Theorem standard_regular ka v y w i :
 3<=ka -> regular (standard ka v y w i).
Proof.
 intro K. destruct (standard_shape ka v y w i) as (P & H & J).
 unfold regular. rewrite P. split;[exact (regA_PL ka _ K)|].
 split;[rewrite H;exact (standard_room ka i K)|exact J].
Qed.
Lemma root_gates ka v : lifts ka v -> gates (lowD ka v).
Proof. intros L a A. apply orb_true_iff. left. exact (L a A). Qed.
Lemma middle_gates ka y : lifts3 ka y -> gates (middle ka y).
Proof. intros L a A. apply orb_true_iff. left. exact (L a A). Qed.
Theorem standard_uniform ka v y w n :
 3<=ka -> lifts ka v -> lifts3 ka y ->
 (forall i,S (S i)<n -> gates (higher ka (ka+9) (ka+10) w i)) ->
 uniform n (standard ka v y w).
Proof.
 intros K R M H i I0. split;[exact (standard_regular _ _ _ _ _ K)|].
 destruct i as [|[|i]].
 - exact (root_gates ka v R).
 - exact (middle_gates ka y M).
 - exact (H i I0).
Qed.
End lin3e288_profile.

Module lin3e288_higher.
Import lin3e35_kap lin3e41_tow lin3e41_fin lin3e38_lvl lin3e229_hit lin3e39_inst lin3e268_profile lin3e272_lift lin3e229_window lin3e9_inv
 lin3e288_lifts lin3e245_window lin3e288_table lin3e40_w3 lin3e40_w4 lin3e272_residue lin3e288_profile lin3e267_class lin3e267_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque cT PL hitY target mZ hitValue hitCost.
Theorem higher_residue ka w i :
 (3<=ka)%nat -> (2*S (width ka i)<=PbK ka)%nat ->
 (width ka i<=PL ka 2)%nat ->
 baseY (higher ka (ka+9) (ka+10) w i)=
 (5*target ka (S i)+19) mod mZ (width ka i).
Proof.
 intros K L H.
 set (d:=higher ka (ka+9) (ka+10) w i).
 set (b:=cT ka (S (S i))).
 assert (W:(S (dh d)<=dP d)%nat).
 { exact (proj1 (proj2 (standard_regular ka 0 0 w (S (S i)) K))). }
 assert (J:dh d=width ka i).
 { unfold d,width. destruct i as [|[|i]];[change ((ka+9)%nat=(ka+9+2*0)%nat)|
   change ((ka+11)%nat=(ka+9+2*1)%nat)|reflexivity];lia. }
 assert (B:b mod mZ (dh d)=dc d).
 { unfold b,d. destruct i as [|[|i]];
   cbv [higher d4K d5K descriptor dc dh lin3e267_law.residue c4h];reflexivity. }
 rewrite <- (residueY d b b 0 W B B),J.
 pose proof (collision_residue ka (S i) (width ka i) b b 0 K L H eq_refl eq_refl) as T.
 rewrite hit_closed in T by exact (regPL ka _ K).
 unfold d. rewrite higher_size. exact T.
Qed.
Local Open Scope nat_scope.
Theorem upper_gates ka w i :
 3<=ka -> 2*S (width ka i)<=PbK ka -> width ka i<=PL ka 2 ->
 let d:=higher ka (ka+9) (ka+10) w i in
 frozenLifts (2*S (dP d)+2) (width ka i) (dkk d) (target ka (S i)) ->
 gates d.
Proof.
 intros K L H d F a A. apply orb_true_iff. right.
 assert (E:dh d=width ka i /\ dkc d=width ka i /\ djc d=S (width ka i)).
 { unfold d. destruct i as [|[|i]].
   - change (ka+9=width ka 0 /\ ka+9=width ka 0 /\ ka+10=S (width ka 0)). unfold width. lia.
   - change (ka+11=width ka 1 /\ ka+11=width ka 1 /\ ka+12=S (width ka 1)). unfold width. lia.
   - repeat split;reflexivity. }
 destruct E as [E [J R]]. rewrite E,J,R. unfold d.
 rewrite higher_residue by assumption. exact (F a A).
Qed.
Theorem three_rows_five : uniform 3 (standard 5 3 3 0).
Proof.
 apply standard_uniform;[lia|exact four_lifts|exact front_lifts|].
 intros i I0. replace i with 0 by lia.
 apply upper_gates;[lia| | |exact lifts_at_five].
 - replace (width 5 0) with (5+9) by reflexivity. exact (Hj9 5 ltac:(lia)).
 - replace (width 5 0) with (5+9) by reflexivity. pose proof (P3_ka 5 ltac:(lia)). lia.
Qed.
End lin3e288_higher.

Module lin3e288_level.
Import lin3e259_block lin3e283_request lin3e284_period lin3e287_level lin3e288_table.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition level_checks ka v x u y a j w A b m top :=
 let Q:=16*b+cycle_length m in
 checks_at (S m) (table_at ka v x u y a j w) (delayed A b m 1) Q (currentR ka A Q) top.
Local Opaque lin3e268_profile.higher checks_at lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges lin3e285_index.history
 lin3e285_index.payable_at lin3e41_tow.TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed lin3e41_tow.TInv
 lin3e257_budget.betweenD lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e137_cnt.cntA.
End lin3e288_level.

Module lin3e289_split.
Import lin3e263_rule lin3e283_age lin3e283_test lin3e285_index lin3e285_group.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e259_origin.recover history.
Lemma history_any d f ds e z Q F top q :
 ready_date z Q ->
 history q (d::f::ds) e z Q F top=
 history (q/4) (f::ds) e (over z) (age z Q) (pass_up d z Q F) top.
Proof.
 intro L. rewrite (Nat.div_mod q 4 ltac:(lia)) at 1.
 rewrite skip_history by (destruct L;try lia;apply Nat.mod_upper_bound;lia).
 exact (visit_history _ _ _ _ _ _ _ _ _ L).
Qed.
Theorem split_any q d f ds e z Q F top :
 ready_date z Q ->
 (payable_at q (d::f::ds) e z Q F top <->
 lower_cost q d z Q F /\
 payable_at (q/4) (f::ds) e (over z) (age z Q) (pass_up d z Q F) top).
Proof.
 intro L. pose proof (Nat.div_mod q 4 ltac:(lia)). pose proof (Nat.mod_upper_bound q 4 ltac:(lia)). split.
 - intro C. split;intros i I0.
   + exact (proj1 (C i I0)).
   + exact (proj2 (proj1 (fourth_at d f ds e z Q F top i L) (C (4*i+3) ltac:(lia)))).
 - intros [C U] i I0.
   pose proof (Nat.div_mod i 4 ltac:(lia)) as M.
   pose proof (Nat.mod_upper_bound i 4 ltac:(lia)) as B.
   destruct (Nat.eq_dec (i mod 4) 3) as [E|E].
   + assert (G:i=4*(i/4)+3) by lia. rewrite G.
     apply (proj2 (fourth_at d f ds e z Q F top (i/4) L)).
     split;[apply C|apply U];[lia|apply Nat.div_le_lower_bound;lia].
   + assert (A:fullAt (Q+i)=false).
     { unfold fullAt. rewrite M at 1. rewrite clock_position by (destruct L;lia).
       apply Nat.eqb_neq. exact E. }
     cbn [canPay]. rewrite A. exact (conj (C i I0) I).
Qed.
End lin3e289_split.

Module lin3e289_cost.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e257_counts lin3e283_age lin3e283_scheme lin3e259_compute lin3e285_index lin3e287_feed lin3e287_test lin3e289_split lin3e288_table lin3e289_top
 lin3e289_lower.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque forecast lin3e259_origin.incoming lin3e259_origin.recover lin3e289_part.partial lin3e289_part.maximum affine_feed.
Theorem prefix_cost n (D:nat->ldat) z Q r F v s t q :
 let ds:=D 0::row_tail n D in let e:=D (S n) in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> synced n z Q q -> uniform n D ->
 affine_feed q (D 0) r F ->
 (payable_at q ds e z Q F v <-> cost_at n D z Q r v q) /\
 (cost_at n D z Q r v q -> history q ds e z Q F v=result_at n D z Q r v q).
Proof.
 revert D z Q r F s t q. induction n as [|n IH];intros D z Q r F s t q ds e L K T R X W G A.
 - destruct X as [B [Y Z0]]. subst v.
   destruct (top_partial (D 0) e z Q r F (brief s) q (proj1 L)
    (proj1 (proj2 B)) (input_nonneg _ _ _ (proj1 L) (proj1 T) R) A W)
    as [P E]. exact (conj P (fun _=>E)).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 (proj1 W)).
   cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct (G 0 ltac:(lia)) as [V Y].
   destruct (lower_partial (D 0) (D 1) s r u z Q q F
     (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V Y A)
     as [P Feed].
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u (pass_up (D 0) z Q F) b t (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) (fun i H=>G (S i) ltac:(lia))) as Next.
   unfold ds. cbn [row_tail cost_at result_at]. rewrite (proj1 E),(proj2 E).
   rewrite split_any,history_any by exact (proj1 W). rewrite P. split.
   + apply dependent_pair_iff. intro Paid. exact (proj1 (Next (Feed Paid))).
   + intros [Paid Rest]. exact (proj2 (Next (Feed Paid)) Rest).
Qed.
End lin3e289_cost.

Module lin3e289_level.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e228_loop lin3e38_k2 lin3e264_layout lin3e283_scheme lin3e283_live
 lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_flow lin3e285_index lin3e287_level lin3e288_table
 lin3e289_lower lin3e289_cost.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition cost ka v x u y a j w A b m s Q top q :=
 cost_at (S m) (table_at ka v x u y a j w) (delayed A b m s) Q (currentR ka A Q) top q.
Definition output ka v x u y a j w A b m s Q top q :=
 result_at (S m) (table_at ka v x u y a j w) (delayed A b m s) Q (currentR ka A Q) top q.
Local Opaque higher cost_at result_at fields lin3e227_relay.balanceAt charges history payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass
 lin3e287_feed.affine_feed TInv lin3e257_budget.betweenD rows_at scheduled cntA.
Theorem cost_equivalence n irr l Rt v x u y a j w A b m s Q top c look q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> m<=extraCount b Q ->
 synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (charges q ka ds (p m) A z Q top <-> cost ka v x u y a j w A b m s Q top q) /\
 (cost ka v x u y a j w A b m s Q top q ->
   fields q ka ds (p m) A z Q top=output ka v x u y a j w A b m s Q top q).
Proof.
 intros ka N d f p ds z B M W G0 V J [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 pose proof (initial_feed ka v A Q look q ltac:(unfold ka,level;lia) B V) as F.
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 pose proof (prefix_cost (S m) (profile d f p) z Q (currentR ka A Q) (feed ka A Q) top st t q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D). specialize (G (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 T)).
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 specialize (G Head X W G0 F).
 rewrite <-root_charges,<-root_history. exact G.
Qed.
End lin3e289_level.

Module lin3e289_bridge.
Import lin3e41_fin lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e264_step lin3e255_run lin3e264_forecast lin3e283_live
 lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e273_turn lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower
 lin3e289_level lin3e289_zero.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque cost output lin3e284_flow.charges lin3e284_flow.fields fees predict cntA higher DatedInv.
Theorem compact_cost n irr l Rt v x u y a j w A b m Q top c look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> extraCount b Q=m -> extraCount b (Q+i)=m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> compactInv n N l Rt d f p A b Q top c ->
 (fees i ka d f p A b Q top <-> cost ka v x u y a j w A b m 0 Q top i) /\
 (cost ka v x u y a j w A b m 0 Q top i ->
   predict i ka d f p A b Q top=output ka v x u y a j w A b m 0 Q top i).
Proof.
 intros ka N d f p B C E Y G L W J T.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m (Nat.eq_le_incl _ _ (eq_sym C)) Bound) as D.
 unfold compactInv,layout in T. rewrite C in T.
 assert (Start:DatedInv n N l Rt (shelf d f p m) A (delayed A b m 0) Q top c).
 { refine (start_clock n N l Rt (ka+5) (ka+6) v (f::map p (seq 0 m))
     A 1 b Q top c (S m) 0 _ D T).
   cbn [length]. rewrite length_map,length_seq. lia. }
 assert (Win:window ka (indexAt A Q) (waitingAt A Q) (i-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 rewrite <-(same_cost i ka d f p A b m Q top C E),<-(same_fields i ka d f p A b m Q top C E).
 exact (cost_equivalence n irr l Rt v x u y a j w A b m 0 Q top c look i
    B (Nat.eq_le_incl _ _ (eq_sym C)) Y G Win Bound Start).
Qed.
End lin3e289_bridge.

Module lin3e294_prefix.
Import lin3e259_block lin3e264_layout lin3e268_profile lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e255_run lin3e257_measured
 lin3e273_depth lin3e221_loop lin3e289_level lin3e289_lower lin3e289_bridge lin3e284_period lin3e283_request lin3e287_level lin3e288_table
 lin3e264_height.
Local Open Scope nat_scope.
Lemma before_request b q m : q+1=16*b+cycle_length m -> extraCount b q=m.
Proof.
 unfold cycle_length,extraCount. intro E.
 pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)) as Pos.
 assert (H:band (q-16*b) (S (S m))).
 { unfold band. split;[lia|]. split;[lia|]. right.
   replace (S (S m)-1) with (S m) by lia.
   pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)).
   rewrite Nat.pow_succ_r' in E. lia. }
 rewrite (band_height _ _ H). lia.
Qed.
Local Opaque compactInv cost output cntA lin3e273_turn.fees higher.
Lemma at_request n irr l Rt v x u y a j w A b m Q top c look i :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 extraCount b Q=m -> Q+i+1=16*b+cycle_length m ->
 synced (S m) (delayed A b m 0) Q i -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> cost ka v x u y a j w A b m 0 Q top i ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, compactInv n N l Rt d f p A b (Q+i) z dst.
Proof.
 intros ka N d f p z C Date Sync U B L W V J Test H.
 destruct (compact_cost n irr l Rt v x u y a j w A b m Q top c look i
    B C (before_request b (Q+i) m Date) Sync U W V J H) as [F Same].
 specialize (Same Test). fold ka d f p z in Same. rewrite <-Same.
 destruct i as [|i].
 - rewrite Nat.add_0_r. exists c. exact H.
 - assert (Bound:2*pairsAt A (Q+S i)<=N) by (clear - J;unfold pairsAt in *;lia).
   assert (Win:window ka (indexAt A Q) (waitingAt A Q) (S i-1+look))
      by (eapply window_shrink;[exact V|lia|lia]).
   destruct (all_blocks (S i) ltac:(lia) n irr l Rt v x u y a j w A b Q top c look
     B L W Win Bound (proj2 F Test) H) as (dst & _ & End).
   exists dst. exact End.
Qed.
End lin3e294_prefix.

Module lin3e297_band.
Import lin3e213_train lin3e214_end lin3e216_room lin3e229_hit lin3e230_cost lin3e42_fast lin3e41_tow lin3e20_zone lin3e257_div lin3e292_room
 lin3e292_choose lin3e292_price lin3e292_send lin3e297_weight lin3e257_gate lin3e258_forecast lin3e273_local lin3e297_train lin3e297_interval
 lin3e277_rows lin3e93_sweep.
Local Open Scope Z_scope.
Definition between_sizes P p (G:N) :=
 let q:=S (Pnx P) in p4 (p+q)<=Z.of_N G<=8192*p4 (p+q).
Local Opaque p4 reading weight lin3e292_return.backValue.
Theorem returned_band P x g G p :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) ->
 2*Z.of_N G<p4 q -> separation q p ->
 between_sizes P p (amount P x g G p-2)%N.
Proof.
 intros q R X V H B A.
 pose proof (narrow_read _ _ _ _ R V H B) as M.
 pose proof (weight_limit _ _ _ _ R X V B) as W.
 set (I:=reading P x g G) in *.
 pose proof (back_large (parity I) _ _ _ (weight P x g G) A M) as L.
 pose proof (back_ceiling (parity I) _ _ _ _ A M W) as U.
 unfold between_sizes,amount,returned. fold I q. lia.
Qed.
Lemma intermediate P p G u :
 let q:=S (Pnx P) in separation q p -> between_sizes P p G ->
 Z.of_N G-9*p4 q<=u<=Z.of_N G+p4 P ->
 8*p4 q<u<200*p4 (Pnx P+Pnx P) /\ p4 (p+q)<=2*u<=16386*p4 (p+q).
Proof.
 intros q [H [L T]] B V. unfold between_sizes in B. fold q in B.
 pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as A.
 pose proof (compare_p4 (3+(p+q)) (Pnx P+Pnx P) ltac:(unfold q in *;lia)) as C.
 pose proof (compare_p4 P q ltac:(unfold q,Pnx;lia)) as D.
 rewrite p4plus in A,C. change (p4 3) with 64 in A,C.
 pose proof (four_pos q). lia.
Qed.
Local Opaque bill outR thirdGap.
Lemma short_offer d r v : RegA (dP d) -> payable d r v ->
 lin3e277_rows.last_test d r v -> 2*forecast d r v<p4 (S (Pnx (dP d))).
Proof.
 destruct v as [[[n G] [g|]] [gf|]];try solve [intros _ _ H;contradiction].
 intros R [_ [[X [Y _]] _]] [_ [_ S0]].
 change (2*(thirdGap (dP d) gf-bill (dP d) (outR d r n) g/15)<p4 (S (Pnx (dP d)))).
 pose proof (bill_interval _ _ _ R X Y). lia.
Qed.
End lin3e297_band.

Module lin3e297_miss.
Import lin3e38_up lin3e213_train lin3e42_fast lin3e41_tow lin3e20_zone lin3e292_room lin3e297_threshold lin3e257_budget lin3e257_forget lin3e257_peak
 lin3e257_jump lin3e287_limit lin3e287_test lin3e297_offer lin3e277_rows lin3e297_band lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque atR sizeTest collision lin3e273_local.payable lin3e258_forecast.forecast.
Theorem no_open d e r row j G p :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let P:=dP d in let q:=S (Pnx P) in let t:=atR d 3 (r,s) in
 LvD d -> RegA P -> dP e=Pnx P -> RegA (dP e) -> 0<=dM e ->
 separation q p -> between_sizes P p G ->
 InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 ~open_row d e r s /\
 (prices d 1 r s ->
   8*p4 q<new_offer d r s<200*p4 (dP e+dP e) /\
   p4 (p+q)<=2*new_offer d r s<=16386*p4 (p+q) /\
   ~lin3e277_rows.last_test d (fst t) (snd t)).
Proof.
 intros s P q t L R E F D A B H K W.
 assert (Y:prices d 1 r s -> 8*p4 q<new_offer d r s<200*p4 (dP e+dP e) /\
   p4 (p+q)<=2*new_offer d r s<=16386*p4 (p+q)).
 { intro C. rewrite E. exact (intermediate P p G _ A B (paid_offer d r row j G L R H K W C)). }
 split.
 - intros [C [_ [U _]]]. exact (Z.lt_asymm _ _ (birth_floor _ _ F D U) (proj2 (proj1 (Y C)))).
 - intro C. destruct (Y C) as [U V]. split;[exact U|]. split;[exact V|].
   intros T. destruct C as [M Z0]. specialize (Z0 0%nat (le_n _)).
   change (sizeTest d (jumpR d r s 3)<=dM d) in M.
   change (collision d (jumpR d r s 3)) in Z0.
   rewrite jump_exact in M,Z0 by exact (proj1 (proj2 L)).
   pose proof (short_offer _ _ _ R (proj2 (pay_split d t) (conj M Z0)) T) as S0.
   change (2*new_offer d r s<p4 q) in S0. pose proof (four_pos q). lia.
Qed.
End lin3e297_miss.

Module lin3e298_range.
Import lin3e41_tow lin3e38_lvl lin3e257_gate lin3e273_local lin3e42_fast lin3e20_zone lin3e287_level lin3e297_band lin3e292_room lin3e288_profile
 lin3e277_rows lin3e38_lvk lin3e294_result.
Local Open Scope nat_scope.
Lemma upper_scale ka v x u y a j w i :
 let d:=table_at ka v x u y a j w (S i) in let P:=dP d in
 P=PL ka (S (S i)) /\ dM d=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z.
Proof.
 intros d P. destruct i as [|[|[|i]]];split;reflexivity.
Qed.
Lemma upper_regular ka v x u y a j w i :
 let d:=table_at ka v x u y a j w (S i) in let P:=dP d in
 3<=ka -> RegA P /\ (0<=4*dM d<=4^Z.of_nat P)%Z.
Proof.
 intros d P K. destruct (upper_scale ka v x u y a j w i) as [E F].
 fold d P in E,F. rewrite F,E. split;[apply regA_PL;assumption|].
 pose proof (standard_room ka (S i) K).
 pose proof (lin3e38_lvk.p4_lin (PL ka (S (S i))) ltac:(lia)). lia.
Qed.
Local Opaque outR lin3e230_cost.thirdGap.
Theorem finish_gap d r z p :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 lin3e273_local.payable d r z -> lin3e277_rows.last_test d r z -> separation q p ->
 between_sizes P p (snd (lin3e294_result.finish d r z p)-2)%N.
Proof.
 destruct z as [[[j G] [g|]] [gf|]];try solve [intros P q R H M T;contradiction].
 intros P q R H [X [[L _] [V _]]] [_ [W B]] A.
 apply returned_band;[exact R| |exact L|exact W| |exact A].
 - change (4*outR d r j<=4^Z.of_nat P)%Z. lia.
 - rewrite Z2N.id by exact V. exact B.
Qed.
End lin3e298_range.

Module lin3e298_table.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e257_counts lin3e283_age lin3e283_scheme lin3e287_limit lin3e42_fast lin3e20_zone lin3e287_clock lin3e287_test lin3e288_table lin3e297_band
 lin3e297_miss lin3e297_offer lin3e292_room lin3e277_rows lin3e93_sweep.
Local Open Scope nat_scope.
Fixpoint terminal_input n (D:nat->ldat) z Q r {struct n} :=
 match n with
 | 0=>r
 | S k=>terminal_input k (fun i=>D (S i)) (over z) (age z Q) (first_input (D 0) z Q r)
 end.
Definition outside d e r v p :=
 let q:=S (Pnx (dP d)) in let t:=atR d 3 (r,v) in
 ~open_row d e r v /\
 (prices d 1 r v ->
   (8*p4 q<new_offer d r v<200*p4 (dP e+dP e))%Z /\
   (p4 (p+q)<=2*new_offer d r v<=16386*p4 (p+q))%Z /\
   ~lin3e277_rows.last_test d (fst t) (snd t)).
Local Opaque lin3e288_row.endpoints prices fixedClass Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat
 Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv
 lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Theorem period_obstruction n (D:nat->ldat) z Q r s t j G p :
 let ds:=D 0::row_tail n D in let v:lin3e257_budget.fields:=(j,G,None,None) in
 let d:=D n in let e:=D (S n) in let P:=dP d in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> on_time n z Q ->
 RegA P -> dP e=Pnx P -> RegA (dP e) -> (0<=dM e)%Z ->
 separation (S (Pnx P)) p -> between_sizes P p G ->
 ~checks_at n D z Q r v /\ outside d e (terminal_input n D z Q r) v p.
Proof.
 revert D z Q r s t. induction n as [|n IH];intros D z Q r s t ds v d e P L K T R X W A E0 F N U V.
 - destruct X as [_ [_ Eq]].
   pose proof (no_open d e r s j G p (proj1 L) A E0 F N U V (proj1 T) R Eq) as M.
   exact (conj (proj1 M) M).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   assert (Et:forall x0 x1 x2 x3 x4,terminal_input (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [terminal_input] in (terminal_input (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold terminal_input at 1;cbv beta iota;reflexivity). rewrite Et. cbn [checks_at]. rewrite (proj2 E).
   destruct (IH (fun i=>D (S i)) (over z) (age z Q) u b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) A E0 F N U V) as [Y Z1].
   split;[intros [_ H];exact (Y H)|exact Z1].
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End lin3e298_table.

Module lin3e298_next.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e257_budget lin3e257_forget lin3e273_local lin3e259_block lin3e221_loop lin3e38_k2 lin3e263_period
 lin3e264_layout lin3e281_clock lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf
 lin3e284_period lin3e20_zone lin3e287_clock lin3e287_level lin3e292_room lin3e288_level lin3e277_rows lin3e294_result lin3e298_range lin3e298_table.
Local Open Scope nat_scope.
Definition exception ka v x u y a j w A b m top span :=
 let D:=table_at ka v x u y a j w in let Q:=16*b+cycle_length m in
 let r:=terminal_input (S m) D (delayed A b m 1) Q (currentR ka A Q) in
 ~level_checks ka v x u y a j w A b m top /\
 outside (D (S m)) (D (S (S m))) r top span.
Local Opaque higher lin3e288_table.checks_at lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges lin3e285_index.history
 lin3e285_index.payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed on_time TInv betweenD rows_at scheduled cntA.
Theorem next_exception n irr l Rt v x u y a j w A b m z r span c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let mode:=delayed A b m 1 in
 let table:=table_at ka v x u y a j w in let last:=table (S m) in
 let gap:=(snd (lin3e294_result.finish last r z span)-2)%N in
 let top:lin3e257_budget.fields:=(markers z,gap,None,None) in
 lin3e273_local.payable last r z -> lin3e277_rows.last_test last r z ->
 separation (S (Pnx (dP last))) span ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A mode Q top c ->
 exception ka v x u y a j w A b m top span.
Proof.
 intros ka N q Q d f p ds mode table last gap top Pay Test Sep J [X T].
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (upper_regular ka v x u y a j w m K) as [R [_ W]].
 destruct (upper_regular ka v x u y a j w (S m) K) as [F [U _]].
 pose proof (finish_gap last r z span R W Pay Test Sep) as B.
 assert (L:dP (table (S (S m)))=Pnx (dP last)).
 { unfold last,table. rewrite (proj1 (upper_scale ka v x u y a j w (S m))),
     (proj1 (upper_scale ka v x u y a j w m)). reflexivity. }
 assert (Y:(0<=dM (table (S (S m))))%Z) by (unfold table;lia).
 assert (E:Q=due m b 0+1).
 { unfold Q,q,due,request_time,firstTime. unfold cycle_length.
   pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia. }
 assert (M:m<=extraCount b Q) by (rewrite E;pose proof (due_capacity m b 0);lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 fold ka in T,X. set (ss:=rows_at ds mode Q (currentR ka A Q) top) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 T)))|].
 pose proof (period_obstruction (S m) (profile d f p) mode Q (currentR ka A Q) s t (markers z) gap span) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D). specialize (G (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 T)).
 assert (Head:Firstd d (currentR ka A Q) (rsOf s)) by exact (proj2 (proj1 (proj2 T))).
 specialize (G Head X). specialize (G (cycle_dates A b m) R L F Y Sep B).
 exact G.
Qed.
End lin3e298_next.

Module lin3e299_branch.
Import lin3r_rules lin3e41_tow lin3e41_fin lin3e261_birth lin3e259_block lin3e255_base lin3e221_loop lin3e227_relay lin3e283_request lin3e268_profile
 lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_limit lin3e287_level lin3e297_offer lin3e298_table lin3e298_next lin3e20_zone
 lin3e227_upper lin3e299_loose lin3e228_loop lin3e223_cycle lin3e299_pay lin3e299_step lin3e298_range lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque full_payment reset_rows TowerAt higher new_offer.
Theorem intermediate_turn n N k i t l Rt v x u y a j w A b m top span s rows c look :
 let ka:=level n in let D:=table_at ka v x u y a j w in
 let Q:=16*b+cycle_length m in let d:=D (S m) in let P:=Pnx (dP d) in
 let r:=terminal_input (S m) D (delayed A b m 1) Q (currentR ka A Q) in
 let offer:=new_offer d r top in
 let ds:=shelf (lowD ka v) (d3K ka x u y) (higher ka a j w) m in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 exception ka v x u y a j w A b m top span -> prices d 1 r top ->
 TowD ds -> full_payment ds (s::rows) (balanceAt ka i t) P offer ->
 window ka i t look -> 2*fourMore k<=N ->
 TowerAt n N k i t l Rt ds (s::rows) c ->
 (4100<=offer-tollL P)%Z /\
 (forall e,dP e=P -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l
   (runsZ P [loose P offer] Rt) ds out dst.
Proof.
 intros ka D Q d P r offer ds out [_ [_ G]] Y L F W J T.
 pose proof (proj1 (G Y)) as B.
 assert (E:dP (D (S (S m)))=P).
 { unfold P,d,D. rewrite (proj1 (upper_scale ka v x u y a j w (S m))),
     (proj1 (upper_scale ka v x u y a j w m)). reflexivity. }
 pose proof (proj1 (upper_regular ka v x u y a j w (S m)
    ltac:(unfold ka,level;(clear;lia)))) as R.
 fold D in R. rewrite E in R.
 change (8*p4 (S P)<offer<200*p4 (dP (D (S (S m)))+dP (D (S (S m)))))%Z in B.
 rewrite E in B. destruct (untracked _ _ R B) as (K & _ & Fail).
 split;[exact K|]. split;[exact Fail|].
 exact (place_step n N k i t l Rt (ka+5) (ka+6) v
   (d3K ka x u y::map (higher ka a j w) (seq 0 m)) s rows c look P offer L R B F W J T).
Qed.
End lin3e299_branch.

Module lin3e300_plan.
Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e257_free lin3e261_pay lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts
 lin3e263_scheme lin3e263_rule lin3e273_local lin3e263_tick lin3e283_age lin3e283_scheme lin3e20_zone lin3e299_pay lin3e281_clear.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition reset_top d r v := empty_top v (Z.to_N (payment d r v)).
Fixpoint transfer_test ds mode Q r top P u post {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
   let v:=valueAt d tail (source mode) Q r top in
   fullAt Q=true /\ payable d r v /\
   match tail with
   | []=>P=Pnx (dP d) /\ u=forecast d r v /\ post=reset_top d r v
   | _::_=>lost mode<=Q/4 /\
       transfer_test tail (over mode) (age mode Q) (forecast d r v) top P u post
   end
 end.
Local Opaque lin3e257_budget.betweenD lin3e259_origin.recover forecast payable lin3e259_index.clockAt lin3e263_age.countAt age fullAt.
Theorem scheduled_reset d ds mode Q r top s t P u post :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 scheduled (d::ds) (s::t) mode Q top ->
 transfer_test (d::ds) mode Q r top P u post ->
 full_payment (d::ds) (s::t) r P u /\
 scheduled (d::ds) (reset_rows (d::ds) (s::t) r) mode (Q+1) post.
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t D K T F X B.
 - destruct X as (A & -> & <-).
   cbn [transfer_test valueAt] in B. destruct B as (C & L & Eq & E & ->).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   split;[exact (conj L (conj Eq E))|].
   split;[exact (dated_reset d (source mode) Q r rs G g gf A)|].
   split;[reflexivity|exact (empty_fields d r _ _)].
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (a & Init).
   pose proof (proj1 (linked_summary d f s a r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [C0 M]. rewrite brief_phase in C0. rewrite marker_brief in M.
   rewrite C0,M in E. cbn [transfer_test valueAt] in B. rewrite E in B.
   destruct B as (C & L & V & R).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (paid_forecast d f rs G g gf z a r (proj1 D) J (proj1 T) F Init L) as W.
   rewrite <-W in Init.
   destruct (IH f (over mode) (age mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y R)
       as [H Next].
   split;[exact (conj L H)|]. split;[exact (dated_reset d (source mode) Q r rs G g gf A)|].
   rewrite (age_full mode Q C V). exact Next.
Qed.
End lin3e300_plan.

Module lin3e300_group.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index lin3e257_counts lin3e263_scheme lin3e263_rule lin3e283_age lin3e285_index
 lin3e257_jump lin3e287_orbit lin3e287_feed lin3e287_limit lin3e287_last lin3e297_offer lin3e20_zone lin3e285_group lin3e289_split lin3e300_plan
 lin3e283_request.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ordered q ds e z Q F v P u post :=
 let i:=q-1 in
 payable_at i ds e z Q F v /\
 transfer_test ds z (Q+i) (F i) (history i ds e z Q F v) P u post.
Local Opaque lin3e258_forecast.forecast lin3e273_local.payable lin3e259_origin.recover history.
Lemma group_transfer p d f ds e z Q F v P u post :
 0<p -> ready_date z Q -> lower_cost (4*p) d z Q F ->
 ordered p (f::ds) e (over z) (age z Q) (pass_up d z Q F) v P u post ->
 ordered (4*p) (d::f::ds) e z Q F v P u post.
Proof.
 intros B L Y [Early End]. split.
 - apply (proj2 (split_any _ _ _ _ _ _ _ _ _ L)).
   rewrite four_floor by exact B. split;[intros i H;apply Y;lia|exact Early].
 - cbv zeta in End |- *. replace (4*p-1) with (4*(p-1)+3) by lia.
   rewrite skip_history by (destruct L;lia). rewrite visit_history by exact L.
   assert (E:fullAt (Q+(4*(p-1)+3))=true).
   { unfold fullAt. rewrite clock_position by (destruct L;lia). reflexivity. }
   cbn [transfer_test]. rewrite upper_position by exact L.
   split;[exact E|]. split;[apply Y;lia|]. split;[|exact End].
   eapply Nat.le_trans;[exact (proj2 L)|]. apply Nat.div_le_mono;lia.
Qed.
Definition new_top d r v :=
 let x:=atR d 3 (r,v) in reset_top d (fst x) (snd x).
Lemma fourth_transfer d e z Q r F s :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 dated (source z) Q (brief s) -> clockAt Q=0 ->
 affine_feed 4 d r F -> prices d 1 r (brief s) ->
 ordered 4 [d] e z Q F (brief s) (Pnx (dP d))
    (new_offer d r (brief s)) (new_top d r (brief s)).
Proof.
 intros D H R A C M B.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (proj2 (price_equiv d r (brief s) 1 L (input_nonneg _ _ _ D H R)
    (eq_trans (proj1 (proj2 A)) C) (le_n _)) B) as Paid.
 split.
 - intros i I0. apply (proj2 (top_payment d e z Q r F (brief s) i D C M ltac:(lia))).
   split;[apply Paid;lia|lia].
 - change (4-1) with 3. rewrite (top_history d e z Q r F (brief s) 3 D C M (le_n _)),
     (M 3 (le_n _)),<-(balance_index d r (brief s) 3 L).
   split;[unfold fullAt;rewrite quarter_date by exact C;reflexivity|].
   exact (conj (Paid 3 (le_n _)) (conj eq_refl (conj eq_refl eq_refl))).
Qed.
End lin3e300_group.

Module lin3e300_turn.
Import lin3r_rules lin3e41_tow lin3e41_fin lin3e38_up lin3e261_birth lin3e258_scale lin3e259_block lin3e221_loop lin3e227_relay lin3e283_scheme
 lin3e283_live lin3e268_profile lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_limit lin3e287_level lin3e297_offer lin3e298_table
 lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e38_k2 lin3e228_loop lin3e223_cycle lin3e299_branch lin3e300_plan lin3e283_request.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque TInv rows_at scheduled higher balanceAt transfer_test terminal_input new_offer lin3e299_pay.reset_rows.
Theorem dated_place n N l Rt v x u y a j w A b m top span c look final post :
 let ka:=level n in let q:=cycle_length m in let Q:=16*b+q in let T:=Q+(q-1) in
 let D:=table_at ka v x u y a j w in let d:=D (S m) in let P:=Pnx (dP d) in
 let mode:=delayed A b m 1 in let r:=terminal_input (S m) D mode Q (currentR ka A Q) in
 let offer:=new_offer d r top in
 let ds:=shelf (lowD ka v) (d3K ka x u y) (higher ka a j w) m in
 2<=A -> exception ka v x u y a j w A b m top span -> prices d 1 r top ->
 TowD ds -> transfer_test ds mode T (currentR ka A T) final P offer post ->
 window ka (indexAt A T) (waitingAt A T) look -> 2*pairsAt A (T+1)<=N ->
 DatedInv n N l Rt ds A mode T final c ->
 (4100<=offer-tollL P)%Z /\
 (forall e,dP e=P -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l (runsZ P [loose P offer] Rt) ds A mode (T+1) post dst.
Proof.
 intros ka q Q T D d P mode r offer ds A2 E Y L Plan W J [X H].
 assert (K:fixedClass (lowD ka v)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (B:pairsAt A (T+1)=fourMore (pairsAt A T)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (T+1)=nextEight (indexAt A T)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (T+1)=twoExtra (waitingAt A T)) by (unfold waitingAt,twoExtra;lia).
 rewrite B in J. fold ka in X,H.
 set (ss:=rows_at ds mode T (currentR ka A T) final) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 H)))|].
 assert (F:Firstd (lowD ka v) (currentR ka A T) (rsOf s)) by exact (proj2 (proj1 (proj2 H))).
 set (tail:=d3K ka x u y::map (higher ka a j w) (seq 0 m)).
 destruct (scheduled_reset (lowD ka v) tail mode T (currentR ka A T) final s t P offer post
    L K (proj1 H) F X Plan) as [Paid Next].
 destruct (intermediate_turn n N (pairsAt A T) (indexAt A T) (waitingAt A T)
   l Rt v x u y a j w A b m top span s t c look E Y L Paid W J H)
   as (U & Reject & dst & Run & V).
 split;[exact U|]. split;[exact Reject|]. exists dst. split;[exact Run|].
 refine (enter_dated n N l _ (ka+5) (ka+6) v tail _ A mode (T+1) post dst L Next _).
 rewrite B,I1,T1. exact V.
Qed.
End lin3e300_turn.

Module lin3e310_payment.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e38_k2 lin3e264_layout lin3e283_scheme lin3e283_live lin3e283_request
 lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e290_sizes
 lin3e224_class lin3e310_entry lin3e38_fin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem size_bill n irr l Rt v x u y a j w A b m s Q top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> m<=extraCount b Q ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (cost ka v x u y a j w A b m s Q top q <->
   sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q).
Proof.
 intros ka N d f p ds z B M W G0 J [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (sizes_exact (S m) (profile d f p) z Q (currentR ka A Q) top st t q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D (hres2_K ka K) (proj1 T) Head X W G0).
 exact G.
Qed.
Lemma dated_start n N l Rt ds A z Q top c :
 DatedInv n N l Rt ds A z Q top c ->
 largeExp (level n) (indexAt A Q) (waitingAt A Q) /\ (0<=currentR (level n) A Q)%Z.
Proof.
 intros [_ [_ [H R]]].
 split.
 - apply exp_from_gates. exact (proj1 (proj2 (proj2 (proj2 R)))).
 - destruct (rows_at ds z Q (currentR (level n) A Q) top) as [|st t];[contradiction|].
   apply Z.le_trans with (lo2K (level n)).
   + unfold lo2K. apply N2Z.is_nonneg.
   + exact (proj1 (proj2 (proj2 H))).
Qed.
End lin3e310_payment.

Module lin3e312_slice.
Import lin3r_rules lin3e41_fin lin3e259_index lin3e263_age lin3e259_block lin3e221_loop lin3e264_layout lin3e283_live lin3e283_request
 lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e290_peak lin3e289_lower lin3e310_payment
 lin3e312_root lin3e312_block lin3e310_span lin3e289_level lin3e284_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition PriceEndpoint q :=
 forall n irr l Rt v x u y a j w A b m s Q top c,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 (49<=markerAt A (Q+(q-1)) \/ 5<=ka) ->
 block_prices ka A b m Q q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv lin3e290_sizes.sized block_prices fits_at output cntA lin3e284_flow.fields lin3e284_flow.charges due.
Theorem arithmetic_span q : 0<q -> PriceEndpoint q.
Proof.
 intros D n irr l Rt v x u y a j w A b m s Q top c ka N d f p ds z
   B L M U Y G Mark Pay T.
 pose proof (proj2 (block_criterion n irr l Rt v x u y a j w A b m s Q top c q
    M (sync_zero _ _ _ _ Y) T) Pay) as Fits.
 assert (Root:fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q)
  by exact (proj1 Fits).
 destruct (dated_start n N l Rt ds A z Q top c T) as [E H].
 destruct (root_block n irr A Q q v 1 b B E H D Mark Root) as [W J].
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as Bound.
 pose proof (proj2 (size_bill n irr l Rt v x u y a j w A b m s Q top c q
   B M Y G Bound T) Fits) as Test.
 destruct (cost_equivalence n irr l Rt v x u y a j w A b m s Q top c 2 q
    B M Y G W Bound T) as [F Eq].
 destruct (all_spans q D n irr l Rt v x u y a j w A b m s Q top c 2
    B L M ltac:(lia) (le_n _) W J (proj2 F Test) T) as (dst & P & End).
 split;[unfold pairsAt;lia|]. exists dst. split;[exact P|].
 assert (No:after_due m b s (Q+q)=m).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+q));[lia|reflexivity]. }
 rewrite No in End. unfold ka. rewrite <-(Eq Test). exact End.
Qed.
End lin3e312_slice.

Module lin3e317_one.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e273_local lin3e257_counts lin3e257_free lin3e258_forecast lin3e259_shape lin3e283_scheme
 lin3e263_age lin3e259_index lin3e263_tick lin3e258_scale lin3e259_linked lin3e259_origin lin3e263_rule lin3e283_age lin3e300_plan lin3e288_class
 lin3e290_funds lin3e313_peel lin3e288_lifts lin3e257_peak.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition carry_top d z Q r :=
 reset_top d r (recover d (clockAt Q) (countAt (source z) Q) r).
Local Opaque payable forecast recover betweenD.
Theorem send_one d f ds st hi t z Q r top :
 let rows:=d::f::ds in let u:=next_cash d z Q r in
 TowD rows -> fixedClass d -> TInv rows (st::hi::t) ->
 Firstd d r (rsOf st) -> scheduled rows (st::hi::t) z Q top ->
 regular d -> lin3e288_lifts.gates d ->
 fullAt Q=true -> due_here d z Q r ->
 Firstd f u (rsOf hi) /\ payable d r (brief st) /\
 forecast d r (brief st)=u /\ reset_top d r (brief st)=carry_top d z Q r.
Proof.
 intros rows u L K T R [B X] W G Full Due.
 pose proof (proj1 (proj2 L)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [v Init].
 pose proof (linked_summary d f st v r (proj1 L) K (proj1 Init) R) as E.
 destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E. unfold u,next_cash. rewrite (proj2 E).
 split;[exact (initial_first _ _ _ _ _ Ch Init)|].
 assert (Pay:payable d r (brief st)).
 { apply (proj2 (linked_payable d f st r v (proj1 L) (proj1 (proj2 (proj2 L))) Ch
   W G (proj1 T) R (proj1 Init))).
   unfold sizeTest. cbn [fst snd]. rewrite marker_brief,M. exact Due. }
 split;[exact Pay|]. split;[|unfold carry_top;rewrite (proj1 E);reflexivity].
 destruct (full_form _ _ _ B Full) as (rs & H & g & gf & ->).
 exact (paid_forecast d f rs H g gf hi v r (proj1 L) Ch (proj1 T) R Init Pay).
Qed.
End lin3e317_one.
