(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import d31_to_e16_pi e17_to_f74_low e184_to_e227_upper e221_to_e613_wide e227_to_e335_child e227_to_e610_mature e229_to_e549_four
 e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e250_to_e406_cover e252_to_e391_range e259_to_i38_budget
 e261_to_e355_merge e267_to_e581_range e272_to_e317_one e27_to_e28_merge e27_to_e38_up e30_to_e40_chk e38_to_e579_speed e74_to_e196_spill
 e83_to_e89_tokj m1_to_m2_reent.
From L3 Require lin3e303_scalar.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e300_table.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts
 lin3e283_age lin3e283_scheme lin3e285_index lin3e257_jump lin3e287_feed lin3e287_limit lin3e287_clock lin3e287_test lin3e288_table lin3e297_offer
 lin3e298_table lin3e20_zone lin3e300_group lin3e289_lower lin3e289_part lin3e290_peak lin3e290_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e259_origin.incoming lin3e259_origin.recover jumpR lin3e257_forget.atR lin3e257_peak.sizeTest collision lower_cost partial.
Theorem period_order n (D:nat->ldat) z Q r F v s t :
 let ds:=D 0::row_tail n D in let e:=D (S n) in let q:=4^S n in
 let d:=D n in let a:=terminal_input n D z Q r in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> on_time n z Q -> uniform n D ->
 affine_feed q (D 0) r F -> sized n D z Q r q ->
 collision d (jumpR d a v 3) ->
 prices d 1 a v /\
 ordered q ds e z Q F v (Pnx (dP d)) (new_offer d a v) (new_top d a v).
Proof.
 revert D z Q r F s t. induction n as [|n IH];intros D z Q r F s t ds e q d a L K T R X W G A H Hit.
 - destruct X as [B [_ <-]].
   assert (M:maximum d 4 a (brief s)).
   { exact (proj2 (lin3e290_peak.last_test d (source z) Q a _ 4 (proj1 L) B) H). }
   assert (Y:prices d 1 a (brief s)).
   { split;[apply M;lia|]. intros i I0. replace i with 0 by lia. exact Hit. }
   exact (conj Y (fourth_transfer d e z Q r F s (proj1 L) (proj1 T) R B (proj1 W) A Y)).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct (G 0 ltac:(lia)) as [V Gate]. destruct H as [Fit Rest].
   set (p:=4^S n). assert (Pos:0<p) by (unfold p;pose proof (Nat.pow_nonzero 4 (S n) ltac:(lia));lia).
   assert (Eq:q/4=p) by (change (4*p/4=p);rewrite Nat.mul_comm;apply Nat.div_mul;lia).
   destruct (lower_partial (D 0) (D 1) s r u z Q q F
      (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V Gate A)
      as [Low Feed].
   pose proof (proj2 (prefix_size (D 0) (D 1) s r u _ Q q
      (proj1 L) (proj1 (proj2 (proj2 L))) K J (proj1 T) R (proj1 Init) B Z0 V Gate) Fit) as Bound.
   specialize (Feed Bound). rewrite Eq in Feed,Rest. rewrite (proj2 E) in Rest.
   unfold a in Hit |- *. assert (EqS0_0:forall x0_ x1_ x2_ x3_ x4_,terminal_input (S x0_) x1_ x2_ x3_ x4_=ltac:(let t:=eval cbn [terminal_input] in (terminal_input (S x0_) x1_ x2_ x3_ x4_) in exact t)) by (intros;unfold terminal_input at 1;cbv beta iota;reflexivity). rewrite ?EqS0_0 in Hit. rewrite ?EqS0_0. cbv beta  in Hit |- *. clear EqS0_0. rewrite (proj2 E) in Hit |- *.
   destruct (IH (fun i=>D (S i)) (over z) (age z Q) u (pass_up (D 0) z Q F) b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) (fun i I0=>G (S i) ltac:(lia)) Feed Rest Hit)
      as [Y Plan].
   split;[exact Y|].
   exact (group_transfer p (D 0) (D 1) (row_tail n (fun i=>D (S i))) e z Q F v _ _ _
      Pos (proj1 W) (proj2 Low Bound) Plan).
Qed.
End lin3e300_table.

Module lin3e301_end.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts
 lin3e283_age lin3e283_scheme lin3e257_jump lin3e287_limit lin3e288_lifts lin3e288_class lin3e288_group lin3e287_clock lin3e287_test lin3e298_table
 lin3e290_sizes lin3e301_hit lin3e300_group.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque fixedClass regular loaded lin3e290_peak.fits_at jumpR collision lin3e259_origin.incoming lin3e259_origin.recover Nat.add Nat.mul Nat.pow
 Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL
 lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem end_collision n (D:nat->ldat) z Q r s t v :
 let ds:=D 0::row_tail n D in let d:=D n in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> on_time n z Q ->
 regular d -> lin3e288_lifts.gates d -> loaded d v ->
 sized n D z Q r (4^S n) ->
 collision d (jumpR d (terminal_input n D z Q r) v 3) /\
 loaded d (new_top d (terminal_input n D z Q r) v).
Proof.
 revert D z Q r s t. induction n as [|n IH];intros D z Q r s t ds d L K T R X W Reg Gates Load H.
 - destruct X as [B [_ <-]]. exact (loaded_collision _ _ _ _ _ (proj1 L) K (proj1 T)
    R Reg Gates Load B (proj1 W) H).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   destruct H as [_ Fit].
   assert (Y:4^S (S n)/4=4^S n).
   { rewrite (Nat.pow_succ_r' 4 (S n)),Nat.mul_comm,Nat.div_mul by lia. reflexivity. }
   rewrite Y,(proj2 E) in Fit. assert (Et:forall x0 x1 x2 x3 x4,terminal_input (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [terminal_input] in (terminal_input (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold terminal_input at 1;cbv beta iota;reflexivity). rewrite Et,(proj2 E).
   exact (IH (fun i=>D (S i)) (over z) (age z Q) u b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) Reg Gates Load Fit).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP.
End lin3e301_end.

Module lin3e303_order.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e263_period lin3e264_layout lin3e281_clock lin3e283_scheme lin3e283_live
 lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e285_index lin3e287_limit lin3e288_group
 lin3e287_clock lin3e287_level lin3e288_table lin3e297_offer lin3e298_table lin3e20_zone lin3e38_k2 lin3e228_loop lin3e284_flow lin3e300_group
 lin3e303_scalar lin3e300_table lin3e301_end lin3e300_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque higher fields lin3e227_relay.balanceAt charges history payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass
 lin3e287_feed.affine_feed on_time TInv lin3e257_budget.betweenD rows_at scheduled cntA new_offer new_top collision lin3e257_jump.jumpR terminal_input.
Theorem scalar_order n irr l Rt v x u y a j w A b m top c look :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let D:=table_at ka v x u y a j w in let last:=D (S m) in
 let r:=currentR ka A Q in let token:=terminal_input (S m) D z Q r in
 2<=A -> uniform (S (S m)) D ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 enough_weight ka A b m r -> loaded last top ->
 loaded last (new_top last token top) /\
 prices last 1 token top /\
 charges (q-1) ka ds (p m) A z Q top /\
 transfer_test ds z (Q+(q-1)) (currentR ka A (Q+(q-1)))
   (fields (q-1) ka ds (p m) A z Q top)
   (Pnx (dP last)) (new_offer last token top) (new_top last token top).
Proof.
 intros ka N q Q d f p ds z Table last r0 token B G1 V J H Enough Load.
 pose proof (proj2 (level_criterion n irr l Rt v x u y a j w A b m top c J H) Enough) as Fits.
 assert (G0:uniform (S m) Table) by (intros h L;apply G1;lia).
 destruct (G1 (S m) (le_n _)) as [Reg Gates]. destruct H as [X T].
 assert (E:Q=due m b 0+1).
 { unfold Q,q,due,request_time,firstTime. unfold cycle_length.
   pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia. }
 assert (M:m<=extraCount b Q) by (rewrite E;pose proof (due_capacity m b 0);lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (cycle_dates A b m) as W.
 pose proof (end_collision (S m) (profile d f p) z Q r0 st t top) as C.
 cbv zeta in C. rewrite profile_tail in C. cbn [profile] in C.
 destruct (C D (hres2_K ka K) (proj1 T) Head X W Reg Gates Load Fits) as [Hit Rich].
 split;[exact Rich|].
 pose proof (initial_feed ka v A Q look q K B V) as Feed.
 pose proof (period_order (S m) (profile d f p) z Q r0 (feed ka A Q) top st t) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 destruct (G D (hres2_K ka K) (proj1 T) Head X W G0 Feed Fits Hit) as [Y [Early End]].
 split;[exact Y|]. split;[apply (proj1 (root_charges _ _ _ _ _ _ _ _));exact Early|].
 rewrite <-root_history. exact End.
Qed.
End lin3e303_order.

Module lin3e303_period.
Import lin3r_rules lin3e41_tow lin3e41_fin lin3e261_birth lin3e259_block lin3e221_loop lin3e263_period lin3e264_layout lin3e255_run lin3e255_stride
 lin3e281_clock lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_group
 lin3e287_level lin3e288_table lin3e297_offer lin3e298_table lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e228_loop lin3e284_depth
 lin3e300_group lin3e303_scalar lin3e303_order lin3e300_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque higher lin3e284_flow.fields lin3e284_flow.charges cntA new_top terminal_input new_offer DatedInv lin3e287_limit.collision
 lin3e257_jump.jumpR exception lin3e300_plan.transfer_test.
Theorem scalar_period n irr l Rt v x u y a j w A b m top span c look :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let D:=table_at ka v x u y a j w in let last:=D (S m) in
 let r:=currentR ka A Q in let token:=terminal_input (S m) D z Q r in
 let P:=Pnx (dP last) in let offer:=new_offer last token top in
 let post:=new_top last token top in
 2<=A -> uniform (S (S m)) D -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> DatedInv n N l Rt ds A z Q top c ->
 exception ka v x u y a j w A b m top span ->
 enough_weight ka A b m r -> loaded last top ->
 loaded last post /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^cycle_depth m /\
 (4100<=offer-tollL P)%Z /\
 (forall e,dP e=P -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l (runsZ P [loose P offer] Rt) ds A z (Q+q) post dst.
Proof.
 intros ka N q Q d f p ds z D last r token P offer post B G U W J H E High Hit.
 assert (Pos:4<=q).
 { unfold q,cycle_length. rewrite (Nat.pow_succ_r' 4 (S m)).
   pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)). lia. }
 assert (L:Q=due m b 0+1) by (unfold Q,due,request_time,firstTime;unfold q,cycle_length in *;lia).
 assert (M:m<=extraCount b Q) by (rewrite L;pose proof (due_capacity m b 0);lia).
 assert (K:Q+(q-1)=due m b 1).
 { unfold due,request_time,firstTime. unfold Q,q,cycle_length in *. lia. }
 assert (J0:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J0) as S0.
 destruct (scalar_order n irr l Rt v x u y a j w A b m top c look B G W J0 H High Hit)
   as (Rich & Y & Early & Plan). split;[exact Rich|].
 assert (W1:window ka (indexAt A Q) (waitingAt A Q) (q-1-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window ka (indexAt A (Q+(q-1))) (waitingAt A (Q+(q-1))) look).
 { replace (indexAt A (Q+(q-1))) with (indexAt A Q+8*(q-1)) by (unfold indexAt,pairsAt;lia).
   replace (waitingAt A (Q+(q-1))) with (waitingAt A Q+2*(q-1)) by (unfold waitingAt;lia).
   apply window_tail;assumption. }
 assert (J1:2*pairsAt A (Q+(q-1))<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (all_spans (q-1) ltac:(lia) n irr l Rt v x u y a j w A b m 1 Q top c look B
    ltac:(unfold Q;lia) M ltac:(lia) U W1 J1 Early H) as (mid & Path & T).
 assert (Eq:after_due m b 1 (Q+(q-1))=m).
 { unfold after_due. rewrite K,Nat.ltb_irrefl. reflexivity. }
 rewrite Eq in T.
 assert (Next:Q+q=Q+(q-1)+1) by lia.
 split.
 - rewrite <-chunks_at_depth by (unfold cycle_depth;lia). rewrite period_turns. unfold pairsAt,q. lia.
 - rewrite Next in J |- *.
   destruct (dated_place n N l Rt v x u y a j w A b m top span mid look _ post
      B E Y S0 Plan W2 J T) as (Paid & Reject & dst & Run & End).
   split;[exact Paid|]. split;[exact Reject|]. exists dst.
   exact (conj (progress_trans _ _ _ _ Path Run) End).
Qed.
End lin3e303_period.
