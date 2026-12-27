(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land e234_to_h08_back e235_to_e538_residue
 e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e264_to_e297_weight e267_to_e581_range e272_to_e317_one
 e27_to_e38_up e281_to_e293_live e290_to_e549_weight e293_to_e347_tail e30_to_e40_chk e331_pack_to_pack e343_to_e695_law e38_to_e579_speed
 e39_to_e523_paid e39_to_w08_pow e426_to_f44_endv e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e51_to_e111_item
 e51_to_e93_frz e565_to_exv_law e630_to_e674_lift e674_to_i47_put e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e735_band_to_full
 e74_to_e196_spill e84_to_e714_step e84_to_zq_form e89_to_e701_range e93_to_e612_life f14_to_v16_word f17_to_h93_rows m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e289_depth.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e255_depth lin3e255_stride lin3e282_join lin3e283_live
 lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_flow lin3e284_depth lin3e287_level lin3e288_table
 lin3e289_lower lin3e289_level.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition EndpointLaw depth :=
 forall n irr l Rt v x u y a j w A b m s Q top c look,
 let q:=turns depth in let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> cost ka v x u y a j w A b m s Q top q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^depth /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv cost output cntA fields charges due.
Theorem endpoint_law depth : 3<=depth -> SpanDepthInv depth -> EndpointLaw depth.
Proof.
 intros D Span n irr l Rt v x u y a j w A b m s Q top c look q ka N d f p ds z
    B L M U Y G J W R Test T.
 assert (Bound:2*pairsAt A Q<=N) by (clear - R;unfold pairsAt in *;lia).
 destruct (cost_equivalence n irr l Rt v x u y a j w A b m s Q top c look q
    B M Y G W Bound T) as [F E].
 destruct (Span n irr l Rt v x u y a j w A b m s Q top c look
    B L M ltac:(unfold q in U;lia) J W R (proj2 F Test) T) as (dst & P & H).
 split;[rewrite <-(chunks_at_depth depth D);unfold q,pairsAt;lia|].
 exists dst. split;[exact P|].
 assert (No:after_due m b s (Q+turns depth)=m).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+turns depth));[unfold q in U;lia|reflexivity]. }
 rewrite No in H. unfold ka. rewrite <-(E Test). exact H.
Qed.
Definition DepthInv depth :=
 SpanDepthInv depth /\ EndpointLaw depth /\ RejoinDepthInv depth.
Theorem depth_successor depth :
 3<=depth -> DepthInv depth -> DepthInv (S depth).
Proof.
 intros D [H [_ R]]. pose proof (span_successor depth D H) as S0.
 exact (conj S0 (conj (endpoint_law (S depth) ltac:(lia) S0) (rejoin_successor depth D R))).
Qed.
Theorem all_depths depth : 3<=depth -> DepthInv depth.
Proof.
 intro H. induction H.
 - exact (conj one_span (conj (endpoint_law 3 (le_n _) one_span) (rejoin_induction 3 (le_n _)))).
 - apply depth_successor;assumption.
Qed.
End lin3e289_depth.

Module lin3e290_capacity.
Import lin3e41_tow lin3e41_inv lin3e38_up lin3e255_tick lin3e257_exit lin3e259_index lin3e263_age lin3e259_block lin3e228_capacity lin3e228_loop
 lin3e227_relay lin3e255_run lin3e257_measured lin3e285_index lin3e257_gate lin3e287_level lin3e27_geo lin3e290_peak.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma floor_bound d r n :
 LvD d -> roomR d r n -> outR d r n<=dM d.
Proof.
 intros D U. pose proof (proj1 (proj2 D)) as L.
 set (l:=dlam d) in *. set (k:=dkap d) in *.
 assert (P:0<l^Z.of_nat n) by (apply Z.pow_pos_nonneg;lia).
 assert (V:muL l^Z.of_nat n*vL l k r/l^Z.of_nat n<=vL l k (dM d)).
 { apply Z.div_le_upper_bound;[exact P|]. exact U. }
 unfold outR,exitR. fold l k. apply Z.div_le_upper_bound;[lia|].
 unfold vL at 2 in V. clear - V. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque lin3e224_class.balanced lin3e35_kap.PK lin3e38_k2.kap2K lin3e38_fin.M2K lin3e92_inv.remT vL muL lam2.
Theorem bottom_bound ka v A Q b q look :
 3<=ka -> 2<=A -> 2<=look -> markerAt A (Q+(q-1))<=17*look ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q.
Proof.
 intros K B L M W H. set (i:=q-1) in *.
 pose proof (root_ok ka (ka+5) (ka+6) v K) as D.
 rewrite <-(initial_feed ka v A Q look q K B W i ltac:(unfold i;lia)).
 unfold feed. apply floor_bound;[exact D|].
 pose proof (window_tail _ _ _ _ _ W L) as T.
 replace (indexAt A Q+8*i) with (indexAt A (Q+i)) in T by (unfold indexAt,pairsAt;lia).
 replace (waitingAt A Q+2*i) with (waitingAt A (Q+i)) in T by (unfold waitingAt;lia).
 set (n:=markerAt A (Q+i)) in *.
 pose proof (capacity_guard ka (indexAt A (Q+i)) (waitingAt A (Q+i)) look
   (repeat 0%Z n) K ltac:(rewrite repeat_length;exact M) (window_checks _ _ _ _ K T)) as Cap.
 unfold capSb in Cap. rewrite repeat_length in Cap. apply Z.leb_le in Cap.
 unfold roomR,currentR,balanceAt. cbn [lowD root d2T dlam dkap dM countAt]. exact Cap.
Qed.
End lin3e290_capacity.

Module lin3e290_middle.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index lin3e263_age lin3e259_shape lin3e263_scheme lin3e259_block
 lin3e228_loop lin3e257_measured lin3e290_peak lin3e290_capacity lin3e243_affine lin3e236_fresh lin3e238_range lin3e290_advance lin3e243_tiny
 lin3e290_scale lin3e39_inst lin3e228_free.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition headroom A Q q look :=
 markerAt A (Q+(q-1))<=17*look /\
 (0<q/4 -> 240+100*(markerAt (A/4) (Q/4+(q/4-1))+(q/4-1))+markerAt A Q<=17*(q-1+look)).
Local Opaque lin3e227_relay.balanceAt lin3e34_tr.InvL lin3e27_geo.lam2 lin3e38_k2.kap2K lin3e27_geo.lamNext lin3e39_link.kapN lin3e20_zone.Pnx
 lin3e35_kap.PK lin3e27_geo.vL lin3e223_place.upperP lin3e39_link.phiG lin3e39_link.Sh0G.
Lemma middle_bound ka v x j w A Q b q look s u :
 let d:=lowD ka v in let f:=d3K ka x j w in
 3<=ka -> InvLd d s -> Firstd d (currentR ka A Q) (rsOf s) -> betweenD d f s u ->
 dated (established A 1 b) Q (brief s) -> clockAt Q=0 ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 headroom A Q q look ->
 fits_at f (established (A/4) 0 b) (Q/4) u (q/4).
Proof.
 intros d f K H R B [_ [C M]] Z0 W [_ L] P.
 rewrite brief_phase,Z0 in C. rewrite marker_brief in M.
 destruct s as [[[rs G] [g|]] [gf|]];try discriminate.
 destruct (zero_link _ _ _ _ _ B) as [Ne Link].
 assert (Al:Aligned ka (indexAt A Q) (waitingAt A Q) (freshL rs (N.to_nat G+2))).
 { unfold freshL. replace (N.of_nat (N.to_nat G+2-2)) with G by lia. exact (conj H R). }
 change (length rs=markerAt A Q) in M.
 specialize (L P). rewrite <-M in L.
 pose proof (scaled_tiny _ _ _ _ _ _ _ K Ne Al W L) as Tiny.
 pose proof (proj2 (proj1 (third_range ka _ K Tiny))) as T.
 rewrite budget_shift in T by exact K.
 rewrite (next_counter ka v f rs G u Link) in T.
 apply floor_bound;[exact (proj1 (tow3_K ka x j w K))|].
 apply middle_room;[exact K| |exact T].
 rewrite lam3_eq,kap3K_eq,kapLv_unf. exact (proj2 (proj2 (proj2 (proj2 Link)))).
Qed.
End lin3e290_middle.

Module lin3e290_level.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index lin3e263_age lin3e259_linked lin3e259_shape lin3e257_counts
 lin3e259_block lin3e221_loop lin3e228_loop lin3e38_k2 lin3e264_layout lin3e283_age lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile
 lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_test lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e290_peak lin3e290_sizes
 lin3e290_capacity lin3e290_middle lin3e290_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e259_origin.recover lin3e259_origin.incoming higher cost_at result_at lin3e284_flow.fields lin3e227_relay.balanceAt
 lin3e284_flow.charges lin3e285_index.history lin3e285_index.payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed TInv
 betweenD rows_at scheduled cntA.
Theorem cost_tail n irr l Rt v x u y a j w A b m s Q top c look q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> m<=extraCount b Q ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> headroom A Q q look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (cost ka v x u y a j w A b m s Q top q <->
   remaining m (table_at ka v x u y a j w) z Q (currentR ka A Q) q).
Proof.
 intros ka N d f p ds z B M W G0 L O V J [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (sizes_exact (S m) (profile d f p) z Q (currentR ka A Q) top st t q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D (hres2_K ka K) (proj1 T) Head X W G0).
 eapply iff_trans;[exact G|]. apply drop_two.
 - exact (bottom_bound ka v A Q b q look K B L (proj1 O) V).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 D)) (proj1 T)) as [r Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 D) (hres2_K ka K) (proj1 Init) Head) as E.
   pose proof (proj1 X) as Date. destruct (proj2 Date) as [C Len].
   rewrite marker_brief in Len. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 (proj1 W)).
   cbv zeta in E. rewrite C,Len,Z0 in E.
   change (start_fields d z Q (currentR ka A Q)=brief st /\ first_input d z Q (currentR ka A Q)=r) in E.
   change (fits_at f (source (over z)) (age z Q) (first_input d z Q (currentR ka A Q)) (q/4)). rewrite (proj2 E).
   assert (Time:age z Q=Q/4).
   { unfold z,delayed. rewrite age_lower. unfold upperTime. cbn [omitted]. apply Nat.sub_0_r. }
   rewrite Time. exact (middle_bound ka v x u y A Q b q look st r K (proj1 (proj1 T)) Head
      (proj1 Init) Date Z0 V O).
Qed.
End lin3e290_level.

Module lin3e290_depth.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e255_depth lin3e283_live lin3e283_request
 lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e289_depth
 lin3e290_middle lin3e290_tail lin3e290_level.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition WindowEndpoint depth :=
 forall n irr l Rt v x u y a j w A b m s Q top c look,
 let q:=turns depth in let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> headroom A Q q look ->
 remaining m (table_at ka v x u y a j w) z Q (currentR ka A Q) q ->
 DatedInv n N l Rt ds A z Q top c ->
 2*pairsAt A (Q+q)=2*pairsAt A Q+2^depth /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt ds A z (Q+q) (output ka v x u y a j w A b m s Q top q) dst.
Local Opaque DatedInv cost output cntA lin3e284_flow.fields lin3e284_flow.charges due.
Theorem window_endpoint depth : DepthInv depth -> WindowEndpoint depth.
Proof.
 intros [_ [Law _]] n irr l Rt v x u y a j w A b m s Q top c look q ka N d f p ds z
   B L M U Y G J W R O T H.
 assert (Bound:2*pairsAt A Q<=N) by (clear - R;unfold pairsAt in *;lia).
 pose proof (proj2 (cost_tail n irr l Rt v x u y a j w A b m s Q top c look q
   B M Y G J O W Bound H) T) as Test.
 exact (Law n irr l Rt v x u y a j w A b m s Q top c look B L M U Y G J W R Test H).
Qed.
Definition WindowDepthInv depth := DepthInv depth /\ WindowEndpoint depth.
Theorem window_successor depth :
 3<=depth -> WindowDepthInv depth -> WindowDepthInv (S depth).
Proof.
 intros D [H _]. pose proof (depth_successor depth D H) as T.
 exact (conj T (window_endpoint _ T)).
Qed.
Theorem window_depths depth : 3<=depth -> WindowDepthInv depth.
Proof.
 intro H. induction H.
 - pose proof (all_depths 3 (le_n _)) as T. exact (conj T (window_endpoint _ T)).
 - apply window_successor;assumption.
Qed.
End lin3e290_depth.

Module lin3e293_restart.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3r_rules lin3r_round lin3b2_rle lin3e38_up lin3e227_relay lin3e257_budget lin3e20_asc
 lin3e224_rear lin3e230_loop lin3e9_inv lin3e279_rows lin3e228_loop lin3e273_local lin3e255_tick lin3e236_stack lin3e235_link lin3e230_cross
 lin3e229_facts lin3e228_free lin3e34_tr lin3c9_glue lin3e223_place lin3e280_gap lin3e36_res lin3e223_cycle lin3e257_measured lin3e221_loop
 lin3m2_ahalf lin3e292_room lin3e293_unwind.
Local Opaque coin lin3e276_trail.left_labels lin3e230_cost.thirdGap forecast rebuild lin3e9_unit.KR balanceAt receipt.
Theorem direct_restart n N k i t l w f ds rs G g gf z rows Rt p c j :
 let ka:=level n in let d:=lowD ka w in let r:=balanceAt ka i t in
 let st:lst:=(rs,G,Some g,Some gf) in
 separation (child_size (f::ds)) p -> WOv (S (S p)) *> 0inf=den Rt 0inf ->
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> payable d r (brief st) ->
 (exists s m, carryData ka (nextEight i) (twoExtra t) s m /\
    stopped_rows (d::f::ds) (st::z::rows) r s m (relayLeft ka N k i t l) Rt c) ->
 let r':=forecast d r (brief st) in let answer:=receipt (f::ds) (z::rows) r' p in
 exists R mid, rebuilt_tail (f::ds) p answer R /\ c -[tm]->+ mid /\
 resumed n N k i t l (rebuild (f::ds) (z::rows) r' (snd answer) R) st (coin d r st) mid.
Proof.
 intros ka d r st Sep Suffix I0 J L W H F (s & m & C & Bs & u & x & X & Y & M & T).
 assert (D:LvD d) by (apply root_ok;unfold ka,level;lia).
 destruct (paid_room d r rs G g gf D (proj1 H) (proj2 H) F) as (Room & _ & _ & _ & Cap).
 assert (Fit:fits ka r st) by (unfold fits,capSb;apply Z.leb_le;exact Room).
 set (r':=forecast d r (brief st)) in *.
 destruct (direct_unwind (f::ds) (z::rows) r' u x _ Rt p c Sep Suffix T)
    as (R & R0 & Us & b & F0 & Ge & A & Path & Gap).
 assert (E:bigToken u x=coin d r st) by exact (child_coin d r rs G g gf u x M).
 rewrite E in Gap. exists R,(Walk (ls (relayLeft ka N k i t l) (btoks Bs)) Us b R0).
 split;[exact F0|]. split;[exact Path|].
 assert (Z0:labelsU ka r rs s m Bs) by exact X.
 pose proof (stacked_loop n N k i t l st s m Bs (coin d r st) _ j Us b R0
   I0 J L W H Fit C Z0 Y Ge A Gap Cap) as Return.
 unfold Walk in Return |- *. rewrite btoks_app,ls_app in Return. exact Return.
Qed.
End lin3e293_restart.

Module lin3e293_turn.
Import lin3e277_rows lin3e277_relay lin3e277_live lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile
 lin3e263_age lin3r_rules lin3b2_rle lin3e38_up lin3e257_budget lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e255_base lin3e41_fin
 lin3e259_linked lin3e257_counts lin3e263_tick lin3e38_k2 lin3e223_cycle lin3e257_measured lin3e259_shape lin3e270_complete lin3e221_loop lin3m2_ahalf
 lin3e263_live lin3e281_clear lin3e292_room lin3e293_unwind lin3e293_restart lin3e293_live.
Local Opaque cntA lin3e9_unit.KR lin3e20_zone.Pnx lin3e273_local.payable forecast buildAt lin3e259_origin.recover lin3e227_relay.balanceAt.
Theorem direct_turn n irr l Rt w0 x u y a j w A b Q top span c mid look :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> separation (child_size (layout d f p b Q)) span ->
 WOv (S (S span)) *> 0inf=den Rt 0inf ->
 window ka (indexAt A Q) (waitingAt A Q) look ->
 2*pairsAt A (Q+1)<=N -> stop_turn ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top mid ->
 stopped_turn n N l Rt d f p A b Q top c ->
 let tower:=layout d f p b Q in
 let r:=currentR ka A Q in
 let answer:=receipt tower (buildAt tower (established A 1 b) Q r top) r span in
 exists R dst, rebuilt_tail tower span answer R /\ c -[tm]->+ dst /\
   LiveInv n N l R tower A 1 b (Q+1) (empty_top top (snd answer)) dst.
Proof.
 intros ka N d f p HA Tr Tail W L B H S0 tower. unfold tower.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (J:2*pairsAt A Q<=N) by (clear - L;unfold pairsAt in *;lia).
 pose proof (level_profile (S n) irr Q A b a j w w0 x u y J) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 unfold compactInv,LiveInv in H. unfold stopped_turn,live_stopped,tower_stop in S0. fold ka in S0 |- *.
 set (ds:=layout d f p b Q) in *.
 set (r:=currentR ka A Q) in *.
 set (ss:=buildAt ds (established A 1 b) Q r top) in *.
 change (timed ds ss (established A 1 b) Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss mid) in H.
 destruct H as (X & T & Al & R).
 unfold stop_turn in B. fold ds r in B.
 unfold ds,layout in D,B,X,T. fold ka d f p in D.
 destruct ss as [|s t];[contradiction|].
 pose proof X as Dates. pose proof B as Checks. destruct X as [C Y]. destruct t as [|z t];[contradiction|].
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 D)) T) as (u0 & Init).
 pose proof (proj1 (linked_summary d f s u0 r (proj1 D) (hres2_K ka K) (proj1 Init) F)) as E.
 destruct (proj2 C) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
 rewrite P,M in E. cbn [stop_checks valueAt] in B. rewrite E in B.
 destruct B as (Clock & Pay & _).
 destruct (full_form _ _ _ C Clock) as (rs & G & g & gf & ->).
 refine (direct_rejoin n N l w0 f (map p (seq 0 (extraCount b Q))) _ (z::t) A b Q top span
   (receipt (f::map p (seq 0 (extraCount b Q))) (z::t) (forecast d r (brief (rs,G,Some g,Some gf))) span) c
   HA D T F Dates Checks _).
 refine (direct_restart n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l w0 f
   (map p (seq 0 (extraCount b Q))) rs G g gf z t Rt span c look Tr Tail
   (proj1 R) (proj1 (proj2 (proj2 R))) _ W Al Pay S0).
 clear - L. unfold fourMore,pairsAt in *. lia.
Qed.
End lin3e293_turn.

Module lin3e293_depth.
Import lin3e277_live lin3e255_depth lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e273_turn lin3e263_age lin3r_rules lin3b2_rle
 lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e255_run lin3e257_measured lin3e273_depth lin3e221_loop lin3e264_forecast
 lin3m2_ahalf lin3e263_live lin3e281_clear lin3e292_room lin3e293_unwind lin3e293_turn lin3e290_depth.
Definition DirectBlock q :=
 forall n irr l Rt w0 x u y a j w A b Q top c look i span,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=predict i ka d f p A b Q top in
 i<q -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> fees i ka d f p A b Q top ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 separation (child_size (layout d f p b (Q+i))) span ->
 WOv (S (S span)) *> 0inf=den Rt 0inf ->
 let ds:=layout d f p b (Q+i) in
 let r:=currentR ka A (Q+i) in
 let answer:=receipt ds (buildAt ds (established A 1 b) (Q+i) r z) r span in
 exists R dst, rebuilt_tail ds span answer R /\ c -[tm]->+ dst /\
   LiveInv n N l R ds A 1 b (Q+i+1) (empty_top z (snd answer)) dst.
Local Opaque compactInv predict stopped_turn fees stop_turn cntA separation LiveInv.
Lemma direct_one : DirectBlock 1.
Proof.
 intros n irr l Rt w0 x u y a j w A b Q top c look i span ka N d f p z
    I0 B L W V J F T H R E.
 subst z. replace i with 0 in * by lia. rewrite Nat.add_0_r in J,T,R |- *.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (level_stop n irr l Rt w0 x u y a j w A b Q top c Bound T H)
   as (odd & Run & Stop).
 destruct (direct_turn n irr l Rt w0 x u y a j w A b Q top span odd c look
   B R E V J T H Stop) as (right & dst & Z0 & Walk & End).
 exists right,dst. split;[exact Z0|].
 exact (conj (progress_trans _ _ _ _ Run Walk) End).
Qed.
Theorem direct_compose h q :
 Block h -> DirectBlock h -> DirectBlock q -> DirectBlock (h+q).
Proof.
 intros H F G n irr l Rt v x u y a j w A b Q top c look i span ka N d f p z L B C D W J M S0 T R E.
 destruct (Nat.lt_ge_cases i h) as [Small|Large].
 - exact (F n irr l Rt v x u y a j w A b Q top c look i span Small B C D W J M S0 T R E).
 - subst z. set (t:=i-h). replace i with (h+t) in W,J,M,S0,R |- * by (unfold t;lia).
   rewrite predict_add,Nat.add_assoc in S0 |- *. rewrite Nat.add_assoc in J,R.
   destruct (split_fees h t ka d f p A b Q top M) as [M1 M2].
   assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
     by (eapply window_shrink;[exact W|lia|lia]).
   assert (J1:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
   destruct (H n irr l Rt v x u y a j w A b Q top c look B C D W1 J1 M1 T)
      as (mid & Run & I0).
   assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (t+look)).
   { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
     replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
     apply window_tail;[rewrite Nat.add_assoc;exact W|lia]. }
   destruct (G n irr l Rt v x u y a j w A b (Q+h) _ mid look t span ltac:(unfold t;lia)
      B ltac:(lia) D W2 J M2 S0 I0 R E) as (right & dst & Z0 & Short & End).
   exists right,dst. split;[exact Z0|]. exact (conj (progress_trans _ _ _ _ Run Short) End).
Qed.
Definition DirectDepthInv depth := WindowDepthInv depth /\ DirectBlock (turns depth).
Theorem direct_successor depth :
 3<=depth -> DirectDepthInv depth -> DirectDepthInv (S depth).
Proof.
 intros D [H R]. split;[exact (window_successor depth D H)|].
 destruct H as [[_ [_ [[B _] _]]] _].
 rewrite double_turns by exact D. exact (direct_compose _ _ B R R).
Qed.
Theorem direct_induction depth : 3<=depth -> DirectDepthInv depth.
Proof.
 intro D. induction D.
 - exact (conj (window_depths 3 (le_n _)) direct_one).
 - apply direct_successor;assumption.
Qed.
End lin3e293_depth.

Module lin3e736_bare.
Import Individual62 lin3e20_zone lin3e42_fast lin3e105_skel lin3e714_reserve lin3e714_train lin3e727_six lin3e41_tow lin3e565_pass lin3e565_seed
 lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok lin3e729_caller lin3e729_slots lin3e715_saved
 lin3e735_full lin3e93_sweep.
Local Opaque lin3e107_sweep.vfrzX vmk vend lin3e257_div.token lin3e271_full.train_cost lin3e554_source.initialUpper lin3e653_start.horizonX
 lin3e671_law.rootDate vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength lin3e111_marg.BQ rowPrice oldSlots
 lin3e573_order.valueAt p4.
Lemma gap_reserve d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 ->
 (forall i,h<i<h+4 -> earlyPrice P (rowPrice d r i)) ->
 taggedGap (Pnx P) (keptAt d r h).
Proof.
 intros P R D Pay.
 pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
   (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as [B M].
 unfold keptAt,feeAt,returnGap. fold P.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;pose proof (proj1 (proj1 R));lia)).
 split;[unfold ranged;lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Local Transparent oldSlots.
End lin3e736_bare.

Module lin3e739_bound.
Import Individual62 lin3e20_zone lin3e213_train lin3e214_end lin3e229_hit lin3e274_return lin3e288_reserve lin3e297_interval lin3e297_threshold
 lin3e299_loose lin3e42_fast lin3e525_tick lin3e630_loss lin3e626_kind lin3e227_upper lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.bill tollL save.
Lemma loose_lower P p v a b x g :
 let C:=Pnx P in let q:=S C in let gf:=save P (N.of_nat v) a b in
 RegA P -> (20<=p)%nat -> payBand p q v ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 C<=further P x g gf-tollL C.
Proof.
 intros C q gf R L [Y B] A J D T H V.
 assert (W:64*p4 q<=p4 (p+q)).
 { pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as F.
   rewrite p4plus in F. change (p4 3) with 64 in F. exact F. }
 pose proof (four_pos q).
 pose proof (strict_loss P (N.of_nat v) a b R ltac:(lia) A J D T) as Z0.
 fold gf in Z0. rewrite p4plus in Z0.
 pose proof (lin3e274_return.next_scale P) as E. fold C q in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C q in F.
 pose proof (toll_room C (proj2 (proj2 R))) as S0. fold q in S0.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 pose proof (compare_p4 C q ltac:(unfold q;lia)). unfold further. lia.
Qed.
End lin3e739_bound.

Module lin3e739_pay.
Import Individual62 lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e727_six
 lin3e525_tick lin3e93_sweep lin3e737_ramp.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Definition looseBand P g := (p4 P<=Z.of_N g<=p4 (PEof P))%Z.
End lin3e739_pay.

Module lin3e739_lower.
Import Individual62 lin3e570_slots lin3e41_tow lin3e20_zone lin3e42_fast lin3e626_kind lin3e572_short lin3e536_flow lin3e630_seed lin3e739_bound
 lin3e739_pay lin3e227_upper lin3e93_sweep.
Local Opaque lin3e570_row.rowIn lin3e570_row.rowPrice feeAt sentAt keptAt.
Lemma paid_loose d r h v p :
 let P:=dP d in let C:=Pnx P in let q:=S C in
 let u:=sentAt d r h (N.of_nat v) in
 RegA P -> 20<=p -> payBand p q v -> fourFund d r h -> narrowSeed C u ->
 looseBand C (Z.to_N (u-tollL C)).
Proof.
 intros P C q u R L B [F T] N.
 destruct (price_cap d r h (F h ltac:(lia))) as [A J].
 destruct (price_cap d r (S h) (F (S h) ltac:(lia))) as [D E].
 pose proof (loose_lower P p v _ _ _ _ R L B A J D E (proj1 T) (proj1 (proj2 T))) as Z0.
 change (p4 C<=u-tollL C)%Z in Z0.
 unfold narrowSeed in N. unfold looseBand. rewrite Z2N.id by lia. lia.
Qed.
End lin3e739_lower.

Module lin3f31_pair.
Import Individual62 lin3e17_val lin3e20_zone lin3e51_sweepv lin3e111_marg lin3e525_tick lin3e707_cost lin3e714_reserve lin3e51_wakef lin3e731_render
 lin3e136_foldv lin3e131_foldw lin3f10_guard lin3e714_step lin3e714_train lin3e105_skel lin3f14_frozen lin3f17_item lin3f23_read lin3f27_link
 lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX
 lin3e554_source.initialUpper p4 BQ.
Definition feeOK1 P y :=
 (forall q,q<=limit P -> (BQ q<=Z.of_N y)%Z) /\ (Z.of_N y<=64*p4 (2*P+6))%Z /\ rN y=1.
Lemma p4_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma fee_small P y :
 128<=P -> (p4 P<=Z.of_N y<=p4 (2*P+6))%Z -> rN y=1 -> feeOK1 P y.
Proof.
 intros L [A B] R. split;[|split;[|exact R]].
 - intros q Q. pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Q;lia)). lia.
 - pose proof (p4_nonneg (2*P+6)). lia.
Qed.
Lemma bottom_unit1 mg P fr y q s :
 rOK mg -> 128<=P -> fr<>FV -> feeOK1 P y -> Z.to_nat (mg-536870912)+(P+40)<=q -> q+P+4<=limit P ->
 frontAt mg P fr q s ->
 exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
  margin (mg+1) (p4 (2*P+6)) (match fr with FE=>KV | _=>KE end) 0 (q+P+4) 1 e.
Proof.
 intros R0 L J (Fl & Fu & Fr) Q Lim H. unfold frontAt in *.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Jk:fK fr<>KV) by (destruct fr;try discriminate;congruence).
 destruct (lin3f17_item.paid_train mg (fK fr) (fH fr) R Jk P q s L ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
 unfold lin3f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (2*P+6) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (lin3e707_cost.small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 pose proof (p4_le P (2*P+6) ltac:(lia)) as Mn.
 pose proof (big_price (2*P+6) ltac:(lia)) as Bp.
 pose proof (Fl (q+P+1) ltac:(lia)) as A.
 replace (q+P+4) with (3+(q+P+1)) by lia.
 destruct fr;cbn [fK fH] in *;[| |congruence].
 - destruct (lin3e714_step.bank_end (mg+1) (p4 (2*P+6)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) ltac:(clear - R;lia)
     ltac:(clear - Mn S0;lia) Bp ltac:(clear - L Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
   rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
 - destruct (lin3e714_step.bank_end (mg+1) (p4 (2*P+6)) K1 1 (q+P+1) a y KE 0 (3+(q+P+1)) ltac:(lia)
     ltac:(lia) Bp ltac:(lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
   rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
Qed.
Lemma word_one r P q s g :
 let p:=2*P+3 in
 rOK r -> rOK (r+1) -> 128<=P -> Z.to_nat (r-536870912)+(Pnx P+35)<=q+p -> q+p<=limit (2*P+1) -> 64<=q ->
 bchk p g=true -> (BQ (q+p)<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z ->
 margin r (p4 (2*P+6)) KE 0 q 1 s ->
 exists b,vitemV s (Bword P g)=Some b /\
  margin (r+1) (p4 (Pnx P)) K1 1 (q+p+2) (rN (g-bneed p)) b.
Proof.
 intros p R0 R1 L Q U Q64 Chk Gp H.
 destruct (upper_room P q L ltac:(unfold p in U;lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 pose proof (p4_le (2*P+4) (2*P+6) ltac:(lia)) as Mn.
 pose proof (big_price (2*P+6) ltac:(lia)) as X1.
 assert (Sc2:(Z.of_N (6*lin3b1_jump.LpN p)+40<=32*p4 (2*P+6))%Z) by lia.
 destruct (frozen_one r (p4 (2*P+6)) 0 q p s g R0 X1 Q64 Rm Sc2 Chk H) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 assert (Lm:limit (2*P+1)<=limit (2*P+6)) by (apply limit_mono;lia).
 destruct (units_from r (2*P+6) 1 q 0 c p R0 ltac:(clear - L;lia) ltac:(unfold p;(clear - L;lia)) Q64 ltac:(clear - Lm U p;lia)
   ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (lift_any r (p4 (2*P+6)) (Pnx P) KE 1 (q+p) 2 d R0 (p4_nonneg _) ltac:(lia) Last) as Last2.
 destruct (end_false (r+1)%Z (p4 (Pnx P)) 1 (q+p) d (g-bneed p)%N R1 (big_price (Pnx P) ltac:(unfold Pnx;lia))
   ltac:(lia) Gp Last2) as (y & O & End).
 exists y. split;[|exact End].
 cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3f31_pair.

Module lin3f31_ten.
Import lin3e20_zone lin3e227_upper lin3f10_guard lin3e715_saved lin3e105_skel lin3e257_budget lin3f27_link lin3e739_pay lin3e572_start lin3e525_tick
 lin3e714_train lin3f31_pair.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Definition botGuard1 P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | Some y,Some g => fr=F1 /\ G=sixGap P /\ feeOK1 P y /\ wordOK P g
 | _,_ => botGuard P fr v
 end.
Definition botRoom P (v:lin3e257_budget.fields) q :=
 let '(_,_,a,b):=v in match a,b with Some _,Some _=>P+40<=q | _,_=>Pnx P+36<=q end.
Definition botLow P (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in match a,b with Some _,Some _=>3*P+9 | _,_=>0 end.
Lemma botRoom_weak P v q : Pnx P+36<=q -> botRoom P v q.
Proof. destruct v as [[[n G] [y|]] [g|]];unfold botRoom,Pnx;lia. Qed.
Lemma botRoom_mono P v q q' : q<=q' -> botRoom P v q -> botRoom P v q'.
Proof. destruct v as [[[n G] [y|]] [g|]];unfold botRoom;lia. Qed.
Definition tenGuard1 (mg:Z) D fr (w:list lev) lo hi fr10 bd yhi : Prop :=
 let C:=Pnx D in
 exists gs G oa ob u,
  w=(gs++[G],oa,ob)::singleton C u /\
  rOK mg /\ rOK (mg+3) /\ 128<=D /\ 64<=lo /\
  botRoom D (0,G,oa,ob) ((lo+length gs-gapAdj fr (length gs))-Z.to_nat (mg-536870912)) /\
  Z.to_nat (mg-536870910)+(C+38)<=lo+length gs-gapAdj fr (length gs)+botLow D (0,G,oa,ob) /\
  hi+length gs+3*D+12<=limit D /\ hi+length gs+3*D+C+10<=limit C /\
  hi+length gs+3*D+C+13<=yhi /\
  Forall (taggedGap D) gs /\
  botGuard1 D (afterGaps fr (length gs)) (0,G,oa,ob) /\
  botFront (afterGaps fr (length gs)) (0,G,oa,ob)=fr10 /\ fr10<>FV /\
  looseBand C (Z.to_N (u-tollL C)) /\ rN (Z.to_N (u-tollL C))=bd.
End lin3f31_ten.

Module lin3f80_f27_link.
Import Individual62 lin3b2_rle lin3e20_zone lin3e111_marg lin3e331_unit lin3e525_tick lin3e714_reserve lin3e715_saved lin3e51_wakef lin3e136_foldv
 lin3e131_foldw lin3f10_guard lin3e714_train lin3e107_cfold lin3e729_slots lin3e718_object lin3f15_lift lin3f23_read lin3f23_bottom lin3e93_sweep
 lin3f27_link.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX
 lin3e554_source.initialUpper p4 BQ.
Lemma bottom_zero mg P fr G q s :
 rOK mg -> 128<=P -> taggedGap (Pnx P) G -> Z.to_nat (mg-536870912)+(Pnx P+35)<=q -> S q<=limit (Pnx P) ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ (p4 (Pnx P)<=Z.of_nat len)%Z /\
  frontAt (mg+1) (Pnx P) (afterGaps fr 1) (q+1-gapAdj fr 1) e /\
  forall T,den (trailRuns [G] T) 0inf=obj (den T 0inf).
Proof.
 intros R0 L Gap Q Lim H.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 destruct (gaps_front (mg+1) (Pnx P) fr [G] q s ltac:(unfold rOK in R0;lia) ltac:(unfold Pnx;lia)
   (Forall_cons _ Gap (Forall_nil _)) ltac:(unfold Pnx in Q;lia) ltac:(cbn [length];lia) H1) as (e & E & M).
 do 2 eexists. exists e. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|].
 split;[destruct Gap as [[A _] _];cbn [tlenN];lia|]. split;[exact M|].
 intro T. rewrite trailRuns_den,markers. reflexivity.
Qed.
Lemma bottom_word mg P G g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> bigGap P G -> wordOK P g ->
 Z.to_nat (mg-536870911)+(2*P+39)<=q -> q+2*P+4<=limit (2*P+1) ->
 frontAt mg P FE q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+2*P+6) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L (Gl & Gu & Gr) (Chk & Wl & Wu & Wr) Q Lim H.
 destruct (large_word mg (p4 P) P q s G g R0 R2 (p4_nonneg P) L Q ltac:(lia)
   (conj (Gl q ltac:(lia)) Gu) Gr Chk (conj (Wl (S q+(2*P+3)) ltac:(lia)) Wu) H) as (a & e & Mk & It & End).
 rewrite Wr in End.
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[replace (q+2*P+6) with (q+(2*P+3)+3) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma bottom_fee mg P fr y q s :
 rOK mg -> 128<=P -> fr<>FV -> feeOK P y -> Z.to_nat (mg-536870912)+(Pnx P+31)<=q+P -> q+P+4<=limit P -> 64<=q ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) (match fr with FE=>FV | _=>FE end) (q+P+4) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J Fee Q Lim Q64 H.
 destruct (bottom_unit mg P fr y q s ltac:(unfold rOK in R0;lia) L J Fee Q64 Lim H) as (e & O & M).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+4) 3 e R0 (p4_nonneg P) ltac:(lia) M) as M1.
 do 2 eexists. exists e. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact M1|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Lemma bottom_pair mg P fr y g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> fr<>FV -> feeOK P y -> wordOK P g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+3*P+9-(match fr with FE=>1 | _=>0 end)) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L J Fee (Chk & Wl & Wu & Wr) Q Lim H.
 assert (R1:rOK (mg+1)) by (unfold rOK in *;lia).
 assert (R2':rOK (mg+1+1)) by (unfold rOK in *;lia).
 destruct (bottom_unit mg P fr y q s ltac:(unfold rOK in R0;(clear - R0;lia)) L J Fee ltac:(unfold Pnx in Q;(clear - L Q;lia)) ltac:(clear - L Lim;lia) H) as (e & O & M).
 set (q2:=q+P+4) in *.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L1.
 pose proof (limit_mono (2*P+1) (2*P+4) ltac:(lia)) as L2.
 destruct (upper_room P q2 L ltac:(unfold q2;lia)) as (Rm & Sc & _).
 pose proof (lift_any mg (p4 P) (2*P+4) _ _ q2 3 e R0 (p4_nonneg P) ltac:(unfold q2,Pnx in *;lia) M) as M1.
 set (b:=match fr with FE=>false | _=>true end).
 assert (A1:(lin3xs6_rel.liftR (mg+1) (p4 (Pnx P)) ((if b then q2 else q2-1)+(2*P+3)))).
 { apply lift_cost;[exact R1|]. unfold q2,Pnx in *. destruct b;(clear - L Q;lia). }
 assert (A2:(BQ ((if b then q2 else q2-1)+(2*P+3))<=Z.of_N (g-bneed (2*P+3))<=64*p4 (Pnx P))%Z).
 { split;[|exact Wu]. apply Wl. unfold q2. destruct b;lia. }
 assert (A3:if b then margin (mg+1) (p4 (2*P+4)) KE 0 q2 3 e else margin (mg+1) (p4 (2*P+4)) KV 0 q2 3 e).
 { unfold b. destruct fr;try congruence;exact M1. }
 destruct (frozen_lift (mg+1) (2*P+4) (p4 (Pnx P)) P b q2 e g R1 R2'
   ltac:(clear - L;lia) ltac:(clear;lia) ltac:(unfold q2;(clear - L Q;lia)) ltac:(unfold q2;(clear - L1 L2 Lim;lia)) Rm Sc Chk
   (big_price (Pnx P) ltac:(unfold Pnx;(clear - L;lia))) A1 A2 A3) as (a & It & End).
 rewrite Wr in End. replace (mg+1+1)%Z with (mg+2)%Z in End by lia.
 do 2 eexists. exists a.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split.
 - unfold frontAt. cbn [fK fH].
   replace (q+3*P+9-(match fr with FE=>1 | _=>0 end)) with ((if b then q2 else q2-1)+(2*P+3)+2)
     by (unfold b,q2;destruct fr;try congruence;(clear - L Q q2;lia)).
   exact End.
 - intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear. reflexivity.
Qed.
Theorem bottom_link mg P fr v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> botGuard P fr v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront fr v) q' e /\ q<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct v as [[[n G0] a] b].
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L1.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 unfold botGuard,botMg,botFront,slotRuns in *. destruct a as [y|],b as [g|];cbn [runsA runsB].
 - destruct G as (J & -> & Fee & W).
   destruct (bottom_pair mg P fr y g q s R0 R2 L J Fee W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|].
   split;[destruct fr;lia|exact D].
 - destruct G as (J & -> & Fee).
   destruct (bottom_fee mg P fr y q s R0 L J Fee ltac:(lia) ltac:(lia) ltac:(unfold Pnx in Q;lia) H)
     as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[(clear - L;lia)|exact D].
 - destruct G as (-> & Gb & W).
   destruct (bottom_word mg P G0 g q s R0 R2 L Gb W ltac:(unfold Pnx in Q;lia) ltac:(lia) H)
     as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct (bottom_zero mg P fr G0 q s R0 L G ltac:(lia) ltac:(lia) H) as (o & l & e & Run & Len & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|].
   split;[pose proof (gapAdj_le fr 1);lia|exact D].
Qed.
End lin3f80_f27_link.

Module lin3f80_f31_pair.
Import Individual62 lin3b2_rle lin3e20_zone lin3e525_tick lin3f10_guard lin3e714_train lin3e718_object lin3f23_bottom lin3f27_link lin3f31_pair.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX
 lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Theorem bottom_pair1 mg P y g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> feeOK1 P y -> wordOK P g ->
 Z.to_nat (mg-536870912)+(P+40)<=q -> q+3*P+12<=limit P ->
 frontAt mg P F1 q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+3*P+9) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L Fee (Chk & Wl & Wu & Wr) Q Lim H.
 assert (R1:rOK (mg+1)) by (unfold rOK in *;lia).
 destruct (bottom_unit1 mg P F1 y q s R0 L ltac:(discriminate) Fee Q ltac:(lia) H) as (e & O & M).
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L1.
 destruct (word_one (mg+1) P (q+P+4) e g R1 ltac:(replace (mg+1+1)%Z with (mg+2)%Z by (clear;lia);exact R2) L
   ltac:(unfold Pnx in *;(clear - Q;lia)) ltac:(clear - L1 Lim;lia) ltac:(clear - L Q;lia) Chk
   (conj (Wl (q+P+4+(2*P+3)) ltac:(clear - L1 Lim;lia)) Wu) M) as (a & It & End).
 rewrite Wr in End. replace (mg+1+1)%Z with (mg+2)%Z in End by lia.
 do 2 eexists. exists a.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split.
 - unfold frontAt. cbn [fK fH]. replace (q+3*P+9) with (q+P+4+(2*P+3)+2) by lia. exact End.
 - intro T. rewrite (view_unit [sixGap P] P y _ ltac:(clear - L;lia)),frozen_rear. reflexivity.
Qed.
End lin3f80_f31_pair.

Module lin3f80_f31_ten.
Import lin3b2_rle lin3e20_zone lin3f10_guard lin3e729_slots lin3f27_link lin3e714_train lin3f31_ten.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Theorem bottom_link1 mg P fr v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> botGuard1 P fr v -> botRoom P v (q-Z.to_nat (mg-536870912)) -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront fr v) q' e /\ q+botLow P v<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct v as [[[n G0] a] b].
 destruct a as [y|],b as [g|];
  try (destruct (lin3f80_f27_link.bottom_link mg P fr _ q s R0 R2 L G ltac:(clear -Q;cbn [botRoom] in Q;lia) Lim H) as (o & l & e & q' & Run & M & W & D);
       exists o,l,e,q';split;[exact Run|];split;[exact M|];split;[cbn [botLow];lia|exact D]).
 destruct G as (-> & -> & Fee & W).
 destruct (lin3f80_f31_pair.bottom_pair1 mg P y g q s R0 R2 L Fee W ltac:(clear -Q;cbn [botRoom] in Q;lia) Lim H) as (o & l & e & Run & M & D).
 exists o,l,e. exists (q+3*P+9). split;[exact Run|]. split;[exact M|]. split;[cbn [botLow];lia|exact D].
Qed.
End lin3f80_f31_ten.
