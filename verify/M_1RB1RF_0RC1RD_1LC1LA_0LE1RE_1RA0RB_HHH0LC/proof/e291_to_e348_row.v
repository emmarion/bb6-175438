(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e105_to_e107_skel e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e210_to_e221_start e221_to_e613_wide e227_to_e335_child e227_to_e610_mature e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_h81_walk e246_to_i25_sizes e250_to_e406_cover e252_to_e391_range e259_to_i38_budget
 e261_to_e355_merge e264_to_e297_weight e267_to_e581_range e272_to_e317_one e274_to_e318_result e275_to_e348_fourth e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e290_to_e549_weight e292_to_e624_price e293_to_e347_tail e300_to_e303_period e304_to_e309_five e305_to_e311_small e305_to_e312_root
 e305_to_e568_ratio e307_to_xi2_seed e30_to_e40_chk e313_entry_to_entry e313_to_e593_input e315_to_e316_place e315_to_e406_one e322_to_e345_three
 e331_pack_to_pack e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e51_to_e111_item e51_to_e93_frz e74_to_e196_spill e83_to_e89_tokj
 e89_to_e701_range m1_to_m2_reent.
From L3 Require lin3e305_allow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e291_tower.
Import lin3e41_fin lin3e221_loop lin3e257_measured lin3e237_affine lin3e243_affine lin3e236_fresh lin3e262_seed lin3e256_join lin3e254_loop
 lin3e255_base lin3e291_join.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rows4 ka w t a j e :=
 [lowD ka w;middle ka t;d4K ka a j e].
Local Opaque lin3e27_law.CD lin3e16_child.FF lin3e39_link.kapN lin3e27_geo.lamNext lin3e39_link.phiG lin3e39_link.EXG lin3e227_relay.balanceAt Nat.add
 Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem from_stack4 n N k i t m l Rt r h u rs y v H b st c w w' a j e :
 let ka:=level n in
 u<=h -> b<=H ->
 Stack4 n N k i t m l Rt r h u rs y v H b st c ->
 exists xs z, length xs=m /\
 TowerAt n N k i t l Rt (rows4 ka w w' a j e) [freshL xs z;freshL rs y;st] c.
Proof.
 intros ka E J (S4 & A4 & Ne & _ & Sync & _ & S3 & A3 & xs & g & Len & X & _ & F & B & L).
 fold ka in A3,A4,S3,S4,F,B,L,Sync.
 pose proof (fresh_middle ka w' rs y _ st Ne (proj1 A3) Sync (S4 b J) A4) as Top.
 set (z:=N.to_nat g) in *.
 assert (Eq:(15*shift3 ka u r=signed3 ka (last xs 0%Z) (Z.of_nat (z-2)))%Z).
 { replace (Z.of_nat (z-2)) with (Z.of_N (N.of_nat (z-2))) in B |- * by lia.
   exact (fresh_equation (lowD ka w) (last xs 0%Z) (N.of_nat (z-2)) _ B). }
 pose proof (ready_link ka w xs z _ (freshL rs y) X (proj1 (proj1 L)) (proj1 A3) F Eq
   A3 (proj2 (proj2 (proj1 (S3 u E))))) as Low.
 exists xs,z. split;[exact Len|]. split.
 - exact (conj (proj1 Low) (conj (proj1 (proj2 Low)) Top)).
 - exact L.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP.
End lin3e291_tower.

Module lin3e296_stack.
Import lin3e259_block lin3e264_layout lin3e264_step lin3e259_index lin3e255_tick lin3e262_seed lin3e257_measured lin3e263_live lin3e287_level
 lin3e295_lift lin3e254_affine lin3e254_loop lin3e38_k2 lin3e38_up lin3e236_fresh lin3e221_loop lin3e41_tow lin3e41_fin lin3e268_profile
 lin3e257_budget lin3e263_age lin3e263_scheme lin3e291_tower lin3e296_summit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e137_cnt.cntA summit shift4 TInv lin3e254_series.series4.
Theorem ready_stack n N l Rt r h u rs y v H b st c w w' a j e A Q skip :
 let ka:=level n in let Q1:=Q/4 in
 let D:=table_at ka w (ka+7) (ka+8) w' a j e in
 let p:=higher ka a j e in
 u<=h -> b<=H -> extraCount skip Q=1 -> clockAt Q=0 -> clockAt Q1=0 ->
 length rs=markerAt (A/4) Q1 -> length (rsOf st)=1 ->
 dated created (Q1/4-skip) (brief st) ->
 Stack4 n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) (markerAt A Q)
    l Rt r h u rs y v H b st c ->
 compactInv n N l Rt (lowD ka w) (lin3e262_seed.middle ka w') p A skip Q (brief st) c /\
 summit 2 D (established A 1 skip) Q (currentR ka A Q) 15=shift4 ka b v.
Proof.
 intros ka Q1 D p E J Ext C F M Len T P.
 pose proof (proj2 (proj1 (proj2 P))) as Top.
 destruct (from_stack4 n N _ _ _ _ l Rt r h u rs y v H b st c w w' a j e E J P)
   as (xs & g & X & W).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (L:TowD (rows4 ka w w' a j e)).
 { split;[exact (root_ok ka _ _ _ K)|]. split;[exact (ch23_K ka _ _ _ _ _ _ K)|exact (tow34_K ka _ _ _ _ _ _ K)]. }
 assert (U:upperTime (established A 1 skip) Q=Q1) by (unfold upperTime,Q1;cbn [omitted];lia).
 split.
 - unfold compactInv,layout. rewrite Ext.
   change (LiveInv n N l Rt (lowD ka w::lin3e262_seed.middle ka w'::p 0::[]) A 1 skip Q (brief st) c).
   unfold p. cbn [higher].
   refine (enter_live n N l Rt (ka+5) (ka+6) w [lin3e262_seed.middle ka w';d4K ka a j e]
    [freshL xs g;freshL rs y;st] A 1 skip Q (brief st) c L _ W).
   cbn [timed]. rewrite U.
   exact (conj (conj I (conj (eq_sym C) X))
          (conj (conj I (conj (eq_sym F) M)) (conj T (conj eq_refl eq_refl)))).
 - refine (three_counter (lowD ka w) (lin3e262_seed.middle ka w') (d4K ka a j e)
    (freshL xs g) (freshL rs y) st (currentR ka A Q) (shift4 ka b v) (established A 1 skip) Q D eq_refl eq_refl eq_refl
    L (hres2_K ka K) (proj1 W) (proj2 (proj1 (proj2 W))) Top Len eq_refl eq_refl X _).
   rewrite U. exact M.
Qed.
End lin3e296_stack.

Module lin3e304_criterion.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e39_inst lin3e263_period lin3e264_layout lin3e281_clock lin3e283_scheme
 lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_clock lin3e287_level
 lin3e38_k2 lin3e290_sizes lin3e27_geo lin3e303_exact lin3e303_scalar lin3e304_scan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque vL lin3e303_number.ceiling lin3e303_bound.tower_bound scheduled rows_at lin3e227_relay.balanceAt cntA lin3e287_test.first_input sized.
Definition periods_fit ka A b m r periods :=
 scan ka A b periods 0 (S m) (vL (lamT 0) (kapT ka 0) r).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Theorem period_criterion periods n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let Table:=table_at ka v x u y a j w in let r:=currentR ka A Q in
 0<periods -> 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (sized (S m) Table z Q r (periods*q) <-> periods_fit ka A b m r periods).
Proof.
 intros ka N q Q d f p ds z Table r Pos J [X T].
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
 pose proof (scan_equiv (S m) (profile d f p) z Q r st t top ka A b 0 periods) as R.
 cbv zeta in R. rewrite profile_tail in R. cbn [profile] in R.
 specialize (R D (hres2_K ka K) (proj1 T) Head X W Pos).
 exact (R (fun h=>numeric_table ka v x u y a j w h) eq_refl eq_refl).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Theorem one_period n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in let r:=currentR ka A Q in
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (periods_fit ka A b m r 1 <-> enough_weight ka A b m r).
Proof.
 intros ka N q Q d f p ds z r J H.
 pose proof (period_criterion 1 n irr l Rt v x u y a j w A b m top c ltac:(lia) J H) as T.
 cbv zeta in T. rewrite Nat.mul_1_l in T. etransitivity;[exact (iff_sym T)|].
 exact (level_criterion n irr l Rt v x u y a j w A b m top c J H).
Qed.
End lin3e304_criterion.

Module lin3e304_cap.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e39_inst lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile
 lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level lin3e38_k2 lin3e290_sizes lin3e27_geo lin3e38_fin lin3e303_scalar
 lin3e304_criterion lin3e304_cut lin3e238_formula.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K cntA rows_at.
Lemma returned_positive ka A Q v rs :
 3<=ka -> Firstd (lowD ka v) (currentR ka A Q) rs ->
 (0<vL (lamT 0) (kapT ka 0) (currentR ka A Q))%Z.
Proof.
 intros K H. assert (L:(lo2K ka<=currentR ka A Q)%Z) by exact (proj1 (proj2 H)).
 change (0<vL lam2 (kap2K ka) (currentR ka A Q))%Z.
 pose proof (kap_positive ka K). unfold lo2K in L. unfold vL,lam2. lia.
Qed.
Local Opaque vL sized enough_weight.
Theorem capacity_cutoff n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let Table:=table_at ka v x u y a j w in let r:=currentR ka A Q in
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 exists h, (enough_weight ka A b m r <-> 0<h) /\
   forall periods, 0<periods ->
     (periods_fit ka A b m r periods <-> periods<=h) /\
     (sized (S m) Table z Q r (periods*q) <-> periods<=h).
Proof.
 intros ka N q Q d f p ds z Table r J H.
 assert (Pos:(0<vL (lamT 0) (kapT ka 0) r)%Z).
 { destruct H as [X T]. fold ka in T,X.
   set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
   destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
   apply (returned_positive ka A Q v (rsOf st) ltac:(unfold ka,level;lia)).
   exact (proj2 (proj1 (proj2 T))). }
 destruct (scan_cutoff ka A b 0 (S m) _ Pos) as [h Cut].
 exists h. split.
 - etransitivity;[exact (iff_sym (one_period n irr l Rt v x u y a j w A b m top c J H))|].
   exact (Cut 1 ltac:(lia)).
 - intros periods P. split;[exact (Cut periods P)|].
   etransitivity;[exact (period_criterion periods n irr l Rt v x u y a j w A b m top c P J H)|].
   exact (Cut periods P).
Qed.
End lin3e304_cap.

Module lin3e304_horizon.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e41_fin lin3e257_forget lin3e261_birth lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth
 lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_lifts lin3e288_class
 lin3e288_group lin3e287_level lin3e288_table lin3e297_offer lin3e298_table lin3e20_zone lin3e227_upper lin3e299_loose lin3e228_loop lin3e298_range
 lin3e281_clear lin3e290_sizes lin3e300_group lin3e295_lift lin3e289_level lin3e298_depth lin3e296_ready lin3e294_result lin3e292_choose lin3e293_walk
 lin3e301_hit lin3e303_period lin3e304_criterion lin3e304_cap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Horizon depth := forall m n irr l Rt v x u y a j w A b Q top c look i span,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 let t:=cycle_length m in let T:=16*b+t in let start:=empty_top z (snd answer) in
 let next:=delayed A b m 1 in let last:=D (S m) in
 let feed0:=currentR ka A T in let token:=terminal_input (S m) D next T feed0 in
 let offer:=new_offer last token start in let post:=new_top last token start in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 2*pairsAt A T=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R mid h, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 c -[tm]->+ mid /\ DatedInv n N l R (shelf d f p m) A next T start mid /\
 loaded last start /\
 (forall periods,0<periods ->
   (periods_fit ka A b m feed0 periods <-> periods<=h) /\
   (sized (S m) D next T feed0 (periods*t) <-> periods<=h)) /\
 (forall k, 0<h -> regular last -> lin3e288_lifts.gates last ->
 2<=k -> window ka (indexAt A T) (waitingAt A T) (t-1+k) ->
 2*pairsAt A (T+t)<=N ->
 2*pairsAt A (T+t)=2*pairsAt A Q+8*(i+1)+2^cycle_depth m /\
 loaded last post /\ (4100<=offer-tollL (Pnx (dP last)))%Z /\
 (forall e,dP e=Pnx (dP last) -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, mid -[tm]->+ dst /\ c -[tm]->+ dst /\
 DatedInv n N l (runsZ (Pnx (dP last)) [loose (Pnx (dP last)) offer] R)
    (shelf d f p m) A next (T+t) post dst).
Theorem depth_horizon depth : DepthInv depth -> Horizon depth.
Proof.
 intros Inv m n irr l Rt v x u y a j w A b Q top c look i span.
 intros ka N d f p D mode r q z tokenIn answer t T start next last feed0 tok offer post
    K I0 Entry.
 destruct (proj2 Inv m n irr l Rt v x u y a j w A b Q top c look i span K I0 Entry)
   as (N1 & Length & R & mid & Right & _ & _ & Run & Stop & E).
 destruct Entry as (_ & Date & _ & U & B & _ & _ & _ & Cost & _ & _ & Pay & Test & Sep & _).
 rewrite Date in Stop,N1,Cost.
 destruct (upper_regular ka v x u y a j w m ltac:(unfold ka,level;(clear;lia))) as [A0 [_ M]].
 pose proof (finish_gap last tokenIn z span A0 M Pay Test Sep) as Gap.
 assert (Start:loaded last start) by exact (loaded_gap last span (markers z) _ Sep Gap).
 destruct (capacity_cutoff n irr l R v x u y a j w A b m start mid Cost Stop)
   as (h & Limit & All).
 split;[exact N1|]. split;[exact Length|].
 exists R,mid,h. split;[exact Right|]. split;[exact Run|]. split;[exact Stop|].
 split;[exact Start|]. split;[exact All|].
 intros k Pos Reg Gates L W J. pose proof (proj2 Limit Pos) as High.
 assert (G:uniform (S (S m)) D).
 { intros j0 H. destruct (Nat.eq_dec j0 (S m)) as [->|Ne].
   - exact (conj Reg Gates).
   - exact (U j0 ltac:(clear - H Ne;lia)). }
 destruct (scalar_period n irr l R v x u y a j w A b m start span mid k
    B G L W J Stop E High Start)
    as (Rich & Count & Price & Fail & dst & Path & End).
 split;[rewrite <-N1;exact Count|].
 split;[exact Rich|]. split;[exact Price|]. split;[exact Fail|].
 exists dst. split;[exact Path|].
 exact (conj (progress_trans _ _ _ _ Run Path) End).
Qed.
Definition CapacityDepth d := DepthInv d /\ Horizon d.
Theorem capacity_successor d :
 3<=d -> CapacityDepth d -> CapacityDepth (S d).
Proof.
 intros L [H _]. pose proof (depth_successor d L H) as N.
 exact (conj N (depth_horizon _ N)).
Qed.
Theorem all_capacities d : 3<=d -> CapacityDepth d.
Proof.
 intro L. induction L.
 - pose proof (each_depth 3 (le_n _)) as Base. exact (conj Base (depth_horizon _ Base)).
 - apply capacity_successor;assumption.
Qed.
End lin3e304_horizon.

Module lin3e305_fits.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e304_drift lin3e305_rate lin3e305_weight lin3e304_prefix lin3e305_transfer
 lin3e304_scan lin3e305_allow.
Local Open Scope Z_scope.
Local Opaque lamT row_scale threshold depth_unit.
Lemma row_fits ka i N t V E :
 (3<=ka)%nat -> 0<=V ->
 4+2*Z.of_nat N+152*depth_unit i*Z.of_nat t<=E ->
 2^E*V<=row_scale ka i ->
 drift (lamT i) (threshold ka i) V N t.
Proof.
 intros K H B W. pose proof (threshold_room ka i K) as T.
 pose proof (scale_pos ka i). pose proof (depth_pos i).
 set (p:=2*Z.of_nat N) in *. set (q:=152*depth_unit i*Z.of_nat t) in *.
 assert (P:0<=p) by (unfold p;lia). assert (Q:0<=q) by (unfold q;nia).
 assert (Y:2^p*2^q*V<threshold ka i).
 { assert (G:2^4*(2^p*2^q*V)<=row_scale ka i).
   { rewrite !Z.mul_assoc,<-!Z.pow_add_r by lia.
     eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact H|apply Z.pow_le_mono_r;lia]. }
   change (2^4) with 16 in G. lia. }
 unfold drift. pose proof (lamT_ge i) as D. set (l:=lamT i) in *.
 eapply Z.le_lt_trans with ((2^p*l^Z.of_nat N)*2^q*V).
 - apply Z.mul_le_mono_nonneg_r;[exact H|].
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;unfold muL;lia.
   + exact (mu_growth l N D).
   + apply Z.pow_nonneg;pose proof (lamNext_ge l D);lia.
   + exact (period_rate i t).
 - replace (2^p*l^Z.of_nat N*2^q*V) with (l^Z.of_nat N*(2^p*2^q*V)) by ring.
   eapply Z.lt_le_trans;[apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y]|].
   apply Z.mul_le_mono_nonneg_r;[lia|apply Z.pow_le_mono_r;lia].
Qed.
Local Opaque allowance lin3e302_rise.upward.
Theorem scan_fits ka A b J i n V :
 (3<=ka)%nat -> 0<=V -> 2^allowance A b J i n*V<=row_scale ka i ->
 scan ka A b J i n V.
Proof.
 intro K. revert i V. induction n as [|n IH];intros i V B H.
 - exact (row_fits _ _ _ _ _ _ K B (allowance_local A b J i 0) H).
 - split.
   + exact (row_fits _ _ _ _ _ _ K B (allowance_local A b J i (S n)) H).
   + apply IH;[apply weight_nonneg;[apply lamT_ge|exact B]|].
     eapply transfer_step;[apply markers_nonzero|exact B|apply allowance_pos|apply allowance_step|exact H].
Qed.
End lin3e305_fits.

Module lin3e305_window.
Import lin3e38_k2 lin3e238_formula lin3e20_zone lin3e35_kap lin3e305_rate lin3e305_allow lin3e305_fits lin3e224_guard lin3e38_fin lin3e228_capacity
 lin3e228_loop lin3e259_block lin3e227_relay lin3e304_criterion lin3e305_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition linear_room A b m J j :=
 (152*J+49)*4^(S m)+3*A+20*b<=35*j+38.
Lemma bits_room A b m J j :
 linear_room A b m J j ->
 (allowance A b J 0 (S m)+1<=35*Z.of_nat j)%Z.
Proof.
 unfold linear_room,allowance,depth_unit,expense.
 change (Z.of_nat (4^0)) with 1%Z. intros H.
 apply Nat2Z.inj_le in H.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in H.
 repeat rewrite Nat2Z.inj_add in H. lia.
Qed.
Local Opaque lin3e27_geo.vL lin3e92_inv.remT.
Theorem window_periods ka A b m J j Q :
 3<=ka -> window ka (indexAt A Q) (waitingAt A Q) j ->
 linear_room A b m J j -> periods_fit ka A b m (currentR ka A Q) J.
Proof.
 intros K W L. set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *.
 pose proof (window_checks _ _ _ _ K W) as G.
 pose proof (last_weight _ _ _ _ K G) as F.
 destruct (G 0 (Nat.le_0_l _)) as (B & M & E).
 rewrite !Nat.add_0_r in B,M,E.
 pose proof (upper_guard _ _ _ K B M E) as H.
 pose proof (upper_range _ _ H) as U.
 destruct H as (_ & R & _ & Pos).
 assert (Y:(0<=balanceAt ka i t)%Z).
 { eapply Z.le_trans;[|exact R]. unfold lo2K. lia. }
 apply scan_fits;[exact K|exact Pos|].
 refine (sufficient_bits j (kap2K ka) (balanceAt ka i t) (M2K ka)
    (4^Z.of_nat (Pnx (PK ka))) _ Y _ _ _ (allowance_pos _ _ _ _ _) (bits_room _ _ _ _ _ L) F).
 - pose proof (kap_positive ka K). lia.
 - exact (Z.le_trans _ _ _ Y U).
 - unfold M2K. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
End lin3e305_window.

Module lin3e305_after.
Import lin3e228_loop lin3e259_block lin3e304_criterion lin3e284_period lin3e305_window lin3e221_loop lin3e137_cnt lin3e305_chunks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition long_enough A b m J look :=
 (152*J+49)*4^(S m)+3*A+20*b<=35*look+3.
Lemma look_budget A b m J look :
 0<J -> long_enough A b m J look ->
 3<=look /\ J*cycle_length m+2<=look /\ linear_room A b m J (look-1).
Proof.
 unfold long_enough,linear_room,cycle_length. rewrite (Nat.pow_succ_r' 4 (S m)).
 pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)). intros U B.
 assert (4<=4^S m) by (rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 4 m ltac:(lia));lia).
 split;[nia|]. split;nia.
Qed.
Local Opaque level cntA currentR.
Theorem after_window n irr A b m Q look i J :
 let ka:=level n in let T:=16*b+cycle_length m in let t:=cycle_length m in
 3<=ka -> 2<=A -> Q+i+1=T ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 0<J -> long_enough A b m J look ->
 periods_fit ka A b m (currentR ka A T) J /\
 2*pairsAt A (T+J*t)<=cntA (S n) irr /\
 2*pairsAt A (T+t)<=cntA (S n) irr /\
 2<=look-t /\ window ka (indexAt A T) (waitingAt A T) (t-1+(look-t)).
Proof.
 intros ka T t K B D W P L.
 destruct (look_budget _ _ _ _ _ P L) as (U & N & G). fold t in N.
 pose proof (forward_window A Q i look ka B W U) as V. rewrite D in V.
 assert (F:0<t) by (unfold t,cycle_length;pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia));lia).
 split;[exact (window_periods ka A b m J (look-1) T K V G)|].
 split;[eapply window_chunks;[exact V|lia]|].
 split;[eapply window_chunks;[exact V|nia]|].
 split;[nia|]. replace (t-1+(look-t)) with (look-1) by nia. exact V.
Qed.
End lin3e305_after.

Module lin3e305_link.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e41_fin lin3e261_birth lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_live
 lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_lifts lin3e288_class lin3e288_group
 lin3e287_level lin3e297_offer lin3e298_table lin3e20_zone lin3e227_upper lin3e299_loose lin3e281_clear lin3e290_sizes lin3e300_group lin3e295_lift
 lin3e289_level lin3e296_ready lin3e294_result lin3e292_choose lin3e293_walk lin3e304_criterion lin3e304_horizon lin3e305_after.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem paid_horizon depth J m n irr l Rt v x u y a j w A b Q top c look i span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 let t:=cycle_length m in let T:=16*b+t in let start:=empty_top z (snd answer) in
 let next:=delayed A b m 1 in let last:=D (S m) in
 let feed0:=currentR ka A T in let token:=terminal_input (S m) D next T feed0 in
 let offer:=new_offer last token start in let post:=new_top last token start in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 0<J -> long_enough A b m J look -> regular last -> lin3e288_lifts.gates last ->
 2*pairsAt A (T+J*t)<=N /\
 2*pairsAt A T=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R mid h, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 c -[tm]->+ mid /\ DatedInv n N l R (shelf d f p m) A next T start mid /\
 loaded last start /\ J<=h /\
 (forall periods,0<periods ->
   (periods_fit ka A b m feed0 periods <-> periods<=h) /\
   (sized (S m) D next T feed0 (periods*t) <-> periods<=h)) /\
 2*pairsAt A (T+t)=2*pairsAt A Q+8*(i+1)+2^cycle_depth m /\
 loaded last post /\ (4100<=offer-tollL (Pnx (dP last)))%Z /\
 (forall e,dP e=Pnx (dP last) -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, mid -[tm]->+ dst /\ c -[tm]->+ dst /\
 DatedInv n N l (runsZ (Pnx (dP last)) [loose (Pnx (dP last)) offer] R)
    (shelf d f p m) A next (T+t) post dst.
Proof.
 intros ka N d f p D mode r q z tokenIn answer t T start next last feed0 tok offer post
    K I0 Entry Pos L Reg Gates.
 destruct (proj2 (all_capacities depth K) m n irr l Rt v x u y a j w A b Q top c look i span K I0 Entry)
    as (Size & Fit & R & mid & h & Right & Path & H & Load & Cut & Run).
 destruct Entry as (_ & Date & _ & _ & B & _ & _ & W & _).
 destruct (after_window n irr A b m Q look i J ltac:(unfold level;lia) B Date W Pos L)
    as (Fits & All & Budget & Look & Window).
 pose proof (proj1 (proj1 (Cut J Pos)) Fits) as HJ.
 split;[exact All|]. split;[exact Size|]. split;[exact Fit|].
 exists R,mid,h. split;[exact Right|]. split;[exact Path|]. split;[exact H|].
 split;[exact Load|]. split;[exact HJ|]. split;[exact Cut|].
 exact (Run (look-t) (Nat.lt_le_trans 0 J h Pos HJ) Reg Gates Look Window Budget).
Qed.
End lin3e305_link.

Module lin3e346_dated.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e259_block lin3e283_scheme lin3e283_live lin3e263_scheme lin3e263_age lin3e259_index
 lin3e257_measured lin3e258_scale lin3e283_age lin3e313_peel lin3e313_column lin3e283_request lin3e312_block lin3e312_dates lin3e284_shelf
 lin3e288_profile lin3e312_cut String lin3e315_witness lin3e319_cut lin3e42_fast lin3e38_lvl lin3e312_cycle lin3e221_start lin3e341_stored
 lin3e343_before lin3e290_peak lin3e290_sizes lin3e300_group lin3e298_table lin3e346_reset lin3e345_join lin3e346_frozen lin3e264_layout.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition D5 := standard 5 3 3 0.
Definition feed5 z Q := terminal_input 2 D5 z Q (currentR 5 8 Q).
Definition stamp80 := delayed 8 1 1 1.
Local Opaque lin3e137_cnt.cntA currentR lin3e257_jump.jumpR fits_at lin3e259_origin.incoming rows_at.
Lemma read_high l Rt top c z Q q :
 1<=extraCount 1 Q ->
 clockAt Q=0 -> clockAt (age z Q)=0 ->
 DatedInv 1 count5 l Rt stack5 8 z Q top c ->
 sized 2 D5 z Q (currentR 5 8 Q) q ->
 LvD high5 /\ fixedClass high5 /\
 fits_at high5 (source (over (over z))) (age (over z) (age z Q)) (feed5 z Q) (q/4/4) /\
 exists u, brief u=top /\ InvLd high5 u /\ Firstd high5 (feed5 z Q) (rsOf u) /\
 dated (source (over (over z))) (age (over z) (age z Q)) (brief u).
Proof.
 intros X C E T Size.
 pose proof (dated_budget 1 count5 l Rt stack5 8 z Q top c T) as J.
 unfold count5 in J.
 pose proof (shelf_ok 1 true Q 8 1 14 15 0 3 12 13 3 1 X J) as L.
 pose proof (dated_witness 2 D5 1 count5 l Rt 8 z Q top c 2
  (ex_intro _ 3 eq_refl) L T (le_n 2)) as W.
 pose proof (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 L))))))) as K.
 cbv zeta in W. cbn [target] in W. unfold next_cash in W. rewrite C,E in W.
 destruct (third_row (lowD 5 3) row5 high5 z Q (feed5 z Q) top
   (rows_at stack5 z Q (currentR 5 8 Q) top)
   (countAt (source (over (over z))) (age (over z) (age z Q))) (proj1 T) W) as [D Y].
 exact (conj D (conj K (conj (proj2 (proj2 Size)) Y))).
Qed.
Theorem charge80 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp80 80 top c ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 Reserve (PL 5 3) (new_top high5 (feed5 stamp80 80) top).
Proof.
 intros T S0.
 destruct (read_high l Rt top c stamp80 80 64 (entry_count 1 1 0) eq_refl eq_refl T S0)
   as (D & K & F & u & <- & I0 & R & A).
 exact (high_four high5 _ _ _ _ D (regA_PL 5 3 ltac:(clear;lia)) high_res K I0 R A eq_refl F).
Qed.
Theorem frozen144 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 Reserve (PL 5 3) top -> HighB (PL 5 3) (out5 top).
Proof.
 intros T B.
 pose proof (cycle_numbers 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 51 T) as Z0.
 cbv zeta in Z0. rewrite num144 in Z0.
 pose proof (proj2 Z0 (proj1 first_miss)) as Size.
 destruct (read_high l Rt top c stamp5 144 51 (entry_count 1 1 1) eq_refl eq_refl T Size)
   as (D & K & F & u & <- & I0 & R & A).
 exact (frozen_three high5 _ _ _ _ D (regA_PL 5 3 ltac:(clear;lia)) high_res K I0 R A eq_refl F B).
Qed.
End lin3e346_dated.

Module lin3e347_word.
Import lin3e38_lvl lin3b2_rle lin3e20_zone lin3e227_upper lin3e123_tg lin3e51_sweepv lin3e111_item lin3e336_object lin3e123_data lin3e123_chk
 lin3e344_train lin3e344_word lin3e293_walk lin3e292_choose lin3e251_size lin3e299_loose lin3e17_val lin3e331_unit lin3e336_piece lin3e336_front
 lin3e347_tail.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition last_size P p := S (p+S (S P)).
Definition last_item P e := A (long_train P) 1 (2*Z.of_nat e+4) (2*Z.of_nat e+5).
Definition last_gap e g := inGZ g (1%nat,(2^(2*Z.of_nat e+4))%Z,(2^(2*Z.of_nat e+5))%Z).
Lemma last_match P e g :
 1<=P -> last_gap e g ->
 inItB (pack_row P [] g) (toIt (last_item P e)).
Proof.
 intros H A0. unfold pack_row,packA,last_item,A. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. exact (conj (long_segments _ H) A0).
Qed.
Lemma close_tail P p u R :
 let e:=last_size P p in let g:=Z.to_N (u-tollL P) in
 1<=P -> 3<=e -> last_gap e g ->
 afterWord false (sizeAt false (S P) p)=den R 0inf ->
 last_one=[last_item P e] -> r5_ss=terminal_train e ->
 rest_classes last_one (runsZ P [loose P u] R).
Proof.
 intros e g H L U W A0 B.
 change (afterWord false (S e)=den R 0inf) in W.
 rewrite terminal_word in W by lia.
 exists [pack_row P [] g],(dtsN (S e)),0%N. split.
 - change (den (placed_run P g R) 0inf=itemsV [pack_row P [] g;XO (OA (dtsN (S e)) 0%N)] 0inf).
   unfold placed_run. rewrite trailRuns_den,(packed_unit _ _ _ _ H),<-W. reflexivity.
 - rewrite A0,B. split;[constructor;[exact (last_match _ _ _ H U)|constructor]|].
   exact (terminal_segments _ L).
Qed.
Definition outer5 := Pnx (PL 5 3).
Definition width5 := last_size outer5 scale256.
Lemma sizes121 :
 1<=outer5 /\ 3<=width5 /\ last_one=[last_item outer5 width5] /\
 r5_ss=terminal_train width5.
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (X:N.of_nat outer5=4018856%N) by (unfold outer5,Pnx;lia).
 assert (D:N.of_nat (outer5-1)=4018855%N) by lia.
 pose proof size256.
 assert (Y:N.of_nat width5=7007446%N) by (unfold width5,last_size;lia).
 assert (T:Z.of_nat width5=7007446%Z) by lia.
 assert (V:N.of_nat (width5-3)=7007443%N) by lia.
 split;[lia|]. split;[lia|]. split.
 - unfold last_item,long_train. rewrite X,D,T. reflexivity.
 - unfold terminal_train. rewrite Y,V. reflexivity.
Qed.
End lin3e347_word.

Module lin3e347_join.
Import String lin3e38_lvl lin3e227_upper lin3e123_tg lin3e347_word lin3e251_size lin3e20_zone lin3e306_gap.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
Definition price121 u :=
 let x:=(u-tollL outer5)%Z in
 (x mod 4=1 /\ 2^14014896<=x<=2^14014897)%Z.
Lemma exact_class x a b :
 (4100<=x)%Z -> (x mod 4=1 /\ a<=x<=b)%Z ->
 inGZ (Z.to_N x) (1%nat,a,b).
Proof. unfold inGZ,lin3e105_skel.rN. intros. split;lia. Qed.
Local Opaque Z.pow.
Lemma exact121 u :
 short_gap outer5 u -> price121 u ->
 last_gap width5 (Z.to_N (u-tollL outer5)).
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (X:N.of_nat outer5=4018856%N) by (unfold outer5,Pnx;lia).
 pose proof size256 as S256.
 assert (T:Z.of_nat width5=7007446%Z) by (unfold width5,last_size;lia).
 intros [B _] H. unfold last_gap. rewrite T.
 exact (exact_class _ _ _ B H).
Qed.
Local Opaque lin3e206_single.single lin3e336_front.rest_classes last_gap price121 short_gap.
End lin3e347_join.

Module lin3e348_row.
Import lin3e38_up lin3e38_sz lin3e41_tow lin3e20_zone lin3e292_room lin3e257_budget lin3e288_class lin3e287_limit lin3e288_group lin3e297_offer
 lin3e348_amount lin3e301_hit lin3e290_peak lin3e288_lifts lin3e348_offer lin3e258_scale lin3e263_scheme lin3e259_index.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid_window d p (s:lin3e257_budget.fields) :=
 let '(_,G,_,_):=s in window4 p (S (Pnx (dP d))) G.
Local Opaque lin3e257_peak.sizeTest collision new_offer.
Theorem row_offer d r row s p mode Q :
 LvD d -> fixedClass d -> regular d -> lin3e288_lifts.gates d ->
 (Z.of_nat (dP d) mod 4=0)%Z -> RegSz (Pnx (dP d)) ->
 InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 dated mode Q (brief row) -> clockAt Q=0 -> fits_at d mode Q r 4 ->
 loaded d s -> separation (S (Pnx (dP d))) p -> paid_window d p s ->
 settles (dP d) p (new_offer d r s).
Proof.
 intros D K R B M S0 I0 F E A C J L Sep W.
 pose proof (eq_trans (proj1 (proj2 A)) C) as V. rewrite E in V.
 assert (P:prices d 1 r s).
 { rewrite <- E. rewrite <- E in L.
   pose proof (proj1 (loaded_collision _ _ _ _ _ D K I0 F R B L A C J)) as U.
   split;[exact (proj2 (last_test _ _ _ _ _ _ D A) J ltac:(lia))|].
   intros [|i] H;[exact U|lia]. }
 destruct s as [[[j G] [g|]] [a|]];try discriminate V.
 exact (offer_paid _ _ _ _ _ _ D (proj1 R) M S0 I0 F E P L Sep W).
Qed.
End lin3e348_row.
