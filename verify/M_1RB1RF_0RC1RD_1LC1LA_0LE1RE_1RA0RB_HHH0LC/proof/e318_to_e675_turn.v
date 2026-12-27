(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e221_to_e613_wide
 e224_to_e483_uniform e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_h81_walk e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e27_to_e38_up e27_to_xv8_fall e313_to_e593_input e315_to_e316_place e343_to_e695_law e394_to_e633_odd e39_to_w08_pow
 e409_to_h50_bridge e40_to_e108_tow e426_to_f44_endv e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e544_to_h24_row
 e547_to_h17_limit e558_to_h89_step e565_to_exv_law e570_to_e617_path e610_to_h07_all e629_to_e636_short e630_to_e674_lift e74_to_e196_spill.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e318_exact.
Import lin3e229_last lin3e41_tow lin3e38_up lin3e8_arith lin3e27_geo lin3e257_gate lin3e257_exit lin3e315_prefix lin3e315_cut lin3e227_upper
 lin3e313_index lin3e318_ratio lin3e318_three lin3e318_probe.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cap_exact d s r M :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 (cap d r (length (rsOf s)) M <-> outR d r (length (rsOf s)) <= M).
Proof.
 intros D (( _ & _ & G & _) & _) (_ & _ & H).
 change (GeoL (dlam d) (dkap d) (rsOf s)) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rsOf s with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct (rsOf s);[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ 0 _ r G B)) as T.
 assert (E:length (trR 0 r (map (gOut 0) (rsOf s)))=S (length (rsOf s)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR 0 r (map (gOut 0) (rsOf s))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E. injection E as E. rewrite <-E.
 unfold outR. rewrite <- (exit_value _ _ _ _ L T). unfold cap.
 rewrite <- (geo_last _ _ _ _ T),<-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;lia).
 split;[apply (vL_mono _ L)|apply (vL_mono' _ L)].
Qed.
Lemma exact_cut d st r j M :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> (j<=length (rsOf st))%nat ->
 (cap d r j M <-> outR d r j<=M).
Proof.
 intros D A F B.
 assert (C:rsOf (trim st j)=firstn j (rsOf st)) by (destruct st as [[[rs G] a] b];reflexivity).
 pose proof (retained_first d r st j D A F) as R.
 rewrite <-C in R.
 pose proof (cap_exact d _ r M D (trim_inv _ _ j A) R) as X.
 rewrite C,firstn_length,Nat.min_l in X by exact B. exact X.
Qed.
Lemma scan_result d st r :
 let n:=length (rsOf st) in let i:=first_bad d r n in let j:=choice d r n in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> rapid d -> dM d<outR d r n ->
 (i<=j<=i+3)%nat /\ (j<=n)%nat /\
 (forall k,(k<j)%nat -> safe d r k) /\ (j=n \/ ~safe d r j) /\
 tollL (dP d)<=outR d r (i+3).
Proof.
 intros n i j D A F H N.
 pose proof (proj2 (proj2 (retained_first d r st 0 D A F))) as V.
 pose proof (proj1 (proj2 D)) as L.
 destruct (cut_at d r n L V (fun X=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N
    (proj1 (scalar_room d st r D A F) X)))) as [I0 C].
 fold i in I0,C.
 pose proof (three_markers d r i H (fun X=>Nat.lt_irrefl _ (proj2 (C i) X))) as U.
 destruct H as (_ & _ & _ & M & B & _).
 assert (E:forall k,(k<i)%nat -> safe d r k).
 { intros k K. apply (proj2 (exact_cut d st r k _ D A F ltac:(unfold n in *;lia))).
   exact (Z.le_trans _ _ _ (under d r k _ L (proj1 (C k) K)) M). }
 assert (Z0:~safe d r (i+3)).
 { intro T. pose proof (under d r (i+3) _ L T). lia. }
 destruct (probe_spec 3 d r n i I0 E Z0) as (Bound & J & P & Q).
 exact (conj Bound (conj J (conj P (conj Q U)))).
Qed.
End lin3e318_exact.

Module lin3e318_select.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e9_unit lin3e257_gate lin3e315_prefix lin3e316_cross lin3e227_upper lin3e316_place lin3e313_index
 lin3e318_ratio lin3e318_three lin3e318_probe lin3e318_exact.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition decision d r n :=
 let i:=first_bad d r n in let j:=choice d r n in
 (i<=j<=i+3)%nat /\ (j<=n)%nat /\ extends_to d r j /\
 (forall k, (k<=n)%nat -> (place_guard d r k <-> k=j /\ tollL (dP d)<=outR d r j)) /\
 (outR d r j<tollL (dP d) ->
   (j<i+3)%nat /\ (j=n \/ AP (dP d)<outR d r j)).
Local Opaque choice first_bad outR.
Theorem decide_place d st r :
 let n:=length (rsOf st) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> rapid d -> dM d<outR d r n ->
 decision d r n.
Proof.
 intros n D A F H N.
 pose proof (proj2 (proj2 (retained_first d r st 0 D A F))) as V.
 pose proof (proj1 (proj2 D)) as L.
 destruct (scan_result d st r D A F H N) as (Bound & J & P & Q & U).
 unfold decision. fold n in Bound,J,P,Q,U. set (i:=first_bad d r n) in *. set (j:=choice d r n) in *.
 assert (X:extends_to d r j).
 { destruct j as [|z];[left;reflexivity|right;exact (P z (Nat.lt_succ_diag_r _))]. }
 refine (conj Bound (conj J (conj X _))). split.
 - intros k K. split;[|intros [-> B];exact (conj X B)].
   intros [E B]. assert (Z0:k=j).
   { destruct (Nat.lt_trichotomy k j) as [T|[T|T]];[|exact T|].
     - destruct H as (_ & _ & _ & _ & Limit & _).
       pose proof (under d r k _ L (P k T)). lia.
     - destruct Q as [Eq|No];[lia|]. exfalso. apply No.
       destruct E as [Z0|Fit];[lia|].
       exact (capS_anti _ _ _ _ (Nat.pred k) j L (conj V (Z.le_refl _)) ltac:(lia) Fit). }
   subst k. exact (conj eq_refl B).
 - intro Low. split.
   + destruct (Nat.eq_dec j (i+3)) as [Eq|Ne];[rewrite Eq in Low|];lia.
   + destruct Q as [Eq|No];[left;exact Eq|]. right.
     apply Z.nle_gt. intro C. exact (No (proj2 (exact_cut d st r j _ D A F J) C)).
Qed.
End lin3e318_select.

Module lin3e556_run.
Import Individual62 lin3e223_place lin3e20_zone lin3e221_loop lin3e525_bridge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma change_tail n Fb R Q z c v T :
 runsZ (upperP (level n)) z R=runsZ (upperP (level n)) v T ->
 freeAt n Fb R Q z c -> freeAt n Fb T Q v c.
Proof. intro E. unfold freeAt,denZ. rewrite E. auto. Qed.
End lin3e556_run.

Module lin3e627_pending.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e525_bridge lin3e525_depth lin3e540_touch lin3e548_count lin3e549_bounds
 lin3e550_first lin3e595_calls lin3e617_lift lin3e617_path lin3e619_top lin3e627_arrive lin3e627_lift lin3e627_root.
Theorem pending_visit n Fb R ds C g j t c x :
 let k:=level n in let Q:=callDate (clockAt ds (S j)-1) in
 6<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 exists dst z,c -[tm]->* dst /\ freeAt n Fb R Q z dst /\
 transfers (S (length ds)) (upperP k) (atDate k Q) z C (g j) t.
Proof.
 intros k Q K X L (s & B & T & H) D.
 destruct (reach_row _ _ _ _ _ _ _ _ true 0 T D) as (q & w & Eq & Path & Step).
 set (h:=clockAt ds j+q) in *.
 assert (F:h<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 pose proof (transfer_root _ _ _ _ _ _ _ K Call J Step) as Full.
 pose proof (proj2 (ceiling_count n _ K J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold h,callDate;lia).
 destruct (run_prefix n Fb R (callDate (clockAt ds j)) (4*q) 0 s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H)
    as (dst & P & S0).
 exists dst,z. unfold Q. replace (clockAt ds (S j)-1) with h by lia.
 rewrite W in S0. exact (conj P (conj S0 Full)).
Qed.
End lin3e627_pending.

Module lin3e636_base.
Import lin3e91_chain lin3r_rules lin3e634_loop lin3e623_detail lin3e627_pending lin3e636_short lin3e636_ports lin3e617_lift lin3e221_loop
 lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e583_pass lin3e595_calls lin3e614_run lin3e617_path.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e628_ratio.stableSize lin3e615_edit.paidRows lin3e631_shape.evenReady clockAt
 lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked
 lin3e570_lift.emptySlots.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem clock_flat n Fb R ds C g j t c x q w a p :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt ds (j+q)<=x -> 0<q ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (j+q) ->
 routeActions C g j q a p t a p w ->
 exists dst,c -[tm]->+ dst /\ lin3e617_lift.pending n Fb R ds C g (j+q) w dst.
Proof.
 intros k K X L Q (s & B & T & H) D V.
 destruct (calls_continue _ _ _ _ _ _ _ _ T _ _ _ _ _ _ D V) as (out & Path & Y).
 rewrite clock_ticks in L.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X L B Path) as (z & Run & Call & E).
 pose proof (proj2 (ceiling_count n (callDate (clockAt ds j+ticks ds q))
    K
    (regular_limit k x (callDate (clockAt ds j+ticks ds q)) K X ltac:(unfold callDate;lia)))) as Room.
 assert (Non:0<ticks ds q) by (rewrite tick_scale;apply Nat.mul_pos_pos;[pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));lia|lia]).
 remember (4*ticks ds q) as steps eqn:Eq in Run. destruct steps;[lia|].
 assert (J:callDate (clockAt ds j)+S steps=callDate (clockAt ds j+ticks ds q))
    by (unfold callDate;lia).
 destruct (run_flat n Fb R (callDate (clockAt ds j)) steps a p s a z c
   (earlier_room n (callDate (clockAt ds j)+S steps) (S (callDate (clockAt ds j+ticks ds q))) ltac:(rewrite J;lia) Room) Run H) as (dst & P & F).
 exists dst. split;[exact P|]. exists z. rewrite clock_ticks,E. rewrite J in F.
 exact (conj Call (conj Y F)).
Qed.
Definition clockState n D P g : visitState :=
 fun R j t c => lin3e617_lift.pending n (Fb1R (S n)) R D P g j t c.
Definition visitDate D j := callDate (clockAt D (S j)-1).
Theorem clock_visits n D P g m x :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt D m<=x -> due D m ->
 visits n (S (length D)) (visitDate D) P g m (clockState n D P g).
Proof.
 intros k K X L B.
 assert (U:forall i,i<=m -> clockAt D i<=x) by
   (intros i H;exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ H) L)).
 split.
 - intros R j t c q a p w F G H T. exact (clock_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ K X
    (U _ F) G H (paid_prefix D _ m F B) T).
 - split.
   + intros R j t c w C h s p q F G M E H T.
     exact (inner_request n D P g j t w s p R C h c x K X (U _ F) (paid_prefix D _ m F B) G M E H T).
   + split.
     * intros R j t c w C y u s p q F M E H T.
       exact (occupied_pending n D P g j t w s p R C y u c x K X (U _ F) (paid_prefix D _ m F B) M E H T).
     * intros R j t c F H. exact (pending_visit _ _ _ _ _ _ _ _ _ _ K X (U _ F) H (paid_prefix D _ m F B)).
Qed.
End Far.
End lin3e636_base.

Module lin3e663_rate.
Import lin3e41_tow lin3e27_geo lin3e39_inst lin3e555_order lin3e573_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition retreat i := match i with 0%nat=>17%nat | S j=>(73*4^j)%nat end.
Lemma retreat_bound i : 4^Z.of_nat (retreat i)<=lamT i.
Proof.
 destruct i as [|i];[vm_compute;discriminate|].
 induction i as [|i IH];[vm_compute;discriminate|].
 replace (retreat (S (S i))) with (retreat (S i)*4)%nat
   by (unfold retreat;rewrite Nat.pow_succ_r';ring).
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. change (Z.of_nat 4) with 4.
 change (lamT (S (S i))) with (lamNext (lamT (S i))).
 set (l:=lamT (S i)) in *.
 assert (H:1<=4^Z.of_nat (retreat (S i))) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (retreat (S i))) ltac:(lia) ltac:(lia));lia).
 transitivity (l^4);[apply Z.pow_le_mono_l;lia|].
 replace (l^4) with ((l*l)^2) by ring. unfold lamNext.
 apply Z.pow_le_mono_l;unfold muL;nia.
Qed.
Lemma step_gain l u h m :
 2<=l -> (m<=h<=u)%nat -> 4^Z.of_nat (h-m)<=l ->
 gainAt l u h<=gainAt l (S u) m.
Proof.
 intros L [M H] G. unfold gainAt.
 replace (S u-m)%nat with (1+(h-m)+(u-h))%nat by lia.
 replace (Z.of_nat h) with (Z.of_nat m+Z.of_nat (h-m)) at 1 by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 rewrite Z.pow_1_r,!Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
 transitivity (4^Z.of_nat (h-m)*l^Z.of_nat (h-m)).
 - rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. unfold muL. lia.
 - apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact G].
Qed.
Lemma advance_money d r u h i :
 LvD d -> 0<=capital d r -> dlam d=lamT i -> (h<=u)%nat ->
 valueAt d r u h<=valueAt d r (S u) (h-retreat i).
Proof.
 intros D B E H.
 pose proof (proj1 (proj2 D)) as L.
 assert (T:4^Z.of_nat (h-(h-retreat i))<=dlam d).
 { rewrite E. eapply Z.le_trans;[|exact (retreat_bound i)]. apply Z.pow_le_mono_r;lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (step_gain (dlam d) u h (h-retreat i) L ltac:(lia) T)) as W.
 rewrite <-!mass_mark in W by (exact D || lia).
 unfold capital,vL in W. nia.
Qed.
End lin3e663_rate.

Module lin3e663_drift.
Import lin3e41_tow lin3e39_inst lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound lin3e663_rate.
Definition forced d r u :=
 (AP (dP d)<valueAt d r u (wideMarker d r u))%Z.
Lemma reached_bar d r u j :
 j<=u/2 -> (AP (dP d)<valueAt d r u j)%Z ->
 forced d r u /\ wideMarker d r u<=j.
Proof.
 intros J X. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
  as (L & E & Good). fold (wideMarker d r u) in L,E,Good.
 assert (M:wideMarker d r u<=j).
 { destruct (le_dec (wideMarker d r u) j);[assumption|].
   pose proof (Good j ltac:(lia)) as H. apply Z.leb_le in H. lia. }
 split;[|exact M]. unfold forced.
 destruct E as [E|E];[replace (wideMarker d r u) with j by lia;exact X|apply Z.leb_gt;exact E].
Qed.
Theorem next_bar d r u i :
 LvD d -> (0<=capital d r)%Z -> dlam d=lamT i -> forced d r u ->
 forced d r (S u) /\ wideMarker d r (S u)<=wideMarker d r u-retreat i.
Proof.
 intros D B L X.
 pose proof (proj1 (boundary_spec (fun j=>(valueAt d r u j<=?AP (dP d))%Z) (u/2))) as M.
 fold (wideMarker d r u) in M. pose proof (Nat.Div0.mul_div_le u 2).
 apply reached_bar;[pose proof (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia));lia|].
 exact (Z.lt_le_trans _ _ _ X (advance_money d r u (wideMarker d r u) i D B L ltac:(lia))).
Qed.
Theorem drift d r u i t :
 LvD d -> (0<=capital d r)%Z -> dlam d=lamT i -> forced d r u ->
 forced d r (u+t) /\ wideMarker d r (u+t)<=wideMarker d r u-t*retreat i.
Proof.
 intros D B L X. induction t as [|t [F T]].
 - rewrite Nat.add_0_r,Nat.mul_0_l,Nat.sub_0_r. exact (conj X (le_n _)).
 - rewrite Nat.add_succ_r,Nat.mul_succ_l.
   destruct (next_bar _ _ _ _ D B L F) as [G V]. split;[exact G|lia].
Qed.
End lin3e663_drift.

Module lin3e664_head.
Import lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e20_zone lin3e227_upper lin3e664_solid.
Definition prefixAt d r u m R w :=
 intact d r u m /\ exists T,
 runsZ (dP d) w R=trailRuns (passGaps d r u m) T.
Definition pays d r u := (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z.
End lin3e664_head.

Module lin3e666_tail.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e221_loop lin3e223_place lin3e570_lift lin3e551_read lin3e551_path lin3e558_quiet
 lin3e569_track lin3e514_deficit lin3e556_run lin3e617_path lin3e636_ports lin3e636_base.
Local Opaque lin3e570_row.rowIn lin3e540_touch.atDate lin3e525_bridge.freeAt upperP.
Definition flexible P (A:visitState) :=
 forall R j z c T w, A R j z c -> runsZ P z R=runsZ P w T -> A T j w c.
Lemma slots_tail d r u G z t R w T :
 emptySlots d r u G z t ->
 runsZ (Pnx (dP d)) t R=runsZ (Pnx (dP d)) w T ->
 exists y,emptySlots d r u G y w /\ runsZ (dP d) z R=runsZ (dP d) y T.
Proof.
 intros ((((rs & B & a & b & t' & -> & S0 & L) & E) & V) & M & H) Eq.
 change (t'=t) in H. subst t'. exists (lvOf (dP d) (rs,B,a,b)::w). split.
 - split.
   + split.
     * split.
       -- exists rs,B,a,b,w. exact (conj eq_refl (conj S0 L)).
       -- unfold exactCount in *. rewrite visible_row in E |- *. exact E.
     * unfold stocked in *. rewrite visible_row in V |- *. exact V.
   + rewrite visible_row in M |- *. exact (conj M eq_refl).
 - cbn [runsZ lvOf]. rewrite Eq. reflexivity.
Qed.
Lemma callers_tail D P f z C g j t R w T :
 callers D P f z C g j t -> runsZ C t R=runsZ C w T ->
 exists y,callers D P f y C g j w /\ runsZ P z R=runsZ P y T.
Proof.
 intro H. induction H as [P f j t|d r xs z v C g j t A B H IH];intro E.
 - exists w. exact (conj (noCaller _ _ _ _) E).
 - destruct (IH E) as (a & C0 & U).
   destruct (slots_tail _ _ _ _ _ _ _ _ _ B U) as (b & M & N).
   exists b. exact (conj (oneCaller _ _ _ _ _ _ _ _ _ A M C0) N).
Qed.
Theorem clock_flexible n D P g : flexible P (clockState n D P g).
Proof.
 intros R j t c T w (z & (Head & v & F & Y) & H & Free) E.
 destruct (callers_tail _ _ _ _ _ _ _ _ _ _ _ H E) as (a & B & M).
 destruct Head as (rs & G & x & y & tail & -> & S0 & L).
 exists (lvOf (upperP (level n)) (rs,G,x,y)::a). split.
 - split.
   + exists rs,G,x,y,a. exact (conj eq_refl (conj S0 L)).
   + exists v. split;[exact F|]. unfold sight in Y |- *. rewrite visible_row in Y |- *. exact Y.
 - split;[exact B|]. refine (change_tail _ _ _ _ _ _ _ _ _ Free).
   cbn [List.tl] in M. unfold upstairs in M. cbn [lvOf runsZ]. rewrite M. reflexivity.
Qed.
End lin3e666_tail.

Module lin3e673_free.
Import lin3e221_loop lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e223_place lin3e525_bridge lin3e525_relay lin3e526_path
 lin3e610_shift lin3e672_lean lin3e673_left lin3e540_touch.
Local Opaque freeAt upperP.
Theorem free_walk n Fb R Q z c T post :
 let k:=level n in
 roomAt n Q -> freeAt n Fb R Q z c ->
 walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAt n Fb T (S Q) post dst.
Proof.
 intros k Room H W.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_room_word n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    Room C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
End lin3e673_free.

Module lin3e675_close.
Import lin3e41_tow lin3e570_row lin3e551_read lin3e664_head lin3e530_ledger lin3e594_prefix lin3e664_solid lin3e323_base lin3e20_zone lin3e34_tr
 lin3e569_track.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt
 lin3e627_cost.firstLoss lin3e632_row.exactRow rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e578_head.rootCall
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due
 lin3e659_bound.wideMarker lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP.
Lemma whole_prefix d r u z R :
 present d r u z -> prefixAt d r u (u/2) R z.
Proof.
 intros [B _]. destruct (ledger_shape _ _ _ _ _ _ B) as (G & a & b & t & E & _). subst z.
 split.
 - destruct B as ((rs & G0 & a0 & b0 & t0 & Eq0 & Solid & W & _) & _).
   pose proof (f_equal (@visible) Eq0) as F. rewrite !visible_row in F.
   inversion F as [[Len]]. unfold ledger in Len. rewrite length_map,length_seq in Len.
   change (u/2=length rs) in Len. unfold intact,saved. rewrite Len,<-W. exact Solid.
 - change (exists T,runsZ (dP d) (lvOf (dP d) (saved d r u (u/2),G,a,b)::t) R=
      trailRuns (passGaps d r u (u/2)) T).
   cbn [runsZ lvOf]. rewrite split_trail. eexists. reflexivity.
Qed.
End lin3e675_close.

Module lin3e675_drop.
Import lin3e41_tow lin3e570_row lin3e664_prefix lin3e318_three lin3e530_ledger lin3e594_prefix lin3e664_solid lin3e9_unit lin3e227_upper
 lin3e573_order lin3e594_pass lin3e316_wide lin3e108_end lin3e108_tow lin3e15_ucls lin3e9_inv lin3e657_gap lin3e672_budget lin3e672_lean.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt
 lin3e627_cost.firstLoss lin3e632_row.exactRow rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e578_head.rootCall
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due
 lin3e661_place.installed lin3e659_bound.wideMarker UKg KR AP.
Definition dropAt d x K :=
 let P:=dP d in let y:=(UKg K-(UKg P-x))%Z in
 1<=K<P /\ (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Lemma wide_drop d x K : wide d -> leanAt d x K -> dropAt d x K.
Proof. intros W A. exact (conj (proj1 A) (lower_landing _ _ _ W A)). Qed.
Theorem drop_walk d r u h K R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> rapid d -> h<u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[gapAt d r u h],None,None)] R
    (afterLean d r u h) (behindLean d r u h K R).
Proof.
 intros P x V A J Old Pay B Band X G.
 destruct (short_gap d r u h V A J B) as [H F].
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (gapAt d r u h) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T,F. rewrite L,T in W. fold x in W,F.
 assert (Z0:(0<=x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 specialize (W Z0 Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,behindLean,passGaps,saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3e675_drop.

Module lin3e675_turn.
Import lin3e41_tow lin3e664_head lin3e659_bound lin3e318_three lin3e663_drift lin3e227_upper lin3e573_order lin3e675_drop.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt
 lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e584_row.profile lin3e570_row.rowFund
 lin3e578_head.rootCall lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due lin3e661_place.installed wideMarker lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP lin3e672_lean.afterLean
 lin3e672_lean.behindLean lin3e672_lean.walks.
Definition canTurn d r u :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 pays d r u \/ (forced d r u /\ (x<tollL (dP d))%Z /\ exists K,dropAt d x K).
Lemma turn_forces d r u :
 rapid d -> canTurn d r u -> forced d r u.
Proof.
 intros A [P|[F _]];[|exact F].
 exact (Z.lt_le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 A))))) P).
Qed.
Local Transparent lin3e672_lean.walks.
End lin3e675_turn.
