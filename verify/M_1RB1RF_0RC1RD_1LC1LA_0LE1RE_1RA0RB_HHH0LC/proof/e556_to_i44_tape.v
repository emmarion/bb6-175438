(* 52 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int
 e122_to_i44_rear e12_to_e12_place e131_to_f79_base e134_to_i06_rear e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room
 e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e33_to_e108_tow e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e407_to_e490_ten e40_to_e273_merge e445_to_i49_final e478_to_e478_gen e488_to_e607_rise
 e494_to_h10_route e495_to_e498_short e516_to_e581_gate e540_to_e559_prefix e558_to_e583_call e572_to_e595_depth e74_to_e96_ind e77_to_e98_inst
 e84_to_e734_frozen e9_to_e16_pi f10_to_f10_stage.
From L3 Require lin3e713_cap lin3e724_poly.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e650_root.
Import List lin3e41_tow lin3e565_seed lin3e570_row lin3e570_chain lin3e617_path lin3e636_base.
Lemma no_caller P f z C g j t :
 callers [] P f z C g j t -> z=t.
Proof. intro H. inversion H. reflexivity. Qed.
Definition callerState n D d r := clockState n D (dP d) (rowIn d r).

Lemma clock_snoc ds d r j :
 clockAt (ds++[(d,r)]) j=clockAt ds (thirdDate j).
Proof. induction ds as [|a ds IH];[reflexivity|]. cbn [app clockAt]. rewrite IH. reflexivity. Qed.
Lemma last_caller ds d r P g s C f j w :
 callers (ds++[(d,r)]) P g s C f j w ->
 exists z,callers ds P g s (dP d) (rowIn d r) (thirdDate j) z /\ overRow d r j z w.
Proof.
 induction ds as [|[e a] ds IH] in P,g,s |- *;cbn [app];intro H.
 - inversion H as [|? ? ? ? v ? ? ? ? X E T];subst.
   pose proof (no_caller _ _ _ _ _ _ _ T) as U. subst v.
   exists s. split;[constructor|exact E].
 - inversion H as [|? ? ? ? v ? ? ? ? X E T];subst.
   destruct (IH _ _ _ T) as (z & Z0 & O).
   exists z. split;[eapply oneCaller;[exact X|rewrite clock_snoc in E;exact E|exact Z0]|exact O].
Qed.
End lin3e650_root.

Module lin3e729_quiet.
Import List lin3e582_flow lin3e41_tow lin3e570_row lin3e525_tick lin3e583_pass lin3e570_quiet lin3e551_read lin3e257_forget lin3e257_budget.
Local Opaque rowIn.
Lemma phase_inc d r v :
 phaseR v<3 -> phaseR (localNext d r v)=S (phaseR v).
Proof. destruct v as [[[i G] [a|]] [b|]];cbn [phaseR];intros;try lia;reflexivity. Qed.
Fixpoint advanceFields d r h n v :=
 match n with
 | 0=>v
 | S a=>advanceFields d r (S h) a (localNext d (rowIn d r h) v)
 end.
Lemma quiet_exact d r h n z :
 (forall i,h<=i<h+n -> rowFund d r i) ->
 present d r h z -> phaseR (visible z)+n<=3 ->
 exists w,routeActions (dP d) (rowIn d r) h n false 0 z false 0 w /\
 present d r (h+n) w /\ List.tl w=List.tl z /\ visible w=advanceFields d r h n (visible z).
Proof.
 revert h z. induction n as [|n IH];intros h z F P L.
 - exists z. rewrite !Nat.add_0_r. split;[repeat split|exact (conj P (conj eq_refl eq_refl))].
 - destruct (row_quiet d r h z (F h ltac:(lia)) P ltac:(lia))
     as (a & V & T & E & U).
   pose proof (phase_inc d (rowIn d r h) (visible z) ltac:(lia)) as Y. rewrite <-U in Y.
   destruct (IH (S h) a (fun i I=>F i ltac:(lia)) T ltac:(lia)) as (w & Path & End & G & Z0).
   exists w. split.
   + exists false,0,a. exact (conj (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V)) Path).
   + replace (h+S n) with (S h+n) by lia. split;[exact End|]. split;[exact (eq_trans G E)|]. rewrite Z0,U. reflexivity.
Qed.
End lin3e729_quiet.

Module lin3e729_caller.
Import lin3r_rules lin3e41_tow lin3e257_forget lin3e551_read lin3e565_seed lin3e565_tail lin3e566_stream lin3e570_row lin3e636_ports lin3e650_root
 lin3e729_quiet.
Local Opaque rowIn rowFund present thirdLength.
Definition returnFields d r m :=
 let j:=thirdLength m in let h:=thirdDate j in
 advanceFields d r h (m-h) (h/2,rowGap d r j,None,None).
Definition returnedRow d r m z w :=
 present d r m z /\ visible z=returnFields d r m /\ List.tl z=w.
Lemma last_quiet A d r m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> j<=m<=j+3 ->
 (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst w,c -[tm]->* dst /\ A R m w dst /\ present d r m w /\
 visible w=advanceFields d r j (m-j) (visible z) /\ List.tl w=List.tl z.
Proof.
 intros Flat J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exists c,z. rewrite Nat.sub_diag. split;[apply evstep_refl|]. auto.
 - destruct (quiet_exact d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & G & E).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   exists mid,w. exact (conj (progress_evstep _ _ _ Move) (conj Next (conj End (conj E G)))).
Qed.
Theorem return_caller n ds d r m f y R w c :
 let j:=thirdLength m in
 9<=m -> flatVisits (dP d) (rowIn d r) m (callerState n ds d r) ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 callerState n (ds++[(d,r)]) f y R j w c ->
 exists dst z,c -[tm]->* dst /\ callerState n ds d r R m z dst /\ returnedRow d r m z w.
Proof.
 intros j M V F (v & B & C & Y).
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & T).
 rewrite clock_snoc in B,Y.
 assert (Q:callerState n ds d r R (thirdDate j) z c) by (exists v;exact (conj B (conj H Y))).
 destruct (last_quiet _ _ _ _ _ _ _ _ V (third_tail m M) F P
    ltac:(rewrite E;reflexivity) Q) as (dst & t & Path & End & S0 & Vis & Tail).
 rewrite E in Vis. exists dst,t. exact (conj Path (conj End (conj S0 (conj Vis (eq_trans Tail T))))).
Qed.
End lin3e729_caller.

Module lin3e556_run.
Import lin3e223_place lin3e20_zone lin3e221_loop lin3e525_bridge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma change_tail n Fb R Q z c v T :
 runsZ (upperP (level n)) z R=runsZ (upperP (level n)) v T ->
 freeAt n Fb R Q z c -> freeAt n Fb T Q v c.
Proof. intro E. unfold freeAt,lin3h05_origin.freeAtO,denZ. rewrite E. auto. Qed.
End lin3e556_run.

Module lin3e666_tail.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e221_loop lin3e223_place lin3e570_lift lin3e551_read lin3e551_path lin3e558_quiet lin3e569_track
 lin3e514_deficit lin3e556_run lin3e617_path lin3e636_ports lin3e636_base.
Local Opaque upperP.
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

Module lin3e674_clock.
Import lin3e619_request lin3e619_top lin3r_rules lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_lift
 lin3e617_path lin3e636_base lin3e636_ports lin3e674_root lin3e674_lift lin3e672_lean lin3e673_free lin3e629_resume.
Theorem walk_call n Fb R ds C g j t c x v Tail :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 walks C (g j) t R v Tail ->
 exists last,c -[tm]->+ last /\ lin3e617_lift.pending n Fb Tail ds C g (S j) v last.
Proof.
 intros k K X L H D U.
 set (Step:=fun A r z w=>walks A r z R w Tail).
 assert (Up:through_row false 0 (returns Step C g j v)).
 { apply return_step. intros d r i z t' w. exact (walking_parent d r i z R Tail t' w). }
 pose proof (lin3r_rules.le_4_6 _ K) as K4.
 pose proof (lin3e595_calls.calls_from_price _ _ X ltac:(lia)) as OK.
 destruct (at_root _ _ _ _ _ _ _ _ _ _ _ _ _ K4 OK L H D Up
   (conj eq_refl (ex_intro _ v (conj U (noCaller C g (S j) v)))))
   as (dst & z & Path0 & S0 & Call & (A & w & Act & Y) & _).
 set (h:=clockAt ds (S j)-1) in *.
 pose proof (regular_limit k x (callDate h) K4 OK ltac:(unfold callDate;lia)) as J.
 destruct (walk_root _ _ _ _ _ _ K4 Call J Act) as (b & V & Z0 & Rest).
 pose proof (proj2 (ceiling_count n _ K J)) as Room.
 rewrite <-Z0 in Y.
 destruct (free_walk _ _ _ _ _ _ _ _ (earlier_room n (callDate h) (S (callDate h)) ltac:(lia) Room) S0 V)
   as (mid & Move & End).
 rewrite A in Rest.
 destruct (lin3e629_resume.resume_root n Fb Tail ds C g j v x b mid K4 OK L Rest Y End)
   as (last & Back & Out).
 exists last. exact (conj (evstep_progress_trans _ _ _ _ Path0 (progress_trans _ _ _ _ Move Back)) Out).
Qed.
Definition walkingVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c v Tail,S j<=m -> A R j t c -> walks P (g j) t R v Tail ->
 exists dst,c -[tm]->+ dst /\ A Tail (S j) v dst.
Theorem walking_clock n D P g m x :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt D m<=x -> due D m ->
 walkingVisits P g m (clockState n D P g).
Proof.
 intros k K X L B R j t c v Tail F H W.
 exact (walk_call _ _ _ _ _ _ _ _ _ _ _ _ K X
    (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock _ _ _ F) L) H (lin3e619_join.paid_prefix D _ m F B) W).
Qed.
End lin3e674_clock.

Module lin3e716_turn.
Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e227_upper lin3e318_three lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e659_bound
 lin3e661_place lin3e663_drift lin3e664_solid lin3e664_prefix lin3e664_head lin3e672_lean lin3e672_return lin3e675_drop lin3e675_zero lin3e695_drop
 lin3e695_turn lin3e716_rear lin3e9_inv lin3e103_asc.
Local Opaque wideMarker valueAt tollL.
Definition digitOK d r u :=
 (valueAt d r u (wideMarker d r u) mod mZ (dh d)=dc d)%Z.
Lemma digits_from d r i u :
 viable d r -> dlam d=lamT i -> markedFrom d r u -> forced d r u ->
 forall v,u<=v -> digitOK d r v.
Proof.
 intros V L I F v J. unfold digitOK. apply I;[exact J|].
 pose proof (proj2 (drift _ _ _ _ (v-u) (proj1 V) (proj1 (proj2 (proj2 V))) L F)) as C.
 replace (u+(v-u)) with v in C by lia.
 pose proof (proj1 (usable d r u V)). lia.
Qed.
Theorem turn_kept d r u m R z B :
 let P:=dP d in let h:=wideMarker d r u in
 viable d r -> rapid d -> linedUp d -> permit d r u -> kept d r u m R z B ->
 m<=u -> fitsRow d r u m -> forced d r u -> digitOK d r u ->
 exists Y pre T post,runsZ P z R=runsZ P pre Y /\
 walks P (rowIn d r u) pre Y post T /\ kept d r (S u) h T post (putRear d r u m B).
Proof.
 intros P h V A L Test Old M J F Digit.
 unfold fitsRow in J. fold h in J.
 assert (H:h<=m) by (destruct J as [J|[J _]];lia).
 destruct (usable _ _ u V) as (_ & New & Bounds).
 unfold putRear. fold h P. destruct (Z.leb (tollL P) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   pose proof (proj2 (place_again d r u m V Test (proj1 Old) H Cost)) as Act.
   pose proof (proj2 (take_intact _ _ _ _ _ H (proj1 Old))) as E0.
   unfold h in E0. rewrite E0 in Act.
   set (Y:=remainderAt d r u m h B).
   exists Y,[(passGaps d r u h,@None N,@None N)],Y,[installed d r u h].
   split;[exact (cut_kept _ _ _ _ _ _ _ _ Old H)|]. split;[|exact (keep_paid _ _ _ _ _ New)].
   intros X G. exact (ascV_W _ _ _ _ _ _ (Act X) G Y).
 - apply Z.leb_gt in Cost.
   assert (J0:h<m) by (destruct J as [J|[_ J]];[exact J|unfold pays in J;fold P h in J;lia]).
   pose proof (proj1 (take_intact _ _ _ _ _ H (proj1 Old))) as I.
   pose proof (proj1 V) as D.
   assert (Steps:paidSteps d r u h).
   { intros j E. split;[|exact (Test _ E)].
     exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Bounds j E))). }
   set (Y:=remainderAt d r u m (S h) B).
   set (K:=fall d (valueAt d r u h)).
   exists Y,[(passGaps d r u (S h),@None N,@None N)],(behindLean d r u h K Y),(afterLean d r u h).
   split;[exact (cut_kept _ _ _ _ _ _ _ _ Old J0)|]. split;[|exact (keep_lean _ _ _ _ _ _ New)].
   rewrite pass_more. exact (drop_walk d r u h K Y V A ltac:(lia) I Steps (conj F Cost)
    (proj2 (aligned_drop d _ L Digit (conj F Cost)))).
Qed.
End lin3e716_turn.

Module lin3e716_iter.
Import lin3r_rules lin3e39_inst lin3e41_tow lin3e318_three lin3e570_row lin3e659_bound lin3e663_drift lin3e664_prefix lin3e666_tail lin3e674_clock
 lin3e675_zero lin3e675_iterate lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e716_turn.
Local Opaque wideMarker.
Definition savedCount d r u m t :=
 match t with 0=>m | S a=>wideMarker d r (u+a) end.
Fixpoint rearAfter d r u m t B :=
 match t with
 | 0=>B
 | S a=>putRear d r (u+a) (savedCount d r u m a) (rearAfter d r u m a B)
 end.
Definition canKeep d r u m :=
 m<=u /\ fitsRow d r u m /\ forced d r u /\ digitOK d r u /\ permit d r u.
Lemma keep_later d r u m i :
 viable d r -> dlam d=lamT i -> rapid d -> durable d r u ->
 m<=u -> fitsRow d r u m -> forced d r u -> markedFrom d r u ->
 forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros V L A Long H J F I t.
 assert (Y:forall a,forced d r (u+a)).
 { intro a. exact (proj1 (drift _ _ _ _ a (proj1 V) (proj1 (proj2 (proj2 V))) L F)). }
 assert (N:savedCount d r u m t<=u+t /\ fitsRow d r (u+t) (savedCount d r u m t)).
 { destruct t as [|t];cbn [savedCount].
   - rewrite Nat.add_0_r. split;assumption.
   - rewrite Nat.add_succ_r. split;[|exact (next_fits _ _ _ _ V L A (Y t))].
     pose proof (proj1 (usable d r (u+t) V)). pose proof (Nat.Div0.mul_div_le (u+t) 2). lia. }
 exact (conj (proj1 N) (conj (proj2 N) (conj (Y t)
   (conj (digits_from d r i u V L I F (u+t) ltac:(lia))
     (permit_later _ _ _ _ V L F Long (u+t) ltac:(lia)))))).
Qed.
Theorem run_kept A d r u m R z c B b t :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) b A ->
 viable d r -> rapid d -> linedUp d ->
 (forall a,canKeep d r (u+a) (savedCount d r u m a)) ->
 A R u z c -> kept d r u m R z B -> u+t<=b ->
 exists T post dst,c -[tm]->* dst /\ A T (u+t) post dst /\
 kept d r (u+t) (savedCount d r u m t) T post (rearAfter d r u m t B).
Proof.
 intros Flex Walk V Rap L Next H Old. induction t as [|t IH];intro E.
 - rewrite Nat.add_0_r. exists R,z,c. split;[apply evstep_refl|exact (conj H Old)].
 - destruct (IH ltac:(lia)) as (T & w & y & Run & At & I).
   destruct (Next t) as (M & J & F & D & P).
   destruct (turn_kept _ _ _ _ _ _ _ V Rap L P I M J F D)
      as (Y & pre & T1 & post & Eq & Act & End).
   rewrite Nat.add_succ_r in E |- *.
   destruct (Walk Y _ _ _ _ _ E (Flex _ _ _ _ _ _ At Eq) Act) as (dst & U & Done).
   exists T1,post,dst. split;[|exact (conj Done End)].
   exact (evstep_trans _ _ _ _ Run (progress_evstep _ _ _ U)).
Qed.
End lin3e716_iter.

Module lin3e729_slots.
Import List lin3e20_zone lin3e257_budget.
Definition slotRuns P (v:fields) T :=
 let '(_,G,a,b):=v in trailRuns [G] (runsA P a (runsB P b T)).
End lin3e729_slots.

Module lin3e729_row.
Import lin3r_rules lin3e39_inst lin3e41_tow lin3e318_three lin3e664_prefix lin3e695_drop lin3e695_turn lin3e665_align.
Definition readyRow d r i u m :=
 u<m -> viable d r /\ dlam d=lamT i /\ rapid d /\ durable d r u /\
 linedUp d /\ markedFrom d r u.
(* The same residue argument supplies every later landing. *)
Lemma ready_marked d r i u m :
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> markedFrom d r u ->
 readyRow d r i u m.
Proof.
 intros V L R A M _.
 exact (conj V (conj L (conj R (conj (lin3e695_turn.durable_marked d r u
   (proj1 V) (proj1 A) M) (conj A M))))).
Qed.
End lin3e729_row.

Module lin3e732_parent.
Import List lin3e41_tow lin3e570_row lin3e551_read lin3e569_track lin3e675_close lin3e34_tr lin3e20_zone lin3e729_slots lin3e323_base lin3e716_rear.
Lemma clock_keep d r u z R :
 present d r u z ->
 kept d r u (u/2) R z
   (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (tl z) R)).
Proof.
 intro P. pose proof (proj1 (whole_prefix _ _ _ _ R P)) as I.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 P)) as (G & a & b & t & Eq & F).
 subst z. rewrite visible_row. split;[exact I|].
 cbn [slotRuns runsZ lvOf tl]. rewrite split_trail. reflexivity.
Qed.
End lin3e732_parent.

Module lin3e766_growth.
Import lin3e41_tow lin3e318_three lin3e573_order lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_head lin3e675_zero lin3e695_turn
 lin3e665_align Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e39_inst lin3e227_upper lin3e663_rate lin3e716_iter ListNotations.
Local Open Scope nat_scope.
Local Opaque tollL valueAt.
Lemma fifty i : (50<=lamT i)%Z.
Proof.
 transitivity (4^3)%Z;[lia|].
 refine (Z.le_trans _ _ _ _ (retreat_bound i)). apply Z.pow_le_mono_r;[lia|].
 destruct i;unfold retreat;[lia|]. pose proof (Nat.pow_nonzero 4 i ltac:(lia)). lia.
Qed.
Lemma next_full d r i u :
 viable d r -> dlam d=lamT i -> rapid d ->
 (dM d<valueAt d r u (u/2))%Z ->
 fitsRow d r (S u) (u/2) /\ forced d r (S u) /\ wideMarker d r (S u)<=u/2.
Proof.
 intros V L A Excess. pose proof (fifty i) as G.
 destruct A as (_ & K & M & _ & B & Cost).
 assert (T:(tollL (dP d)<=valueAt d r (S u) (u/2))%Z).
 { rewrite aged_mark by (exact (proj1 V) || (pose proof (Nat.Div0.mul_div_le u 2);lia)). nia. }
 destruct (reached_bar d r (S u) (u/2) (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia)) ltac:(lia))
   as [F H]. split;[|exact (conj F H)].
 destruct (Nat.eq_dec (wideMarker d r (S u)) (u/2)) as [E|N].
 - right. split;[exact H|]. unfold pays. rewrite E. exact T.
 - left. lia.
Qed.
Lemma restart_visits d r i u :
 viable d r -> dlam d=lamT i -> rapid d -> durable d r u -> markedFrom d r u ->
 (dM d<valueAt d r u (u/2))%Z ->
 forall t,canKeep d r (S u+t) (savedCount d r (S u) (u/2) t).
Proof.
 intros V L A Long Mark X t.
 destruct (next_full d r i u V L A X) as (Fit & F & Small).
 assert (Y:forall a,forced d r (S u+a) /\ wideMarker d r (S u+a)<=u/2).
 { intro a. destruct (drift _ _ _ _ a (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [B C].
   split;[exact B|lia]. }
 destruct (Y t) as [G H].
 assert (N:savedCount d r (S u) (u/2) t<=S u+t /\ fitsRow d r (S u+t) (savedCount d r (S u) (u/2) t)).
 { destruct t as [|t];cbn [savedCount].
   - rewrite Nat.add_0_r. split;[pose proof (Nat.Div0.mul_div_le u 2);lia|exact Fit].
   - rewrite Nat.add_succ_r. split;[|exact (next_fits _ _ _ _ V L A (proj1 (Y t)))].
     pose proof (proj2 (Y t)). pose proof (Nat.Div0.mul_div_le u 2). lia. }
 split;[exact (proj1 N)|]. split;[exact (proj2 N)|]. split;[exact G|].
 split;[exact (Mark (S u+t) _ ltac:(lia) H)|].
 intros j J. exact (Long (S u+t) j ltac:(lia) ltac:(lia) (proj2 (proj2 (lin3e664_prefix.usable d r (S u+t) V)) _ J)).
Qed.
End lin3e766_growth.

Module lin3e766_roll.
Import List lin3e41_tow lin3e323_base lin3e570_row lin3e594_prefix lin3e666_tail lin3e674_clock lin3r_rules lin3e20_zone lin3e227_upper lin3e551_read
 lin3e257_budget lin3e647_price lin3e695_edge lin3e729_slots lin3e729_row lin3e716_iter lin3e732_parent lin3e766_growth lin3e766_turn.
Local Opaque tollL passGaps rowIn rowPrice.
Definition retryTest d r (_ m u:nat) :=
 u<m -> u mod 2=1 \/ (tollL (dP d)<=rowPrice d r u)%Z.
Definition afterPasses d r u h m B :=
 trailRuns (passGaps d r m (savedCount d r u h (m-u)))
   (rearAfter d r u h (m-u) B).
Definition returnedRuns d r u m (v:fields) T :=
 let P:=dP d in let x:=rowPrice d r u in
 let normal:=afterPasses d r u (u/2) m (slotRuns P v T) in
 if andb (u <? m) (x <? tollL P)%Z then
   let '(_,G,_,b):=v in
   afterPasses d r (S u) (u/2) m (spareRear d x G (runsB P b T))
 else normal.
Definition clearA u (v:fields) :=
 u mod 2=1 -> exists j G b,v=(j,G,None,b).
Lemma apply_spare A d r i u m z R c j G b :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<rowPrice d r u<tollL P)%Z ->
 A R u z c -> present d r u z -> visible z=(j,G,None,b) ->
 exists dst,c -[tm]->* dst /\
 A (afterPasses d r (S u) (u/2) m (spareRear d (rowPrice d r u) G (runsB P b T))) m [] dst.
Proof.
 intros P T Flex Walk U Ready Price Start Pres View.
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 destruct (spare_room _ _ _ _ _ _ _ V Pres View) as [Min Room].
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 set (Y:=runsB P b T).
 destruct (spare_turn d r u G Y V Rap Long Line Dig (proj1 Old) Min Room Price)
    as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[G],None,None)] Y).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
Theorem roll_retry A d r i u m z R c :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> present d r u z -> clearA u (visible z) ->
 exists dst,c -[tm]->* dst /\ A (returnedRuns d r u m (visible z) T) m [] dst.
Proof.
 intros P T Flex Walk Stop Ready Pay Start Pres Clear.
 destruct Stop as (U & Loss & _). unfold returnedRuns. fold P.
 pose proof (clock_keep d r u z R Pres) as Keep. fold P T in Keep.
 destruct (Nat.ltb_spec u m) as [J|J];cbn [andb].
 - destruct (Z.ltb_spec (rowPrice d r u) (tollL P)) as [Short|Enough].
   + specialize (Pay J). fold P in Pay.
     destruct (Clear ltac:(lia)) as (j & G & b & View). rewrite View.
     exact (apply_spare A d r i u m z R c j G b Flex Walk J Ready ltac:(fold P;lia) Start Pres View).
   + destruct (Ready J) as (V & L & Rap & Long & Line & Dig).
     pose proof (proj2 (first_iff d r u V Rap) Enough) as Fit.
     pose proof (keep_later d r u (u/2) i V L Rap Long
       ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
       Fit (forced_fit _ _ _ Rap Fit) Dig) as Next.
     destruct (run_kept A d r u (u/2) R z c _ m (m-u) Flex Walk V Rap Line Next Start Keep ltac:(lia))
       as (Y & post & dst & Run & End & I).
     replace (u+(m-u)) with m in End,I by lia.
     exists dst. exact (conj Run (Flex _ _ _ _ _ [] End (proj2 I))).
 - assert (u=m) by lia. subst m. unfold afterPasses. rewrite Nat.sub_diag.
   exists c. split;[apply evstep_refl|]. exact (Flex _ _ _ _ _ [] Start (proj2 Keep)).
Qed.
End lin3e766_roll.

Module lin3f16_older.
Import List lin3e35_kap lin3e714_reserve lin3e714_train lin3e715_saved lin3e659_bound lin3e653_find lin3e699_guard lin3e712_rest lin3e93_sweep.
Local Opaque previousGaps.
Lemma tagged_train r P j h gs :
 (1<=r)%Z -> 128<=P -> j<>KV -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) j h q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) j h (q+length gs) 3 d.
Proof.
 intros R L J G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P j h q 3 s g R L ltac:(lia) J F X)
     as (u & E & V). rewrite T in V.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) V).
Qed.
Lemma older_count k q : 7<=k -> length (previousGaps k q)<=q/2.
Proof.
 intro K. rewrite (proj1 (saved_gaps k q ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K))))). unfold wideMarker.
 exact (proj1 (boundary_spec _ (q/2))).
Qed.
Lemma last_small k : lastTurn k<=P0K k.
Proof. unfold lastTurn. exact (proj1 (boundary_spec _ (P0K k))). Qed.
Local Opaque lastTurn.
End lin3f16_older.

Module lin3f17_row.
Import lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved lin3e93_sweep.
Definition rowK (f:bool) := if f then K1 else KE.
Definition rowH (f:bool) := if f then 1 else 0.
Definition rowAt mg P f q b := margin mg (p4 P) (rowK f) (rowH f) q b.
Lemma rowK_ok f : rowK f<>KV.
Proof. destruct f;discriminate. Qed.
Lemma rejoin_h r P h q s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P ->
 margin r (p4 P) KV h q 3 s -> taggedGap P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) KE h q 3 d.
Proof.
 intros R L (Q & U) F ((A & B) & E). pose proof (big_price P L). pose proof (small_cost P q L U). rewrite <-E.
 apply (turn_any r (p4 P) h q 3 s g R);auto;lia.
Qed.
End lin3f17_row.

Module lin3f27_link.
Import lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e41_tow lin3e111_marg lin3e227_upper lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop
 lin3e714_reserve lin3e716_iter lin3e717_paid lin3e715_saved lin3e51_wakef lin3e714_train lin3f16_older lin3e257_budget lin3e105_skel lin3e766_roll
 lin3e729_slots lin3f17_row lin3e93_sweep.
Local Opaque valueAt wideMarker p4 BQ.
Inductive front := FE | F1 | FV.
Definition fK fr := match fr with FE=>KE | F1=>K1 | FV=>KV end.
(* The same saved gaps are crossed at either head digit. *)
Definition headDigit fr x := match fr with F1=>1-x | _=>x end.
Definition atHead x mg P fr q s := margin mg (p4 P) (fK fr) (headDigit fr x) q 3 s.
Definition fH fr := match fr with F1=>1 | _=>0 end.
Definition frontAt mg P fr q s := margin mg (p4 P) (fK fr) (fH fr) q 3 s.
Definition afterGaps fr n := match fr with FV=>match n with 0=>FV | S _=>FE end | _=>fr end.
Definition gapAdj fr n := match fr with FV=>match n with 0=>0 | S _=>1 end | _=>0 end.
(* The first saved marker resets the residue to three. An FV entry
   rejoins FE on that marker without gaining a unit of width. *)
Lemma gaps_from mg P h fr b gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 (b=3 \/ (fr<>FV /\ length gs<>0)) ->
 margin mg (p4 P) (fK fr) (headDigit fr h) q b s ->
 let out:=afterGaps fr (length gs) in
 exists e,vtrain s gs=Some e /\
   margin mg (p4 P) (fK out) (headDigit out h) (q+length gs-gapAdj fr (length gs)) 3 e.
Proof.
 intros R L T Q Lim B H. destruct T as [|g gs G T];cbn [length] in *.
 - assert (b=3) by tauto. subst b. exists s. destruct fr;cbn [afterGaps gapAdj];
     rewrite Nat.add_0_r,Nat.sub_0_r;exact (conj eq_refl H).
 - assert (E:exists v,vmk s g=Some v /\
     margin mg (p4 P) (fK (afterGaps fr 1)) (headDigit fr h) (S q-gapAdj fr 1) 3 v).
   { assert (K:fr=FV \/ fK fr<>KV) by (destruct fr;[right;discriminate|right;discriminate|left;reflexivity]).
     destruct K as [J|J].
     - subst fr.
       destruct B as [->|[N _]];[|contradiction]. cbn [gapAdj Nat.sub]. rewrite Nat.sub_0_r.
       exact (rejoin_h mg P h q s g R L ltac:(lia) H G).
     - destruct G as (X & Gr).
       destruct (scale_marker mg P (fK fr) (headDigit fr h) q b s g R L ltac:(lia) J H X)
         as (v & V & A).
       rewrite Gr in A. exists v. destruct fr;[| |contradiction];
         cbn [gapAdj];rewrite Nat.sub_0_r;exact (conj V A). }
   destruct E as (v & V & A).
   assert (D:gapAdj fr 1<=1) by (destruct fr;cbn [gapAdj];lia).
   destruct (tagged_train mg P (fK (afterGaps fr 1)) (headDigit fr h) gs R L
     ltac:(destruct fr;discriminate) T (S q-gapAdj fr 1) v ltac:(lia) ltac:(lia) A) as (e & X & W).
   exists e. cbn [vtrain]. rewrite V. split;[exact X|].
   replace (S q-gapAdj fr 1+length gs) with (q+S (length gs)-gapAdj fr 1) in W by lia.
   destruct fr;exact W.
Qed.
Lemma gaps_head x mg P fr gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 atHead x mg P fr q s ->
 exists e,vtrain s gs=Some e /\
  atHead x mg P (afterGaps fr (length gs)) (q+length gs-gapAdj fr (length gs)) e.
Proof.
 intros R L T Q Lim H.
 exact (gaps_from mg P x fr 3 gs q s R L T Q Lim (or_introl eq_refl) H).
Qed.
Lemma gaps_front mg P fr gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 frontAt mg P fr q s ->
 exists e,vtrain s gs=Some e /\
  frontAt mg P (afterGaps fr (length gs)) (q+length gs-gapAdj fr (length gs)) e.
Proof. exact (gaps_head 0 mg P fr gs q s). Qed.
Definition wordOK P g :=
 let p:=2*P+3 in
 bchk p g=true /\ (forall q,q<=limit (2*P+1) -> (BQ q<=Z.of_N (g-bneed p))%Z) /\
 (Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Lemma p4_nonneg a : (0<=p4 a)%Z.
Proof. rewrite p4_eq. apply Z.pow_nonneg. lia. Qed.
Lemma limit_mono a b : a<=b -> limit a<=limit b.
Proof. intro H. unfold limit. apply Nat.pow_le_mono_l. lia. Qed.
Definition botFront fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,None=>afterGaps fr 1 | Some _,None=>match fr with FE=>FV | _=>FE end | _,_=>F1 end.
Lemma gapAdj_le fr n : gapAdj fr n<=1 /\ gapAdj fr n<=n.
Proof. destruct fr,n;cbn;lia. Qed.
Definition paidOK d r u0 := forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> 0<h -> y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Definition midOK d r u0 := forall u y K,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z.
Definition leanOK d r u0 := forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 let D:=(tollL P-x)%Z in let g:=(Z.of_N (gapAt d r u h)-4*D-12)%Z in
 u0<=u -> y<=limit P -> (AP P<x<tollL P)%Z ->
 (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N g).
Definition rowRuns d r u m (v:lin3e257_budget.fields) T := afterPasses d r u (u/2) m (slotRuns (dP d) v T).
Definition rowGrow d r u m := savedCount d r u (u/2) (m-u)+(m-u)*(dP d+3)+u/2+3*dP d+10.
End lin3f27_link.

Module lin3i36_visit.
Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain lin3e582_flow lin3e583_block lin3e636_ports
 lin3e666_tail lin3e674_clock lin3e674_lift.
Definition overV (A:visitState) d r : visitState :=
 fun R h t c => exists z, overRow d r h z t /\ A R (thirdDate h) z c.
Definition visitsV P (g:nat->Z) m (A:visitState) :=
 flexible P A /\ walkingVisits P g m A.
Theorem flexible_over A d r : flexible (dP d) A -> flexible (Pnx (dP d)) (overV A d r).
Proof.
 intros F R j z c T w (v & B & H) E. unfold overRow in B.
 destruct (slots_tail _ _ _ _ _ _ _ _ _ B E) as (y & L & Eq).
 exists y. exact (conj L (F _ _ _ _ _ _ H Eq)).
Qed.
(* Any flat stretch up to an earlier date is a sequence of walks.
   We need to lift only the single-walk property to the next row. *)
Lemma flat_of_walking P g m A b : b<=m -> walkingVisits P g m A -> flatVisits P g b A.
Proof.
 intros B Walk R j t c q a p w L H Start Act.
 refine (lin3e614_free.flat_steps P g b (A R) _ j q a p t a w c L H Act Start).
 intros i z s v I Next Up.
 apply (Walk R i z s v R ltac:(lia) Next).
 intros X G. exact (lin3e103_asc.ascV_W _ _ _ _ _ _ (Up X) G R).
Qed.
Lemma visits_ext P g g' m A : (forall u,u<m -> g u=g' u) -> visitsV P g m A -> visitsV P g' m A.
Proof.
 intros E [F Walk]. split;[exact F|].
 intros R j t c v Tail Hj Start Run. rewrite <-(E j ltac:(lia)) in Run. exact (Walk R j t c v Tail Hj Start Run).
Qed.
Theorem over_visits A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay [F Walk]. split;[exact (flexible_over A d r F)|].
 intros R j t c v Tail Hj (z & O & Start) Run.
 destruct (walking_parent d r j z R Tail t v Rg (fun l H=>Pay l ltac:(lia)) O Run) as (s & w & Path & Step & O').
 assert (L:thirdDate (S j)<=m) by (unfold thirdDate in *;lia).
 assert (E:thirdDate (S j)=S (thirdDate j+3)) by (unfold thirdDate;lia).
 pose proof (flat_of_walking _ _ _ _ _ L Walk) as Flat.
 destruct (Flat R (thirdDate j) z c 3 false 0 s ltac:(lia) ltac:(lia) Start Path) as (mid & Move & Next).
 destruct (Walk R (thirdDate j+3) s mid w Tail ltac:(lia) Next Step) as (dst & Back & Done).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Back)|].
 exists w. split;[exact O'|]. rewrite E. exact Done.
Qed.
End lin3i36_visit.

Module lin3f27_fold.
Import lin3e20_zone.
Fixpoint liftP n P := match n with 0=>P | S a=>liftP a (Pnx P) end.
End lin3f27_fold.

Module lin3e767_walk.
Import List lin3e9_unit lin3e27_merge lin3e34_tr.
Local Open Scope Z_scope.
Local Opaque KR.
Definition spentSlot P x g :=
 ([Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true)],@None N,
  Some (Z.to_N (Z.of_N g-4-MRof P x))).
End lin3e767_walk.

Module lin3e771_resume.
Import List lin3e41_tow lin3e570_row lin3e20_zone lin3e766_roll lin3e768_pass.
Local Opaque rowPrice backGap.
Definition afterExtra d r u m g U :=
 let P:=dP d in
 afterPasses d r (S u) (u/2) m (runsZ P [([backGap P (rowPrice d r u) g],None,None)] U).
End lin3e771_resume.

Module lin3f56_lean.
Import List lin3e9_unit lin3e38_sz lin3e41_tow lin3e111_marg lin3e123_tg lin3e227_upper lin3e573_order lin3e665_align lin3e714_train lin3e0_fastphi
 lin3e669_align lin3e657_gap lin3e659_bound lin3e664_prefix lin3e707_cost lin3e717_paid lin3e318_three lin3e717_lean lin3e725_tag lin3e93_sweep
 lin3e717_cap lin3e108_end lin3f27_link.
Local Open Scope Z_scope.
Local Opaque valueAt wideMarker.
Definition clearOK d r (u0:nat) := forall (u y:nat),
 let P:=dP d in let x:=valueAt d r u (wideMarker d r u) in
 (u0<=u)%nat -> (y<=lin3e714_train.limit P)%nat -> 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Lemma old_value d r u j : plainRow d r -> rapid d -> (j<u)%nat ->
 0<=3*valueAt d r (u-1) j<=valueAt d r u j.
Proof.
 intros A (La & Ka & _) J. pose proof (proj1 A) as V.
 pose proof (floor_value d r (u-1) j V ltac:(lia)) as F.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as Lo.
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. nia.
Qed.
Theorem lean_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> leanOK d r u0.
Proof.
 intros A Rp U3 u y h P x D g U Y H.
 pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (old_value d r u h A Rp ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y). lia.
 - pose proof (plain_digit d r (u-1) h A ltac:(lia)) as Digit. fold z in Digit.
   pose proof (proj1 (proj2 A)) as P4. fold P in P4.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);lia).
   lia.
Qed.
Theorem paid_general d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0.
Proof.
 intros A Rp U3 Cl. pose proof (proj1 A) as V.
 pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 split.
 - intros u y h P x U J Y T.
   destruct (usable d r u V) as (B & _ & Bd). fold h in B,Bd.
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   apply end_form.
   + specialize (Bd (h-1)%nat ltac:(lia)).
     pose proof (old_value d r u (h-1) A Rp ltac:(lia)) as O.
     pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
     replace (S (h-1)) with h in E by lia. fold x in E.
     change (RegSz P) in L. fold P in Bd.
     rewrite (AP_R _ L) in Bd. pose proof (L_A P L).
     unfold tollL in *. rewrite (UK_R P L) in *. rewrite p4_eq. lia.
   + pose proof (plain_digit d r u h A ltac:(lia)) as E. fold x in E.
     fold P in P4. change (RegSz P) in L.
     pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
     assert (F:tollL P mod 4=0) by (unfold tollL;rewrite (UK_R P L);lia). lia.
 - intros u y K h P x U Y E (J & G & _).
   pose proof (Cl u y U Y) as D. fold P in D. fold h in D. fold x in D. pose proof (BQ_ge y).
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
   change (0<=UKg K-(UKg P-x)) in G.
   rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.
Theorem lean_triple d r u0 : plainRow d r -> rapid d -> (3<=u0)%nat -> clearOK d r u0 ->
 paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros A Rp U3 Cl. destruct (paid_general d r u0 A Rp U3 Cl) as [Hp Hm].
 exact (conj Hp (conj Hm (lean_general d r u0 A Rp U3))).
Qed.
End lin3f56_lean.

Module lin3e720_law.
Import lin3e223_place lin3e549_second lin3e557_fields lin3e288_reserve lin3e505_pay lin3e507_seq.
Definition placed k u := fee k (rootAge u).
Definition merged k u :=
 let d:=rootAge u in save (upperP k) (Z.to_N (normalGap k u))
    (exitPay k (2*d) d) (exitPay k (2*d+1) (S d)).
Local Opaque lin3h16_e507_seq.fee save normalGap lin3h15_e505_pay.exitPay.
End lin3e720_law.

Module lin3e722_cap.
Import List lin3e27_merge lin3e38_sz lin3e42_fast lin3e9_unit lin3e38_lvk lin3e713_cap.
Local Open Scope Z_scope.
Theorem og_full P : RegA P ->
 let A:=4^Z.of_nat P in let O:=OGc (S P) (KR P) true in
 128*(A*A)<=O<=1024*(A*A).
Proof.
 intros R A O. destruct R as [D T]. unfold O. split.
 - pose proof (OG_R _ D). pose proof (A_big _ D).
   assert (1000000*A<=A*A) by (unfold A;nia). unfold A in *. lia.
 - rewrite <-(OGf_eq P (conj D T)).
 unfold OGf,PEf,KRf,Cwf,Lz,cKf.
 replace (Z.of_nat (2*S P+2)) with (2*(Z.of_nat P+1)+2) by lia.
 apply og_bound.
   + exact (A_big _ D).
   + lia.
   + exact (n_A _ D).
   + exact (L_A _ D).
   + unfold A. change 4 with (4^1) at 1. rewrite <-!Z.pow_add_r by lia. f_equal.
   pose proof (proj1 D). lia.
   + rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   replace (16^Z.of_nat P) with (A*A) by (unfold A;rewrite <-Z.pow_mul_l;reflexivity).
   pose proof (A_big _ D). unfold A in *. lia.
Qed.
End lin3e722_cap.

Module lin3e722_price.
Import lin3e223_place lin3e504_hist lin3e669_origin lin3e715_saved lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update lin3e38_fin lin3e546_band
 lin3e717_cap lin3e505_pay lin3e557_fields lin3e668_law.
Local Opaque lin3h15_e505_pay.exitPay finalCall.
Definition earlyPrice P x := (0<=x /\ 4*x<=4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma earlier k C v :
 4<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C ->
 earlyPrice (upperP k) (exitPay k v (markerAt 2 v)).
Proof.
 intros K F L U.
 assert (J:markerAt 2 v<v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)).
 split;[apply floor_root;lia|]. split;[|apply marker_digit;lia].
 rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 pose proof (proj1 (limit_iff k v ltac:(lia)) (proj1 F v U)) as H.
 unfold lin3h17_e546_band.fitsLast,M2K in H. unfold upperP. lia.
Qed.
Local Transparent finalCall.
Lemma last_dates C :
 let d:=rootAge (S (finalCall C)) in
 12<=C -> C mod 4=3 -> 2<=d /\ C=2*d+3.
Proof.
 intros d L H. unfold d,rootAge,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem three_prices k C :
 let d:=rootAge (S (finalCall C)) in let P:=upperP k in
 4<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 earlyPrice P (exitPay k (2*d) d) /\ earlyPrice P (exitPay k (2*d+1) (S d)) /\
 earlyPrice P (exitPay k (2*d+2) (S d)).
Proof.
 intros d P K F L H. destruct (last_dates C L H) as [A E]. fold d in A,E.
 pose proof (earlier k C (2*d) K F ltac:(lia) ltac:(lia)) as X.
 pose proof (earlier k C (2*d+1) K F ltac:(lia) ltac:(lia)) as Y.
 pose proof (earlier k C (2*d+2) K F ltac:(lia) ltac:(lia)) as Z0.
 replace (markerAt 2 (2*d)) with d in X by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 replace (markerAt 2 (2*d+1)) with (S d) in Y by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=0);lia).
 replace (markerAt 2 (2*d+2)) with (S d) in Z0 by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 exact (conj X (conj Y Z0)).
Qed.
End lin3e722_price.

Module lin3e722_place.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e38_sz lin3e105_skel lin3e223_place lin3e227_upper lin3e548_cut lin3e507_seq lin3e668_law
 lin3e720_law lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e722_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque finalCall p4.
Definition priceA P g := p4 P<=Z.of_N g<=p4 (Pnx P) /\ rN g=1%nat.
Lemma good_fee P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 priceA P (Z.to_N (gz G+4*c-KR P-tollL P)).
Proof.
 intros R D (B & U & Digit) (C & V & _) G.
 pose proof (proj1 R) as L.
 pose proof (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 pose proof (og_digit P R D) as E.
 pose proof (paid_space P ltac:(pose proof (proj1 L);lia)) as T.
 pose proof (A_big P L).
 unfold priceA,gz,tollL. rewrite (KR_R _ L),(UK_R _ L). unfold G. rewrite (Z2N.id _ J).
 rewrite p4_eq in T|-*. split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|lia]. destruct D as [z D].
 pose proof (f_equal Z.of_nat D) as F. rewrite Nat2Z.inj_mul in F.
 change (Z.of_nat 4) with 4 in F. lia.
Qed.
Theorem placement k C :
 (4<=k)%nat -> lin3e548_cut.firstOver k C -> (12<=C)%nat -> (C mod 4=3)%nat ->
 priceA (upperP k) (placed k (S (finalCall C))).
Proof.
 intros K F L H. destruct (three_prices k C K F L H) as (_ & B & D).
 unfold placed,lin3h16_e507_seq.fee. apply good_fee.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2)%nat. unfold upperP,Pnx. lia.
 - exact B.
 - exact D.
Qed.
End lin3e722_place.

Module lin3e724_tok.
Import List lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e237_budget lin3e257_div lin3e271_full lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e105_skel lin3e724_poly
 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma next_y P :
 16*p4 (Pnx P)=FF (pc3 P)*FF (pc3 P).
Proof.
 rewrite p4_eq. change 16 with (4^2). unfold FF,pc3.
 rewrite <-!Z.pow_add_r by lia. f_equal. unfold Pnx. lia.
Qed.
Lemma gold P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 Z.of_N (train_cost P b c)=hitCost P b c /\ Z.of_N (train_cost P b c) mod 4=1.
Proof.
 intros R M B C. pose proof (good_fee _ _ _ R M B C) as [_ D].
 pose proof (proj1 R) as L.
 destruct B as (B & U & _). destruct C as (C & V & _).
 destruct (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 split.
 - unfold train_cost,hitCost,gz,tollL. rewrite (Z2N.id _ J).
   rewrite (KR_R _ L) in H|-*. rewrite (UK_R _ L). lia.
 - change (rN (train_cost P b c)=1%nat) in D. unfold rN in D.
   change (Z.of_N (train_cost P b c) mod Z.of_N 4=1). rewrite <-N2Z.inj_mod. lia.
Qed.
(* The token of the contact x of a root: its last digit, the common upper bound and a lower bound linear in x. *)
Lemma line_inputs A p L O E b c x G :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 -> 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=c -> c<=8*A -> 0<=x<=6*A ->
 G=(128*A+1)*b+O-4+4*c-(24*L-9*p-4)-(8*L-3*p-4) ->
 let r:=128*A*x+E-(G-4) in -64*(A*A)<=r<=128*(A*x)+32*A /\ 0<=(128*A+1)*x+O-3-(128*A*x+E)+(G-4)<=2048*(A*A).
Proof.
 intros A0 U V L0 B D X Y J K T H r. assert (1000000*A<=A*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) X). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Y). pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) (proj1 T)).
 unfold r. split;lia.
Qed.
Lemma line_poly A p r d x y G : 1000000<=A -> 0<=p -> 12*p+4<=4*A -> -64*(A*A)<=r<=128*(A*x)+32*A -> 0<=d<=2048*(A*A) -> 16*y=(1024*(A*A))*(1024*(A*A)) ->
 G=22*(1024*(A*A))^2-120*(2*p+3+3)*(1024*(A*A)+1)-127-30*(1024*(A*A))*r+15*d+5*(2*(1024*(A*A))+12*(2*p+3)+55) ->
 1024*(A*(A*A))*(22528*A-3840*x-960)-245760*(A*A)*(p+4)<=G+60 /\ G+60<=15*(32*y).
Proof.
 intros A0 P V R D Y H. assert (AA:1000000*A<=A*A) by (apply Z.mul_le_mono_nonneg_r;lia). set (w:=A*A) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ w ltac:(lia) (proj1 R)) as R1. pose proof (Z.mul_le_mono_nonneg_l _ _ w ltac:(lia) (proj2 R)) as R2.
 replace (1024*(A*w)*(22528*A-3840*x-960)) with (23068672*(w*w)-30720*(w*(128*(A*x)+32*A))) by (unfold w;ring).
 replace (30*(1024*w)*r) with (30720*(w*r)) in H by ring. replace (22*(1024*w)^2) with (23068672*(w*w)) in H by ring. replace (w*(-64*w)) with (-64*(w*w)) in R1 by ring.
 split;lia.
Qed.
(* A contact only sees the sum of the two outside digits. This covers
   both the stored prices (3,3) and the ordinary remainders (1,1). *)
Lemma contact_line P b c x q :
 RegA P -> (P mod 4=0)%nat ->
 let A:=4^Z.of_nat P in let G:=hitCost P b c in
 0<=b -> 4*b<=A -> 0<=c<=8*A -> 0<=x<=6*A ->
 let r:=128*A*x+PEc (S P) (KR P) true-(G-4) in
 let d:=(128*A+1)*x+OGc (S P) (KR P) true-3-r in
 let f:=FF (pc3 P) in
 q=CD P-30*f*r+5*(3*d+2*f+12*Z.of_nat (pc3 P)+55) ->
 1024*(A*(A*A))*(22528*A-3840*x-960)-245760*(A*A)*(Z.of_nat P+4)<=q+60 /\
 q+60<=15*(32*p4 (Pnx P)) /\
 (forall z, 15*(z-4)=q -> (b+x) mod 4=2 -> z mod 4=3).
Proof.
 intros R M A G B U C X r d f H.
 pose proof (proj1 R) as L. pose proof (A_big P L) as Ab.
 assert (Eq:G=(128*A+1)*b+OGc (S P) (KR P) true-4+4*c-
    (24*Z.of_N (lin3b1_jump.LpN P)-9*Z.of_nat P-4)-(8*Z.of_N (lin3b1_jump.LpN P)-3*Z.of_nat P-4)).
 { unfold G,hitCost,tollL. rewrite (KR_R _ L) at 2. rewrite (UK_R _ L). reflexivity. }
 destruct (line_inputs _ _ _ _ _ _ _ _ _ Ab (Nat2Z.is_nonneg P) (n_A _ L)
   (L_A _ L) (og_full P R) (OGPE_R _ L) B U (proj1 C) (proj2 C) X Eq) as (Low & High).
 unfold CD in H. fold (pc3 P) in H. fold f in H.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in H by (unfold pc3;clear;lia).
 assert (E:q=22*f^2-120*(2*Z.of_nat P+3+3)*(f+1)-127-30*f*r+
   15*d+5*(2*f+12*(2*Z.of_nat P+3)+55)) by (rewrite H;ring).
 pose proof (next_y P) as Y. fold f in Y. pose proof (third_ff P) as F. fold f in F.
 rewrite F in E,Y. unfold d,r in E.
 replace ((128*A+1)*x+OGc (S P) (KR P) true-3-(128*A*x+PEc (S P) (KR P) true-(G-4)))
   with ((128*A+1)*x+OGc (S P) (KR P) true-3-(128*A*x+PEc (S P) (KR P) true)+(G-4)) in E by ring.
 destruct (line_poly _ _ _ _ _ _ _ Ab (Nat2Z.is_nonneg P) (n_A _ L) Low High Y E)
   as (T & T2). split;[exact T|]. split;[exact T2|].
 intros z Hz Dig. rewrite <-F in E. rewrite E in Hz.
 assert (D:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;clear;lia).
 pose proof (og_digit P R M) as Od.
 refine (token_res_sum f _ _ x _ _ G z ltac:(rewrite F;clear;lia) _ Od D Hz).
 clear - Dig Eq Od. lia.
Qed.
Theorem token_line P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x<=6*4^Z.of_nat P -> x mod 4=3 ->
 let A:=4^Z.of_nat P in let v:=token P x (train_cost P b c)-2 in
 1024*(A*(A*A))*(22528*A-3840*x-960)-245760*(A*A)*(Z.of_nat P+4)<=15*v /\ v<=32*p4 (Pnx P) /\ v mod 4=3.
Proof.
 intros R M B C X S0 A0 v. set (g:=train_cost P b c) in *. destruct (gold _ _ _ R M B C) as [Eq Digit]. fold g in Eq,Digit.
 destruct B as (B & U & Db). destruct C as (C & V & _).
 assert (E:15*(v-4)=yield3 P x g) by (unfold v;replace (token P x g-2-4) with (token P x g-6) by lia;exact (proj1 (exact_fees P x g))).
 pose proof (contact_line P b c x (yield3 P x g) R M B U ltac:(lia) X) as Q.
 cbv zeta in Q. destruct Q as (Low & High & Dig).
 - unfold yield3,price3. rewrite Eq. ring.
 - split;[lia|]. split;[lia|]. exact (Dig v E ltac:(lia)).
Qed.
Lemma next_square P : p4 (Pnx P)=65536*((4^Z.of_nat P*4^Z.of_nat P)*(4^Z.of_nat P*4^Z.of_nat P)).
Proof. pose proof (next_y P) as Y. rewrite third_ff in Y. lia. Qed.
Definition richToken P v := 4*p4 (Pnx P)<=v<=32*p4 (Pnx P) /\ v mod 4=3.
Lemma rich_line P x v : RegA P ->
 let a:=4^Z.of_nat P in 0<=x -> 4*x<=a ->
 1024*(a*(a*a))*(22528*a-3840*x-960)-245760*(a*a)*(Z.of_nat P+4)<=15*v ->
 4*p4 (Pnx P)<=v.
Proof.
 intros R a X0 X T. pose proof (A_big P (proj1 R)) as A. pose proof (n_A _ (proj1 R)) as N.
 rewrite next_square. fold a in A,N |- *. clearbody a.
 assert (H:1024*(a*(a*a))*(21567*a)<=1024*(a*(a*a))*(22528*a-3840*x-960)) by (apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (K:(a*a)*(Z.of_nat P+4)<=(a*a)*a) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|lia]).
 lia.
Qed.
Theorem returned_band P b c x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 earlyPrice P x -> richToken P (token P x (train_cost P b c)-2).
Proof.
 intros R M B C (X0 & X & S0). pose proof (A_big P (proj1 R)) as A. pose proof (n_A _ (proj1 R)) as N. destruct (token_line P b c x R M B C ltac:(lia) S0) as (T & U & D).
 exact (conj (conj (rich_line P x _ R X0 X T) U) D).
Qed.
End lin3e724_tok.

Module lin3e724_save.
Import List lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e35_hcr lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper
 lin3e288_reserve lin3e722_cap lin3e722_price lin3e723_intro lin3e105_skel lin3e123_chk lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma cost_frozen P :
 (P mod 4=0)%nat ->
 let h:=Z.of_N (frozenCost P) in let A:=4^Z.of_nat P in
 0<=h<=1024*(A*A) /\ h mod 4=0.
Proof.
 intros D h A. unfold h,frozenCost. rewrite bneedV_Z,LpF_eq by lia.
 pose proof (pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
 rewrite !Z.pow_add_r in E by (clear;lia).
 change (4^3) with 64 in E. pose proof (LpN_lin (2*P+2)). unfold A. replace (2*P+3-1)%nat with (2*P+2)%nat by lia. split;[split;lia|].
 apply Nat.mod_divide in D;[|lia]. destruct D as [w ->]. lia.
Qed.
Lemma saved_poly A p L O E b a Y h z :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> b<=11*A -> 0<=a -> a<=8*A ->
 16384*(A*A)<=Y -> 0<=h<=1024*(A*A) -> 5*Y<=4*z<=128*Y ->
 let g:=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4) in
 0<=g /\ Y<=g-4-(128*A*b+E-(-(14*p+36)))-4-h<=64*Y.
Proof.
 intros H U V J B F D M L0 W S0 C Z0 g.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) M).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) D).
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold g. split;lia.
Qed.
(* The next row can freeze either kind of word. Only its cost and
   its residue modulo four enter the calculation. *)
Lemma save_costed P a b z cost :
 RegA P -> (P mod 4=0)%nat -> 0<=a -> a<=8*4^Z.of_nat P ->
 0<=b<=11*4^Z.of_nat P ->
 (5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P))%Z /\ z mod 4=3 ->
 0<=Z.of_N cost<=1024*(4^Z.of_nat P*4^Z.of_nat P) /\ Z.of_N cost mod 4=0 ->
 let g:=save P (Z.to_N z) a b in
 p4 (Pnx P)<=Z.of_N g-Z.of_N cost<=64*p4 (Pnx P) /\ rN (g-cost)%N=3%nat.
Proof.
 intros R D A X (B & H) (Z0 & V) (Cost & Digit) g.
 pose proof (proj1 R) as L.
 assert (U:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite next_square. pose proof (A_big _ L). nia. }
 destruct (saved_poly _ _ _ _ _ b a _ _ _ (A_big _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (L_A _ L) (og_full P R) (OGPE_R _ L) B H A X U Cost Z0) as [F E].
 pose proof (A_big _ L). assert (0<p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;(clear;lia)).
 assert (T:Z.of_N g=z-4+4*a-KR P-tollL P-4-
   (128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psiE0f P)-4).
 { unfold g,save,hold,gz. rewrite <-(psiE0f_eq P R),<-(cOv4_eq P R).
   rewrite (Z2N.id z) by lia. unfold tollL.
   assert (K:0<=z-4+4*a-KR P-(lin3d25_window.UoN P+lin3s6_kd.KdC P)).
   { rewrite (KR_R P L),(UK_R P L). exact F. }
   rewrite (Z2N.id _ K). apply Z2N.id.
   rewrite (KR_R P L) at 1. rewrite (UK_R P L). unfold psiE0f. lia. }
 unfold tollL in T. rewrite (KR_R P L) in T at 1. rewrite (UK_R P L) in T. unfold psiE0f in T.
 split;[(clear - E T g;lia)|].
 assert (M:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;lia).
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|(clear;lia)]. destruct D as [w D].
 pose proof (f_equal Z.of_nat D) as N. rewrite Nat2Z.inj_mul in N.
 change (Z.of_nat 4) with 4 in N. clear - D Digit E H0 M T U V g;lia.
Qed.
(* The price saved for the next row, for any second price up to 11 * 4^P and any token between 5/4 and 32 times 4^(Pnx P). *)
Theorem save_wide P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> 0<=b<=11*4^Z.of_nat P ->
 (5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P))%Z /\ (z mod 4=3)%Z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D (A & X & _) B T.
 exact (save_costed P a b z (frozenCost P) R D A ltac:(lia) B T (cost_frozen P D)).
Qed.
Theorem saved_price P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> earlyPrice P b ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D A (B & H & _) (Z0 & V). pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as F. assert (N:0<=p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Z1:5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P)) by (clear - Z0 N;lia).
 exact (save_wide P a b z R D A ltac:(clear - B H F;lia) (conj Z1 V)).
Qed.
End lin3e724_save.

Module lin3e734_prices.
Import lin3e42_fast lin3e723_intro lin3e722_place lin3e41_tow lin3e565_pass lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok
 lin3e724_save lin3e725_tag.
Local Opaque rowPrice.
Definition paidWindow d r h :=
 forall i, h<i<h+7 -> earlyPrice (dP d) (rowPrice d r i).
Lemma from_previous d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 -> paidWindow d r h ->
 priceA P (feeAt d r (h+4)) /\
 priceB P (savedAt d r (h+4) (keptAt d r h)) /\
 residueB P (savedAt d r (h+4) (keptAt d r h))=3.
Proof.
 intros P R D Pay. split.
 - exact (good_fee P _ _ R D (Pay (S (h+4)) ltac:(lia)) (Pay (S (S (h+4))) ltac:(lia))).
 - pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
      (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as B.
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2).
   rewrite <-Z2N.inj_sub by lia.
   exact (saved_price P _ _ _ R D (Pay (h+4) ltac:(lia)) (Pay (S (h+4)) ltac:(lia)) B).
Qed.
Lemma paid_window d r h :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z ->
 (forall i,h<i<h+7 -> rowFund d r i) -> paidWindow d r h.
Proof.
 intros A M F i I.
 destruct (price_bounds _ _ _ (F i I)) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
End lin3e734_prices.

Module lin3e737_size.
Import lin3e42_fast lin3e38_sz lin3e722_cap lin3e722_gap lin3e722_price lin3e9_inv lin3e227_upper lin3e271_full lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma half_cap P :
 2048*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (2*P+6).
Proof.
 rewrite p4_eq. replace (Z.of_nat (2*P+6)) with (6+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. change (4^6) with 4096.
 pose proof (Z.square_nonneg (4^Z.of_nat P)). unfold Z.square in *. lia.
Qed.
Lemma small_charge P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 Z.of_N (train_cost P b c)<=p4 (2*P+6).
Proof.
 intros R D (B & U & Digit) (C & V & _).
 pose proof (proj1 R) as L.
 destruct (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 pose proof (half_cap P). pose proof (A_big P L).
 unfold train_cost,gz,tollL. rewrite (Z2N.id _ J).
 rewrite (KR_R _ L) in H|-*. rewrite (UK_R _ L). rewrite Z2N.id by lia. lia.
Qed.
End lin3e737_size.

Module lin3e737_slots.
Import lin3e41_tow lin3e525_tick lin3e570_slots lin3e729_quiet lin3e136_foldv.
Lemma odd_quiet d r h :
 h mod 2=1 ->
 advanceFields d r (h+4) 3 ((h+4)/2,keptAt d r h,None,None)=
 ((h+4+3)/2,sixGap (dP d),Some (feeAt d r (h+4)),
   Some (savedAt d r (h+4) (keptAt d r h))).
Proof.
 intro D. apply odd_slots. rewrite Nat.add_mod by lia. rewrite D. reflexivity.
Qed.
End lin3e737_slots.

Module lin3e735_train.
Import lin3r_rules lin3e9_unit lin3e41_tow lin3e570_row lin3e570_block lin3e725_tag lin3e573_order.
Local Opaque rowFund.
Lemma original_prices d r x :
 plainRow d r -> 0<x -> (dM d<=AP (dP d))%Z ->
 rowFund d r (x-1) -> pricesFit d r x (x/2).
Proof.
 intros D X M F. pose proof (proj2 (price_bounds _ _ _ F)) as T.
 pose proof (proj1 D) as [Lv [_ [Pos _]]]. set (v:=x-1) in *.
 change (valueAt d r v (v/2)<=dM d)%Z in T.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact D|lia|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) Lv Pos ltac:(lia)
    ltac:(lia) (le_n _) ltac:(lia)) (Z.le_trans _ _ _ T M)).
Qed.
End lin3e735_train.

Module lin3e669_entry.
Import List lin3e525_bridge lin3e91_chain lin3e636_ports.
Local Opaque freeAt.
Definition onRoot n : visitState := fun R u z c=>freeAt n (Fb1R (S n)) R u z c.
End lin3e669_entry.

Module lin3e720_land.
Import lin3r_rules lin3e41_tow lin3e570_row lin3e672_lean lin3e221_loop lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e544_head lin3e548_cut
 lin3e554_source lin3e558_idle lin3e668_law lin3e669_entry lin3e91_chain lin3e257_forget lin3e525_depth lin3e548_count lin3e549_bounds lin3e549_second
 lin3e551_gap lin3e551_read lin3e551_path lin3e556_head lin3e650_root lin3e650_second lin3e578_idle lin3e673_free lin3e674_root.
Local Opaque rootShape rootStock.
Definition tailPhase C := C-S (callDate (finalCall C)).
Definition slots k C :=
 let u:=S (finalCall C) in let v:=launch u in
 snd (atR (lowD k 3) (tailPhase C) (due k v,
       (markerAt 2 v,Z.to_N (normalGap k u),None,None))).
Lemma tail_phase C :
 12<=C -> tailPhase C=C mod 4.
Proof.
 intro L. unfold tailPhase,callDate,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia.
Qed.
Lemma third_phase k C :
 12<=C -> C mod 4=3 -> slots k C=expected k (S (finalCall C)).
Proof. intros L H. unfold slots. rewrite tail_phase,H by exact L. reflexivity. Qed.
Definition landed n C R w c :=
 let k:=level n in
 exists z,rootShape k C z /\ rootStock k z /\ visible z=slots k C /\
   onRoot n R C z c /\ List.tl z=w.
Theorem last_walk n C R t c w Tail :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C ->
 callerState n [] d r R m t c -> walks (dP d) (rowIn d r m) t R w Tail ->
 exists dst,c -[tm]->+ dst /\ landed n C Tail w dst.
Proof.
 intros k d r m K F (z & T & B & Free) Path.
 pose proof (no_caller _ _ _ _ _ _ _ B) as Eq.
 unfold d,r in Path. rewrite second_input,<-Eq in Path.
 pose proof (proj2 (final_bounds k _ C K (lin3e653_start.computed_second k K) F)) as L. fold m in L.
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 destruct (walk_root k m z R Tail w (lin3r_rules.le_4_6 _ K) T (proj1 F _ (proj1 L)) Path) as (v & A & E & Sh & Stock & Rest).
 destruct (free_walk n _ R (callDate m) z c Tail v (earlier_room n (callDate m) (S (C-1)) ltac:(lia) Room) Free A)
   as (mid & Move & Next).
 set (q:=C-S (callDate m)).
 assert (D:S (callDate m)+q=C) by (unfold q;lia).
 assert (J:S (callDate m) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+m));unfold callDate;lia. }
 assert (W:launch (S m)=S (callDate m)) by (unfold launch,callDate;lia).
 rewrite W in Sh.
 destruct (idle_end k (S (callDate m)) q v ltac:(lia) Sh
    (fun i I=>proj1 F i ltac:(lia)) ltac:(unfold callDate in *;lia) Stock) as (y & Y & P & G & V & Left).
 destruct (lin3e619_top.run_prefix n (Fb1R (S n)) Tail _ q false 0 v y mid
   (earlier_room n (S (callDate m)+q) (S (C-1)) ltac:(lia) Room)
   (V false 0) Next) as (dst & Run & Out).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 rewrite D in P,G,Out. rewrite E in Y.
 exists y. split;[exact P|]. split;[exact Left|]. split;[|exact (conj Out Y)].
 destruct Rest as (b & Vis & _ & Gap).
 unfold sight in G. rewrite <-W,Vis in G. unfold slots. fold k m. rewrite <-Gap,N2Z.id.
 exact (f_equal (@snd Z _) G).
Qed.
End lin3e720_land.

Module lin3e668_wrap.
Import List lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e20_zone lin3e91_chain lin3e544_head lin3e636_ports lin3e437_six lin3e554_source lin3e650_root
 lin3e558_idle.
Local Opaque initialUpper secondD rootShape rootStock freeAt.
Definition rootEnd n C R t c :=
 let k:=level n in
 exists z T, rootShape k C z /\ rootStock k z /\ freeAt n (Fb1R (S n)) T C z c /\
   runsZ (upstairs k) (List.tl z) T=runsZ (upstairs k) t R.
Definition extended n m C : visitState :=
 let k:=level n in
 fun R j t c => if j<=?m then callerState n [] (secondD k) (initialUpper k) R j t c
                else rootEnd n C R t c.
Local Transparent secondD.
End lin3e668_wrap.

Module lin3e676_late.
Import List lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e41_tow lin3e617_lift lin3e570_row lin3e91_chain lin3e437_six lin3e554_source
 lin3e636_base lin3e650_root lin3e650_second lin3e578_idle lin3e548_cut lin3e668_wrap lin3e673_free lin3e674_clock lin3e674_root lin3e551_gap.
Local Opaque initialUpper.
Local Transparent extended.
Theorem extended_walk n m C :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 6<=k -> lin3e548_cut.firstOver k C -> callDate m<C<=callDate (S m) ->
 walkingVisits (dP d) (rowIn d r) (S m) (extended n m C).
Proof.
 intros k d r K F L R j t c w Tail M H Path.
 unfold extended in H |- *. destruct (Nat.leb_spec0 j m);[|lia].
 destruct H as (z & T & B & Free). pose proof (no_caller _ _ _ _ _ _ _ B) as Eq.
 unfold d,r in Path. rewrite second_input,<-Eq in Path.
 assert (U:callDate j<C) by (unfold callDate in *;lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 destruct (walk_root k j z R Tail w (lin3r_rules.le_4_6 _ K) T (proj1 F _ U) Path) as (v & A & E & Sh & Stock & Rest).
 destruct (free_walk n _ R (callDate j) z c Tail v (earlier_room n (callDate j) (S (C-1)) ltac:(lia) Room) Free A)
   as (mid & Move & Next).
 set (b:=if S j<=?m then callDate (S j) else C).
 assert (W:callDate j<b<=C /\ b<=callDate (S j)).
 { unfold b. destruct (Nat.leb_spec0 (S j) m);unfold callDate in *;lia. }
 set (q:=b-S (callDate j)).
 assert (D:S (callDate j)+q=b) by (unfold q;lia).
 assert (J:S (callDate j) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+j));unfold callDate;lia. }
 replace (launch (S j)) with (S (callDate j)) in Sh by (unfold callDate,launch;lia).
 destruct (idle_end k (S (callDate j)) q v ltac:(clear - K k;lia) Sh
    (fun i I=>proj1 F i ltac:(clear - I W b q;lia)) ltac:(unfold callDate in *;(clear - J W b q;lia)) Stock) as (y & Y & P & G & V & Left).
 destruct (lin3e619_top.run_prefix n (Fb1R (S n)) Tail _ q false 0 v y mid
   (earlier_room n (S (callDate j)+q) (S (C-1)) ltac:(lia) Room)
   (V false 0) Next) as (dst & Run & Out).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 rewrite D in P,G,Out. rewrite E in Y. unfold b in P,G,Out,D.
 destruct (Nat.leb_spec0 (S j) m).
 - unfold callerState,clockState,lin3e617_lift.pending. fold k. rewrite second_input.
   exists y. split.
   + split;[exact P|]. exists v. split;[exact Rest|].
     replace q with 3 in G by (unfold callDate in D;lia).
     replace (S (callDate j)) with (launch (S j)) in G by (unfold launch,callDate;lia). exact G.
   + split;[rewrite Y;constructor|exact Out].
 - exists y,Tail. rewrite Y. exact (conj P (conj Left (conj Out eq_refl))).
Qed.
End lin3e676_late.

Module lin3e786_clock.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e636_ports lin3e221_loop lin3e437_six lin3e548_cut
 lin3e554_source lin3e668_law lin3e668_wrap lin3e650_root lin3e676_late lin3e720_land.
Local Opaque lin3e653_start.horizonX finalCall secondD initialUpper.
Definition arrived n C B c :=
 let d:=secondD (level n) in
 exists R w,landed n C R w c /\ runsZ (dP d) w R=B.
Definition endClock n C src : visitState :=
 let k:=level n in let d:=secondD k in let m:=finalCall C in
 fun R j t c =>
 if j<=?m then src -[tm]->* c /\ callerState n [] d (initialUpper k) R j t c
 else src -[tm]->+ c /\ arrived n C (runsZ (dP d) t R) c.
Lemma end_flexible n C src :
 flexible (dP (secondD (level n))) (endClock n C src).
Proof.
 intros R j t c T w. unfold endClock. destruct (j<=?finalCall C).
 - intros [Path Start] Eq. exact (conj Path (clock_flexible _ _ _ _ _ _ _ _ _ _ Start Eq)).
 - intros A Eq. rewrite <-Eq. exact A.
Qed.
Lemma end_walking n C src :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 6<=k -> lin3e548_cut.firstOver k C ->
 walkingVisits (dP d) (rowIn d r) (S (finalCall C)) (endClock n C src).
Proof.
 intros k d r K F R j t c w T M. unfold endClock. set (m:=finalCall C) in *.
 rewrite (proj2 (Nat.leb_le j m) ltac:(lia)).
 intros [Path Start] Act. destruct (Nat.leb_spec0 (S j) m) as [L|L].
 - pose proof (proj2 (final_bounds k _ C K (lin3e653_start.computed_second k K) F)) as B.
   assert (A:extended n m C R j t c).
   { unfold extended. rewrite (proj2 (Nat.leb_le j m) ltac:(lia)). exact Start. }
   destruct (extended_walk n m C K F B R j t c w T M A Act) as (dst & Run & At).
   unfold extended in At. rewrite (proj2 (Nat.leb_le _ _) L) in At.
   exists dst. exact (conj Run (conj (evstep_trans _ _ _ _ Path (progress_evstep _ _ _ Run)) At)).
 - assert (j=m) by lia. subst j.
   destruct (last_walk n C R t c w T K F Start Act) as (dst & Run & At).
   exists dst. split;[exact Run|]. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|].
   exists T,w. exact (conj At eq_refl).
Qed.
(* A visit of row two that holds for every flexible walking state brings the register from the call at horizonX k to the root, with the rear B that it leaves. *)
Theorem end_pass n C R B z c : let k:=level n in let d:=secondD k in let r:=initialUpper k in let x:=lin3e653_start.horizonX k in let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C -> callerState n [] d r R x z c ->
 (forall A,flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) (S m) A -> A R x z c -> exists dst,c -[tm]->* dst /\ A B (S m) [] dst) ->
 exists dst,c -[tm]->+ dst /\ arrived n C B dst.
Proof.
 intros k d r x m K F Start Vis. assert (J:x<=m) by exact (proj1 (final_bounds k _ C K (lin3e653_start.computed_second k K) F)).
 destruct (Vis (endClock n C c) (end_flexible _ _ _) (end_walking n C c K F)) as (dst & _ & Out).
 { unfold endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 unfold endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. exists dst. exact Out.
Qed.
End lin3e786_clock.

Module lin3e676_root.
Import List lin3e221_loop lin3e525_depth lin3e41_tow lin3e570_row lin3e91_chain lin3e504_hist lin3e525_plan lin3e257_measured lin3e669_origin
 lin3e525_relay lin3e669_entry lin3e673_free lin3e674_clock.
Local Opaque lin3h15_e504_hist.due.
Theorem root_walk n m :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e525_relay.roomAt n m ->
 walkingVisits (dP d) (rowIn d r) m (onRoot n).
Proof.
 intros k d r K Room R j t c w T B H Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 exact (free_walk n (Fb1R (S n)) R j t c T w (earlier_room n j m ltac:(lia) Room) H Act).
Qed.
End lin3e676_root.

Module lin3e699_walk.
Import List lin3h05_origin lin3e673_free lin3e699_space lin3e221_loop lin3r_rules lin3e223_place lin3e525_bridge lin3e672_lean lin3e540_touch lin3e502_date
 lin3e445_root lin3h07_shift.
Local Opaque upperP.
Lemma root_fits n Q : root_budget n false 2 Q -> budgetO false n Q.
Proof.
 intros [Count [F B]]. rewrite (proj1 (indices Q)) in F. rewrite (proj1 (indices (Q+1))),Nat.add_1_r in Count.
 destruct (indices (Q+2)) as (_ & Ix & It). rewrite Ix,It in B.
 replace (20+8*(Q+2)) with (indexO false Q+8*2) in B by (rewrite index_regular;lia).
 replace (3+2*(Q+2)) with (countO false Q+2*2) in B by (rewrite count_regular;lia).
 exact (conj Count (conj F B)).
Qed.
Theorem walk_exact n Fb R Q z c T post :
 let k:=level n in
 first_date k<=Q -> root_budget n false 2 Q -> freeAt n Fb R Q z c ->
 walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAt n Fb T (S Q) post dst.
Proof. intros k L B. exact (walk_budgetO false n Fb R Q z c T post L (root_fits n Q B)). Qed.
End lin3e699_walk.

Module lin3e699_close.
Import lin3e41_tow lin3e221_loop lin3e257_measured lin3e504_hist lin3e669_origin lin3e676_root lin3e570_row lin3e669_entry lin3e91_chain lin3e525_plan
 lin3e674_clock lin3e696_room lin3e699_guard lin3e699_bound lin3e699_space lin3e699_walk lin3e502_date.
Local Opaque lastRoom lastTurn.
Lemma root_walker n :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> walkingVisits (dP d) (rowIn d r) (lastTurn k) (onRoot n).
Proof.
 intros k d r K R j t c w T B H Act.
 destruct (lt_dec j (lastRoom k)) as [D|D].
 - exact (root_walk n (S j) (lin3r_rules.le_4_6 _ K) (proj2 (room_exact n (S j) K) ltac:(fold k;lia)) R j t c w T (le_n _) H Act).
 - pose proof (mature_room k K).
   assert (Y:first_date k<=j) by lia.
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   exact (walk_exact n (Fb1R (S n)) R j t c T w Y
    (proj2 (exact_budget n j K Y) (proj2 (proj2 (turn_spec k K)) j B)) H Act).
Qed.
End lin3e699_close.

Module lin3h97_link.
Import lin3b2_rle lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3e715_saved lin3e39_sz lin3e77_real lin3e17_ret lin3e257_budget
 lin3e722_place lin3e723_intro lin3f27_link lin3e93_sweep.
Local Opaque p4.
Definition sH fr := match fr with F1=>0 | _=>1 end.
Definition frontS mg P fr q s := margin mg (p4 P) (fK fr) (sH fr) q 3 s.
Lemma frozen_view P g T :
 den (runsB P (Some g) T) 0inf=objsV [OB (2*P+3) g] (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia. reflexivity.
Qed.
Definition pairOK P y g := priceA P y /\ priceB P g /\ ChSz P /\ residueB P g=3.
Definition botGuardS P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G
 | Some y,Some g => fr=FE /\ G=sixGap P /\ pairOK P y g
 | _,_ => False
 end.
End lin3h97_link.

Module lin3h97_row.
Import lin3e41_tow lin3e695_drop.
Definition rowOK (d:ldat) (r:Z) (u0:nat) :=
 128<=dP d /\ linedUp d /\ lin3f27_link.paidOK d r u0 /\ lin3f27_link.midOK d r u0 /\ lin3f27_link.leanOK d r u0.
End lin3h97_row.

Module lin3i42_link.
Import lin3e20_zone lin3e525_tick lin3e714_reserve lin3e39_sz lin3e257_budget lin3e105_skel lin3f10_guard lin3e722_place lin3e723_intro lin3e707_cost
 lin3f27_link lin3h97_link lin3e93_sweep lin3e714_train lin3e715_saved.
Local Opaque p4.
Definition gfront := (front*nat)%type.
Definition stateG mg P (f:gfront) q s := margin mg (p4 P) (fK (fst f)) (sH (fst f)) q (snd f) s.
Definition gapsG (f:gfront) (c:nat) : gfront :=
 match c with
 | 0=>f
 | S c'=>match fst f with
         | FV=>if Nat.eqb (snd f) 3 then (FE,3) else match c' with 0=>(F1,5) | S _=>(F1,3) end
         | fr=>(fr,3)
         end
 end.
Definition gapsOKG (f:gfront) (c:nat) :=
 match c,fst f with S _,FV=>snd f=3 \/ snd f=1 | _,_=>True end.
Definition gapAdjG (f:gfront) (c:nat) := match c,fst f with S _,FV=>1 | _,_=>0 end.
Lemma gaps_G mg P f gs q s :
 rOK mg -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 gapsOKG f (length gs) -> stateG mg P f q s ->
 exists e,vtrain s gs=Some e /\ stateG mg P (gapsG f (length gs)) (q+length gs-gapAdjG f (length gs)) e.
Proof.
 intros R0 L T Q Lim Ok H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct f as [fr b]. unfold stateG in *. cbn [fst snd] in *.
 destruct gs as [|g gs].
 - exists s. cbn [length gapsG gapAdjG]. replace (q+0-0) with q by lia. split;[reflexivity|exact H].
 - pose proof (gaps_from mg P 1 fr b (g::gs) q s R1 L T Q Lim) as Read.
   destruct fr.
   + exact (Read ltac:(right;split;discriminate) H).
   + exact (Read ltac:(right;split;discriminate) H).
   + cbn [gapsOKG fst snd length] in Ok. destruct Ok as [->| ->].
     * exact (Read (or_introl eq_refl) H).
     * (* With residue one, the first gap opens a K1 word at residue five. *)
       inversion T as [|? ? [[Ga Gb] Gr] T1];subst. cbn [length] in *.
       pose proof (big_price P L) as Y. pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as D.
       destruct (unwrap_r mg (p4 P) 1 q s g R0 Y Q H ltac:(lia) Gb) as (a & E & M).
       change (flipH 1) with 0 in M. change (if Nat.eqb 1 1 then q else q-1) with q in M.
       rewrite Gr in M. change (4+3 mod 2) with 5 in M.
       destruct gs as [|g2 gs];cbn [gapsG gapAdjG fst snd length Nat.eqb].
       -- exists a. cbn [vtrain length]. rewrite E. split;[reflexivity|].
          replace (q+1-1) with q by lia. exact M.
       -- destruct (gaps_from mg P 1 F1 5 (g2::gs) q a R1 L T1 Q ltac:(cbn [length] in *;lia)
            ltac:(right;split;discriminate) M) as (e & V & W).
          exists e. cbn [vtrain] in V |- *. rewrite E,V. split;[reflexivity|].
          cbn [gapAdj length] in W.
          replace (q+S (S (length gs))-1) with (q+S (length gs)-0) by lia. exact W.
Qed.
Definition feeRange P (y:N) := (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z.
Definition botOKG P (f:gfront) (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G /\ gapsOKG f 1
 | Some y,None => snd f=3 /\ fst f<>FV /\ G=sixGap P /\ feeRange P y
 | None,Some g => f=(FE,3) /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | Some y,Some g => f=(FE,3) /\ G=sixGap P /\ pairOK P y g
 end.
Definition botG (f:gfront) (v:lin3e257_budget.fields) : gfront :=
 let '(_,_,a,b):=v in
 match a,b with
 | None,None => gapsG f 1
 | Some y,None => (match fst f with F1=>FE | _=>FV end,rN y)
 | _,_ => (F1,3)
 end.
End lin3i42_link.

Module lin3e767_stock.
Import lin3e9_unit lin3e41_tow lin3e530_ledger lin3e567_order lin3e570_row lin3e573_order lin3e594_pass lin3e664_prefix lin3e665_align.
Local Opaque AP.
Lemma all_steps d r u :
 viable d r -> durable d r u -> (rowPrice d r u<=AP (dP d))%Z ->
 paidSteps d r u (S (u/2)).
Proof.
 intros (D & Sz & Cap & Lo) Long B i H.
 assert (U:u/2<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (mark_order d r 0 0 u i D Cap (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
 pose proof (mark_order d r u i u (u/2) D Cap ltac:(lia) U (le_n _) ltac:(lia)) as C.
 change (valueAt d r u i<=rowPrice d r u)%Z in C.
 assert (Q:valueAt d r 0 0=r).
 { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
 rewrite Q in A. pose proof (proj1 (proj2 (proj2 (proj2 D)))).
 split;[lia|apply Long;lia].
Qed.
End lin3e767_stock.

Module lin3e767_cross.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_asc lin3e35_kap lin3e38_sz lin3e40_cross lin3e41_tow lin3e525_tick lin3e570_row lin3e573_order
 lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e665_align lin3e767_stock lin3e732_parent.
Local Opaque KR AP rowIn.
Definition labels d r u s n :=
 Z.of_N (6+3*s+n)::List.map (fun i=>KR (dP d)+6-3*valueAt d r u i)%Z (seq 0 (u/2)).
Definition contactData P x G a b :=
 (a<=2*LpN (S P))%N /\ (6<=G)%N /\
 (Z.of_N (bOf (S P) a)+(6*Z.of_N (LpN P)-4-Z.of_N G)=KR P-4*x)%Z /\
 (3*Z.of_N a+Z.of_N b=KR P-3*x)%Z.
Lemma ample P : RegSz P -> (4096<=sixGap P)%N.
Proof.
 intros [H _]. unfold sixGap. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_lin P). lia.
Qed.
Theorem to_slot d r u z s n Y :
 let P:=dP d in let h:=u/2 in let G:=(sixGap P-ue (dcl d))%N in
 viable d r -> durable d r u -> (rowPrice d r u<=AP P)%Z ->
 present d r u z -> (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs a b,Crosses P s n Y (passGaps d r u h++[sixGap P]) Bs a b G /\
 List.map Z.of_N (rev Bs)=labels d r u s n /\ contactData P (rowPrice d r u) G a b.
Proof.
 intros P h G V Long Price Pres S0 E.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz. fold P in Sz.
 assert (H:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (proj1 (clock_keep d r u z [] Pres)) as Old.
 pose proof (ample P Sz) as Min.
 pose proof (proj1 (lin3e670_gap.cross_extra d r u h _ D Old H (all_steps _ _ _ V Long Price) Min)) as Cross.
 rewrite <-E in Cross.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (K:1<=P) by (pose proof (proj1 Sz);lia).
 destruct (crossU_last _ P _ _ s n Y Ok Step ltac:(lia) K S0 Cross)
   as (Bs & a & b & HX & Ha & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite E in ERe,EU,EBl.
 destruct (solid_record _ _ _ _ D Old H) as [L T]. fold P h in L,T.
 rewrite L in ERe,EU. rewrite T,map_map,<- (KR_KU P K) in EBl.
 exists Bs,a,b. split;[exact HX|]. split;[exact EBl|].
 split;[exact Ha|]. split;[unfold G;lia|]. split;[|exact EU].
 change (Z.of_N G-Z.of_N (bOf (S P) a)=gz (sixGap P)+4*rowPrice d r u-KR P)%Z in ERe.
 unfold gz,sixGap in ERe. rewrite lin3e0_fastphi.LpF_eq in ERe. lia.
Qed.
End lin3e767_cross.

Module lin3e766_view.
Import List lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3r_rules lin3e20_zone lin3e257_budget lin3e565_seed lin3e647_price lin3e565_tail
 lin3e729_quiet lin3e729_caller lin3e729_row lin3e766_roll.
Local Opaque returnedRuns rowIn.
Lemma odd_fields d r v u j G :
 v mod 2=1 -> v<=u<=v+3 ->
 clearA u (advanceFields d r v (u-v) (j,G,None,None)).
Proof.
 intros A L B.
 pose proof (Nat.div_mod v 2 ltac:(lia)). pose proof (Nat.div_mod u 2 ltac:(lia)).
 assert (E:u-v=0 \/ u-v=2) by lia.
 destruct E as [->| ->];cbn [advanceFields localNext];eexists; eexists; eexists; reflexivity.
Qed.
Lemma odd_base d r u : 9<=u -> clearA u (returnFields d r u).
Proof.
 intros L. unfold returnFields. apply odd_fields;[unfold thirdDate;rewrite Nat.add_mod by lia;replace (4*thirdLength u) with (2*thirdLength u*2) by lia;rewrite Nat.mod_mul by lia;reflexivity|exact (lin3e565_tail.third_tail _ L)].
Qed.
Definition retryRow d r u m T :=
 returnedRuns d r u m (returnFields d r u) T.
Theorem retry_row A d r i u m R z c w :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 9<=u -> priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> returnedRow d r u z w ->
 exists dst,c -[tm]->* dst /\
 A (retryRow d r u m (runsZ (Pnx (dP d)) w R)) m [] dst.
Proof.
 intros Flex Walk U Stop Ready Pay Start (Pres & View & Tail).
 pose proof (roll_retry A d r i u m z R c Flex Walk Stop Ready Pay Start Pres
   ltac:(rewrite View;exact (odd_base d r u U))) as Run.
 rewrite View,Tail in Run. exact Run.
Qed.
End lin3e766_view.

Module lin3h101_row.
Definition tokenGap (P:nat) (G:N) : Prop := exists z:Z, lin3e724_tok.richToken P z /\ G=Z.to_N z.
End lin3h101_row.

Module lin3h99_word.
Import lin3e39_sz lin3e257_budget lin3e722_place lin3e723_intro lin3f27_link lin3h97_link.
Definition botGuardW P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,Some g => fr=FE /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | _,_ => botGuardS P fr v
 end.
End lin3h99_word.

Module lin3i20_kinds.
Import lin3e20_zone lin3e105_skel lin3e257_measured lin3e714_train lin3e715_saved lin3e720_land lin3e724_tok lin3e551_gap lin3e668_law lin3e257_forget
 lin3e504_hist lin3e549_second lin3e259_index.
Lemma rich_tagged P v : richToken P v -> lin3e715_saved.taggedGap (Pnx P) (Z.to_N v).
Proof.
 intros ((A & B) & M).
 assert (V:(0<=v)%Z) by lia.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by exact V. lia.
 - assert (E:(Z.to_N v mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. rewrite Z2N.id by exact V. exact M. }
   unfold lin3e105_skel.rN. rewrite E. reflexivity.
Qed.
Lemma slots_zero k C : 12<=C -> C mod 4=0 ->
 let u:=S (finalCall C) in let v:=launch u in
 slots k C=(markerAt 2 v,Z.to_N (normalGap k u),None,None).
Proof.
 intros L M u v. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v.
 change (atR (lowD k 3) 0 (lin3e504_hist.due k v,(markerAt 2 v,Z.to_N (normalGap k u),None,None)))
  with (lin3e504_hist.due k v,(markerAt 2 v,Z.to_N (normalGap k u),@None N,@None N)).
 reflexivity.
Qed.
End lin3i20_kinds.

Module lin3e725_visits.
(* The visits of a row (d,r) at the dates u .. u+t, the first one with m saved gaps.  The date facts (canKeep) hold at every date, and a marker is
   visible at the last one.
   seen_from : then a marker is visible at every date.
   visits_from : if moreover the gaps of the first visit fit, those of every visit do, and from the second visit on at least two gaps are passed.
   first_turn : at the first visit a gap is passed, or none is and the toll is paid there.
*)
Import lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e716_iter lin3e725_tag.
Local Opaque valueAt wideMarker.
Lemma first_turn d r u m : canKeep d r u m ->
 let h:=wideMarker d r u in h<m \/ (h=m /\ (tollL (dP d)<=valueAt d r u h)%Z).
Proof.
 intros (_ & Fit & _). cbv zeta. unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
 destruct Fit as [X|[X Y]];[left;exact X|]. destruct (Nat.lt_ge_cases (wideMarker d r u) m) as [Lt|Ge];[left;exact Lt|right].
 split;[lia|exact Y].
Qed.
Section Visits.
Variables (d:ldat) (r:Z) (i u m t:nat).
Hypothesis V : lin3e664_prefix.viable d r.
Hypothesis L : dlam d=lin3e39_inst.lamT i.
Hypothesis Keep : forall a,canKeep d r (u+a) (savedCount d r u m a).
Hypothesis Last : 0<wideMarker d r (u+t).
Lemma seen_from a : a<=t -> 0<wideMarker d r (u+a).
Proof.
 intro Le. pose proof V as (D & _ & Cap & _).
 pose proof (proj2 (lin3e663_drift.drift d r (u+a) i (t-a) D Cap L (proj1 (proj2 (proj2 (Keep a)))))) as I.
 replace (u+a+(t-a)) with (u+t) in I by lia. lia.
Qed.
Hypothesis Tags : forall v,pricesFit d r (S v) (wideMarker d r v).
Hypothesis T0 : pricesFit d r u m.
Theorem visits_from a : a<=t -> let h:=wideMarker d r (u+a) in let z:=savedCount d r u m a in
 0<h /\ canKeep d r (u+a) z /\ pricesFit d r (u+a) z /\ (a=0 \/ h+2<=z).
Proof.
 pose proof V as (D & _ & Cap & _). intro A. cbv zeta. pose proof (seen_from a A) as Z. split;[exact Z|]. split;[exact (Keep a)|].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. split;[exact T0|left;reflexivity].
 - pose proof (proj2 (lin3e663_drift.next_bar d r (u+a) i D Cap L (proj1 (proj2 (proj2 (Keep a)))))) as B.
   assert (R:2<=lin3e663_rate.retreat i).
   { destruct i as [|j];cbn [lin3e663_rate.retreat];[lia|]. pose proof (Nat.pow_nonzero 4 j ltac:(lia)). lia. }
   rewrite Nat.add_succ_r in *. split;[exact (Tags (u+a))|right;lia].
Qed.
End Visits.
End lin3e725_visits.

Module lin3w01_ties.
Import List lin3e565_tail.
Lemma len_of x m r : r<4 -> x=9+4*m+r -> thirdLength x=m.
Proof. intros R ->. unfold thirdLength. symmetry. apply (Nat.div_unique _ 4 m r);lia. Qed.
End lin3w01_ties.

Module lin3v06_grow.
(* After m visits, at most m/2 markers have been saved. *)
Import lin3e41_tow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Transparent lin3f27_link.rowGrow lin3e716_iter.savedCount lin3e659_bound.wideMarker.
Lemma wide_le d r u : lin3e659_bound.wideMarker d r u<=u/2.
Proof. unfold lin3e659_bound.wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ (u/2))). Qed.
Lemma row_cap d r u m : u<=m -> rowGrow d r u m<=m/2+(m-u)*(dP d+3)+u/2+3*dP d+10.
Proof.
 intro H. unfold lin3f27_link.rowGrow.
 assert (S:lin3e716_iter.savedCount d r u (u/2) (m-u)<=m/2).
 { unfold lin3e716_iter.savedCount. destruct (m-u) as [|a] eqn:E.
   - apply Nat.Div0.div_le_mono. exact H.
   - refine (Nat.le_trans _ _ _ (wide_le d r (u+a)) _). apply Nat.Div0.div_le_mono. lia. }
 revert S. generalize (lin3e716_iter.savedCount d r u (u/2) (m-u)),((m-u)*(dP d+3)),(m/2),(u/2). intros. lia.
Qed.
Lemma pow_lin z : 1024*(z+1)<=4^(5+z).
Proof.
 induction z as [|z IH];[apply Nat.eq_le_incl;reflexivity|].
 replace (5+S z) with (S (5+z)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.

(* The root can have 4a+8 = u. Above it 4a+9 <= u.
   Either a visit has already been added to v or the proof reserves
   e for it. Even allowing both, m*(P+7) suffices. *)
Lemma charge u v m P a e : u<=v -> v<=S m -> 4*a+8<=u -> e<=P+3+m ->
 v/2+(v-u)*(P+3)+u/2+3*P+10+e+a*(4*P+8+7)<=m*(P+7).
Proof.
 intros U V A E.
 pose proof (Nat.Div0.mul_div_le u 2). pose proof (Nat.Div0.mul_div_le v 2).
 pose proof (Nat.mul_le_mono_r _ _ P A).
 pose proof (Nat.mul_le_mono_r _ _ P V).
 pose proof (f_equal (fun t=>t*P) (Nat.sub_add u v U)) as F. cbv beta in F.
 rewrite Nat.mul_add_distr_r in F. rewrite !Nat.mul_add_distr_l.
 rewrite Nat.mul_add_distr_r in H1. rewrite Nat.mul_succ_l in H2.
 rewrite <-Nat.mul_assoc in H1. replace (a*(4*P)) with (4*(a*P)) by ring. lia.
Qed.

Lemma charged d r u v m a : u<=v<=S m -> 4*a+8<=u ->
 rowGrow d r u v+a*(lin3e20_zone.Pnx (dP d)+7)<=m*(dP d+7).
Proof.
 intros [U V] A. pose proof (charge u v m (dP d) a 0 U V A (Nat.le_0_l _)) as G.
 rewrite Nat.add_0_r in G. refine (Nat.le_trans _ _ _ _ G).
 apply Nat.add_le_mono_r. exact (row_cap d r u v U).
Qed.
End lin3v06_grow.

Module lin3i44_tape.
Import lin3b2_rle lin3i42_link lin3i03_meter.
Definition atGM (M:Z) n mg P (f:gfront) q (R:list run) (c:Q*tape) : Prop :=
 metAt M n (stateG mg P f q) (den R) c.
End lin3i44_tape.
