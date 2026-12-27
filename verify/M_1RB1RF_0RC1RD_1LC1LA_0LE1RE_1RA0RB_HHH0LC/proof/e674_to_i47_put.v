(* 7 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import e103_to_xv8_ftr e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e185_to_e650_third e221_to_e613_wide
 e224_to_e483_uniform e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e27_to_xv8_fall e318_to_e675_turn
 e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e491_to_e706_join e499_to_e512_hit e522_to_e566_weight
 e544_to_h24_row e547_to_h17_limit e549_to_i12_two e558_to_h89_step e565_to_exv_law e570_to_e617_path e629_to_e636_short e630_to_e674_lift
 e678_to_e716_rear.
From L3 Require lin3e695_turn.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e674_root.
Import lin3e223_place lin3e255_tick lin3e514_deficit lin3e525_tick lin3e540_touch lin3e546_gate lin3e549_bounds lin3e551_call lin3e551_path
 lin3e551_read lin3e555_age lin3e556_head lin3e558_root lin3e578_head lin3e583_call lin3e595_mass lin3e672_lean lin3e673_carry lin3e625_root
 lin3e614_lift.
Theorem walk_root ka u z Rt Tail w :
 6<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 walks (upstairs ka) (ageBase ka u) (List.tl z) Rt w Tail ->
 exists v,walks (upperP ka) (atDate ka (callDate u)) z Rt v Tail /\ List.tl v=w /\ resumeAt ka (S u) v.
Proof.
 intros K0 T L V. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite <-(regular_amount _ _ _ K T L) in V.
 pose proof (proj1 T) as R.
 pose proof R as (rs & G & a0 & f & t & Y & _). subst z.
 rewrite visible_row in A. destruct a0 as [g|],f as [gf|];try contradiction.
 destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite (root_out ka (callDate u) i h k (length rs)) in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 pose proof (parent_walk (root ka i h k) (atDate ka (callDate u)) rs _ g gf t Rt w Tail
   (conj (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs)))))
    (conj (conj eq_refl B) (conj (proj1 (prior_pay _ _ _ _ Pay)) (proj1 (proj2 (prior_pay _ _ _ _ Pay)))))) ltac:(
 change (walks (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) t Rt w Tail);
 rewrite H;exact V)) as Mark.
 eexists. split;[exact Mark|]. split;[reflexivity|].
 exact (call_rest ka u rs _ g gf t w K0 T L).
Qed.
End lin3e674_root.

Module lin3e674_clock.
Import lin3r_rules lin3e634_expose lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_lift
 lin3e617_path lin3e636_base lin3e623_detail lin3e636_ports lin3e674_root lin3e674_lift lin3e672_lean lin3e673_free lin3e626_clock lin3e629_resume.
Theorem walk_call n Fb R ds C g j t c x v Tail :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 walks C (g j) t R v Tail ->
 exists last,c -[tm]->+ last /\ lin3e617_lift.pending n Fb Tail ds C g (S j) v last.
Proof.
 intros k K X L (s & B & T & H) D U.
 destruct (walking_lift _ _ _ _ _ _ _ _ T R v Tail D U)
   as (h & w & A & (q & a & Eq & Path & Step) & Y).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite Eq in Call. rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 destruct (walk_root _ _ _ _ _ _ K Call J Step) as (b & V & Z0 & Rest).
 pose proof (proj2 (ceiling_count n _ K J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (flat_prefix n Fb R (callDate (clockAt ds j)) (4*q) 0 s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H) as (dst & Path0 & S0).
 rewrite W in S0. rewrite <-Z0 in Y.
 destruct (free_walk _ _ _ _ _ _ _ _ (earlier_room n (callDate h) (S (callDate h)) ltac:(lia) Room) S0 V)
   as (mid & Move & End).
 rewrite A in Rest.
 assert (Date:S (callDate h)=afterDate ds j) by (unfold afterDate;replace (clockAt ds (S j)-1) with h by lia;reflexivity).
 rewrite Date in End.
 destruct (lin3e629_resume.resume_root n Fb Tail ds C g j v x b mid K X L Rest Y End)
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
    (Nat.le_trans _ _ _ (earlier_clock _ _ _ F) L) H (paid_prefix D _ m F B) W).
Qed.
End lin3e674_clock.

Module lin3e675_iterate.
Import List lin3e41_tow lin3e39_inst lin3e664_prefix lin3e665_align lin3e663_drift.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e584_row.profile lin3e570_row.rowFund lin3e578_head.rootCall
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due
 lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP.
Lemma permit_later d r u i :
 viable d r -> dlam d=lamT i -> forced d r u -> durable d r u ->
 forall v,u<=v -> permit d r v.
Proof.
 intros V L F Long v U j J.
 pose proof (proj2 (drift _ _ _ _ (v-u) (proj1 V) (proj1 (proj2 (proj2 V))) L F)) as T.
 replace (u+(v-u)) with v in T by lia.
 pose proof (proj1 (usable d r u V)).
 exact (Long v j U ltac:(lia) (proj2 (proj2 (usable d r v V)) _ J)).
Qed.
End lin3e675_iterate.

Module lin3e675_zero.
Import List lin3e41_tow lin3e39_inst lin3e664_prefix lin3e664_head lin3e665_align lin3e659_bound lin3e318_three lin3e663_rate lin3e663_drift
 lin3e672_budget lin3e675_turn.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e584_row.profile lin3e570_row.rowFund lin3e578_head.rootCall
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due
 lin3e661_place.installed wideMarker lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP lin3e672_lean.afterLean lin3e672_lean.behindLean
 lin3e672_lean.walks canTurn.
Lemma free_zero d r u i :
 viable d r -> dlam d=lamT i -> rapid d -> forced d r u ->
 wideMarker d r u=0 -> pays d r (S u).
Proof.
 intros V L A F E. destruct V as (D & Reg & B & _).
 pose proof (proj2 (next_bar _ _ _ _ D B L F)) as J.
 assert (Z0:wideMarker d r (S u)=0) by lia.
 unfold forced in F. rewrite E in F. unfold pays. rewrite Z0.
 rewrite (aged_mark d r u 0 D ltac:(lia)).
 pose proof (two_landings _ Reg). destruct A as (G & K & _). nia.
Qed.
Definition fitsRow d r u a :=
 let h:=wideMarker d r u in h<a \/ (h<=a /\ pays d r u).
Lemma next_fits d r u i :
 viable d r -> dlam d=lamT i -> rapid d -> forced d r u ->
 fitsRow d r (S u) (wideMarker d r u).
Proof.
 intros V L A F.
 pose proof (proj2 (next_bar _ _ _ _ (proj1 V) (proj1 (proj2 (proj2 V))) L F)) as J.
 assert (Pos:0<retreat i).
 { destruct i as [|i];[exact (Nat.lt_0_succ _)|].
   change (0<73*4^i). apply Nat.mul_pos_pos;[lia|pose proof (Nat.pow_nonzero 4 i ltac:(lia));lia]. }
 unfold fitsRow. destruct (Nat.eq_dec (wideMarker d r u) 0).
 - right. split;[lia|exact (free_zero _ _ _ _ V L A F e)].
 - left. lia.
Qed.
Definition turnWindow d r i u m :=
 forall v,u<=v<m ->
 (v=u \/ (v-u-1)*retreat i<wideMarker d r u) -> canTurn d r v.
Local Transparent canTurn.
Theorem all_turns d r i u m :
 viable d r -> dlam d=lamT i -> rapid d -> turnWindow d r i u m ->
 forall v,u<=v<m -> canTurn d r v.
Proof.
 intros V L A Test v J.
 pose proof (turn_forces _ _ _ A (Test u ltac:(lia) (or_introl eq_refl))) as F.
 destruct (Nat.eq_dec v u) as [E|N];[exact (Test _ J (or_introl E))|].
 set (t:=v-u-1). destruct (lt_dec (t*retreat i) (wideMarker d r u)) as [B|B].
 - exact (Test _ J (or_intror B)).
 - destruct (drift _ _ _ _ t (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [X Y].
   replace v with (S (u+t)) by (unfold t;lia). left.
   exact (free_zero _ _ _ _ V L A X ltac:(lia)).
Qed.
End lin3e675_zero.

Module lin3e716_turn.
Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e227_upper lin3e318_three lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e659_bound
 lin3e661_place lin3e663_drift lin3e664_solid lin3e664_prefix lin3e664_head lin3e672_lean lin3e672_return lin3e675_drop lin3e675_zero lin3e695_drop
 lin3e695_turn lin3e716_rear lin3e9_inv lin3e103_asc.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale tollL.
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
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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

Module lin3i47_put.
Import lin3e659_bound lin3e716_rear lin3e716_iter.
Local Opaque lin3e573_order.valueAt wideMarker lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Lemma put_rear d r u0 m0 q B :
 u0<=q ->
 lin3e716_rear.putRear d r (S q) (wideMarker d r q) (rearAfter d r u0 m0 (S (q-u0)) B)=
   rearAfter d r u0 m0 (S (S q)-u0) B /\
 savedCount d r u0 m0 (S (S q)-u0)=wideMarker d r (S q).
Proof.
 intro H. replace (S (S q)-u0) with (S (S (q-u0))) by lia. split.
 - transitivity (lin3e716_rear.putRear d r (u0+S (q-u0)) (savedCount d r u0 m0 (S (q-u0)))
     (rearAfter d r u0 m0 (S (q-u0)) B));[|reflexivity].
   unfold savedCount. replace (u0+S (q-u0)) with (S q) by lia. replace (u0+(q-u0)) with q by lia. reflexivity.
 - unfold savedCount. replace (u0+S (q-u0)) with (S q) by lia. reflexivity.
Qed.
End lin3i47_put.
