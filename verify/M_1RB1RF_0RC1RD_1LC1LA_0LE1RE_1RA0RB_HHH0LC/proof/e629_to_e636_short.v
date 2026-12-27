(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e239_to_e506_start e246_to_h10_exit
 e246_to_i25_sizes e252_to_e391_range e343_to_e695_law e38_to_e579_speed e394_to_e633_odd e39_to_w08_pow e426_to_f44_endv e437_to_e566_core
 e491_to_e706_join e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e549_to_i12_two e558_to_h89_step e570_to_e617_path e583_to_e619_place
 e585_to_e684_depth e74_to_e196_spill.
From L3 Require lin3e633_law.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e629_hit.
Import lin3e626_law lin3e221_loop lin3e279_rows lin3e529_join lin3e540_touch lin3e546_gate lin3e549_bounds lin3e582_path lin3e617_path lin3e91_chain
 lin3e628_ratio lin3r_rules lin3e20_asc lin3e223_place lin3e626_kind lin3e626_leaf lin3e620_light lin3e623_stop lin3e615_cross lin3e582_step
 lin3e20_zone lin3e41_tow lin3e42_fast lin3e521_scale lin3e233_train lin3e366_train lin3e619_top lin3e628_law lin3b2_rle lin3e93_sweep.
Local Opaque child_size atDate clockAt lin3e525_bridge.freeAt newRows lin3e578_head.rootCall.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma same_child C ds h :
 dvHeight C h=sizeD (child_size ds) (dbHeight C h-2) ->
 child_size ds=S (Pnx C).
Proof. unfold dvHeight,sizeD,z3. lia. Qed.
Definition digitAt k Q e z rho :=
 let r:=atDate k Q in
 exists d ds row ss,dP d=upperP k /\ shortPath d ds row ss r /\
 z=newRows (d::ds) (row::ss) r e /\ rho=bres (leafReading (d::ds) (row::ss) r).
Theorem direct_request n D C g j w s p h c R :
 let k:=level n in let q:=S (Pnx C) in let Q:=callDate (clockAt D (S j)-1) in
 6<=k -> rootLimit k Q -> RegA C ->
 stableSize s p q -> suffix s p=den R 0inf ->
 waitingAt n (Fb1R (S n)) R D C g j (dbHeight C h) (dvHeight C h) w c -> w<>[] ->
 exists rho z dst,digitAt k Q (dbHeight C h) z rho /\
 c -[tm]->+ dst /\ restoredAt n D C g j w s p q rho z dst.
Proof.
 intros k q Q K B A Size E (v & z & Free & Call & T & J) N.
 destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & L & Short & _ & Eq & F & U).
 pose proof (same_child _ _ _ F) as Z0.
 pose proof (short_light _ _ _ _ _ _ A Z0 Short) as Light.
 rewrite Eq in Free. pose proof Short as S0. rewrite relay_date in S0.
 destruct (path_stop _ _ _ _ _ _ _ _ _ L S0 Free) as (mid & Run & u & x & Carry & End).
 rewrite <-relay_date in End.
 rewrite U in T,J.
 set (r:=atDate k Q) in *.
 set (rho:=bres (leafReading (d::ds) (row::ss) r)).
 exists rho,z,mid. split.
 - exists d,ds,row,ss. exact (conj L (conj Short (conj U eq_refl))).
 - split;[exact Run|]. rewrite U. unfold rho,q. unfold q in Size. rewrite <-Z0 in Size |- *.
   destruct s.
   1:{ unfold stableSize in Size. exact (False_rect _ (proj1 Size)). }
   all: refine (wide_contact_law n D C g j w _ p (dbHeight C h) 0 d ds row ss u x mid v
      (dvHeight C h) K B Call T J N Short Light Carry _);
     exact (conj Size (ex_intro _ R (conj E End))).
Qed.
End Far.
End lin3e629_hit.

Module lin3e629_loop.
Import lin3e529_join lin3e582_flow lin3e615_cross lin3e41_tow lin3e281_clear.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt.
Lemma response_exists C y e t f w :
 routeAt C y true e t false f w -> w<>[].
Proof.
 intro T. destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & _ & _ & _ & _ & _ & ->).
 unfold newRows. cbn [zoneT cleared]. discriminate.
Qed.
End lin3e629_loop.

Module lin3e629_move.
Import lin3e221_loop lin3e540_touch lin3e549_bounds lin3e617_path lin3e626_clock lin3e91_chain lin3e628_ratio lin3r_rules lin3e626_kind lin3e626_leaf
 lin3e615_edit lin3e20_zone lin3e42_fast lin3e521_scale lin3e595_calls lin3e550_first lin3e619_top lin3e617_lift lin3b2_rle lin3e629_hit
 lin3e629_resume lin3e93_sweep.
Local Opaque lin3e279_rows.child_size atDate clockAt lin3e525_bridge.freeAt lin3e529_join.newRows lin3e578_head.rootCall lin3e626_law.restoredAt
 digitAt stableSize.
Section Far. Context {ic:lin3e476_step.Far}.
Definition resumed n D C g j w s p h c :=
 let k:=level n in let q:=S (Pnx C) in let Q:=callDate (clockAt D (S j)-1) in
 exists rho z R v dst, let a:=nextKind s rho in let b:=nextSize s p q rho in
 digitAt k Q (dbHeight C h) z rho /\ rho<4 /\
 Q+5=4^(S (length D))*(j+4) /\
 suffix a b=den R 0inf /\ stableSize a b (growChild q) /\ payBand p q v /\
 c -[tm]->+ dst /\ lin3e617_lift.pending n (Fb1R (S n)) R D C g (S j) (paidRows v w) dst.
Local Transparent digitAt lin3e626_law.restoredAt.
Theorem next_visit n D C g j w s p h c R x :
 let k:=level n in let q:=S (Pnx C) in
 6<=k -> firstPrice k x -> clockAt D (S j)<=x -> RegA C ->
 stableSize s p q -> suffix s p=den R 0inf ->
 waitingAt n (Fb1R (S n)) R D C g j (dbHeight C h) (dvHeight C h) w c -> w<>[] ->
 resumed n D C g j w s p h c.
Proof.
 intros k q K X L A Size E W N.
 pose proof (regular_limit k x (callDate (clockAt D (S j)-1)) K X ltac:(unfold callDate;lia)) as B.
 destruct (direct_request _ _ _ _ _ _ _ _ _ _ _ K B A Size E W N)
   as (rho & z & mid & H & Path & Stop & Rt & v & last & Tail & Pay & Run & Free & Root & Calls).
 destruct (resume_root n (Fb1R (S n)) Rt D C g j (paidRows v w) x (paidRows v z) last
   K X L Root Calls Free) as (dst & Move & Next).
 exists rho,z,Rt,v,dst. split;[exact H|]. split.
 - destruct H as (d & ds & row & ss & _ & _ & _ & ->).
   destruct (bres_spec (leafReading (d::ds) (row::ss) (atDate k (callDate (clockAt D (S j)-1))))) as (_ & _ & I).
   exact I.
 - split.
   + unfold afterDate in Stop. rewrite <-Stop. rewrite Nat.add_succ_r. reflexivity.
   + exact (conj Tail (conj (size_closed _ _ _ _ Size) (conj Pay
       (conj (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Move)) Next)))).
Qed.
End Far.
End lin3e629_move.

Module lin3e633_clock.
Import lin3e221_loop lin3e514_deficit lin3e525_depth lin3e546_gate lin3e548_count lin3e549_bounds lin3e555_age lin3e578_head lin3e617_path
 lin3e625_resume lin3e626_clock lin3e91_chain lin3r_rules lin3e626_kind lin3e525_bridge lin3e615_edit lin3e595_calls lin3e550_first lin3e617_lift
 lin3e614_lift lin3b2_rle lin3e633_marker lin3e633_law lin3e625_root lin3e615_root lin3e629_resume.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate freeAt lin3e529_join.newRows lin3e628_ratio.stableSize resumeAt rootCall
 lin3e223_place.upperP.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma plan_head k u s p R m q z w :
 6<=k -> rootLimit k (callDate u) -> rootCall k u z ->
 farPlan k (callDate u) s p R m q z w -> List.tl w<>[] -> resumeAt k (S u) w.
Proof.
 intros K B H A N. destruct A as [d ds row ss e b C r A B0 q D T G J E|ds ss C x v r S0 E U].
 - exact (carried_head k u d ds row ss e K B H D T N).
 - exact (marker_head k u _ ds ss C x v K B H eq_refl U N).
Qed.
Theorem scheduled_return n D C g j t s p R m q z w c x :
 let k:=level n in let h:=clockAt D (S j) in let Q:=callDate (h-1) in let Fb:=Fb1R (S n) in
 6<=k -> firstPrice k x -> h<=x -> rootCall k (h-1) z ->
 farPlan k Q s p R m q z w ->
 callers D (upstairs k) (ageBase k) (List.tl w) C g (S j) t -> t<>[] ->
 freeAt n Fb R Q z c ->
 Q+5=4^(S (length D))*(j+4) /\
 internal (kindAfter m s) /\ (forall rho,m=Short rho -> rho<4) /\
 exists Rt v dst, suffix (kindAfter m s) (widthAfter m s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D C g (S j) (paidRows v t) dst.
Proof.
 intros k h Q Fb K X L H A J N F.
 pose proof (regular_limit k x Q K X ltac:(unfold Q,callDate;lia)) as B.
 pose proof (proj2 (ceiling_count n Q K B)) as Cap.
 destruct (far_contact _ _ _ _ _ _ _ _ _ _ (earlier_room n Q (S Q) ltac:(lia) Cap) A F)
   as (I & Digit & Rt & v & mid & Tail & Band & Run & Out).
 split;[rewrite <-(proj2 (family_clock D j));unfold afterDate,Q,h;lia|].
 refine (conj I (conj Digit _)).
 destruct (paid_callers _ _ _ _ _ _ _ _ v J N) as [U Y].
 destruct (resume_paid _ _ _ v (plan_head _ _ _ _ _ _ _ _ _ K B H A U) U) as [Rest Eq].
 rewrite <-Eq in Y.
 replace (S (h-1)) with h in Rest by
   (unfold h;pose proof (caller_clock D (S j));pose proof (Nat.pow_nonzero 4 (length D) ltac:(lia));nia).
 destruct (resume_root n Fb Rt D C g j (paidRows v t) x (paidRows v w) mid K X L Rest Y Out)
   as (dst & Move & Next).
 exists Rt,v,dst. exact (conj Tail (conj Band (conj (progress_trans _ _ _ _ Run Move) Next))).
Qed.
End Far.
End lin3e633_clock.

Module lin3e634_lift.
Import Individual62 lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e566_stream lin3e570_block lin3e570_chain lin3e570_ready
 lin3e570_row lin3e583_block lin3e583_pass lin3e583_chain lin3e617_path lin3e634_pass.
Lemma marked_parent d r h z C x u t v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 marked (Pnx (dP d)) (childClock d r h) t C x u v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false 0 z false 0 s /\
   marked (dP d) (rowIn d r (thirdDate h+3)) s C x u w /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (marked_four d r (localDate (S h)) (rowGap d r h) z C x u t v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (4+2*h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & O).
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exists s,w. auto.
Qed.
Definition toMarker P f j h z Q x u w :=
 exists q s,j+q=h /\ routeActions P f j q false 0 z false 0 s /\
   marked P (f h) s Q x u w.
Theorem marker_lift ds P f z C g j t :
 callers ds P f z C g j t -> forall Q x u v,
 due ds (S j) -> marked C (g j) t Q x u v ->
 exists h w,S h=clockAt ds (S j) /\
  toMarker P f (clockAt ds j) h z Q x u w /\
  callers ds P f w C g (S j) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros Q x u v D U.
 - exists j,v. split;[reflexivity|]. split;[|constructor].
   exists 0,t. split;[apply Nat.add_0_r|]. split;[repeat split|exact U].
 - destruct D as [L B].
   destruct (IH Q x u v B U) as (h & y & E & (q & s & Eq & Run & Step) & Y).
   rewrite <-E in L. subst h.
   destruct (route_chain d r (clockAt xs j) q z w false 0 false 0 s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (a & First & Slots).
   destruct (marked_parent _ _ _ _ _ _ _ _ _ R L Slots Step) as (b & c & V & W & T).
   exists (thirdDate (clockAt xs j+q)+3),c.
   split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|].
   split.
   + exists (4*q+3),b. split;[cbn [clockAt];unfold thirdDate;lia|]. split;[|exact W].
     refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
     replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
     exact V.
   + apply (oneCaller _ _ _ _ y _ _ _ _ R);[rewrite <-E;exact T|exact Y].
Qed.
End lin3e634_lift.

Module lin3e634_root.
Import Individual62 lin3e223_place lin3e255_tick lin3e514_deficit lin3e525_tick lin3e540_touch lin3e546_gate lin3e549_bounds lin3e551_call
 lin3e551_path lin3e551_read lin3e555_age lin3e556_head lin3e558_root lin3e578_head lin3e583_call lin3e595_mass lin3e634_pass lin3e42_fast.
Theorem marker_root ka u z C a y w :
 6<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 marked (upstairs ka) (ageBase ka u) (List.tl z) C a y w ->
 exists v,marked (upperP ka) (atDate ka (callDate u)) z C a y v /\ List.tl v=w.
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
 rewrite <-H in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 destruct (marker_transfer (root ka i h k) (atDate ka (callDate u)) rs _ g gf C a y t w (regA_PL ka 1 ltac:(lia))
   (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs))))) eq_refl B
   (proj1 (prior_pay _ _ _ _ Pay)) (proj1 (proj2 (prior_pay _ _ _ _ Pay))) ltac:(
 change (marked (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) t C a y w);
 rewrite H;exact V)) as (v & m & Mark & _ & _ & Id & _).
 exists v. exact (conj Mark Id).
Qed.
End lin3e634_root.

Module lin3e634_expose.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e525_bridge lin3e525_relay lin3e540_touch lin3e583_pass lin3e614_run lin3e525_depth
 lin3e548_count lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_lift lin3e617_path lin3e634_pass lin3e634_lift lin3e634_root lin3e555_age
 lin3e514_deficit lin3e578_head.
Lemma flat_prefix n Fb R Q q p z s c :
 roomAt n (Q+q) ->
 routeActions (upperP (level n)) (atDate (level n)) Q q false p z false p s ->
 freeAt n Fb R Q z c ->
 exists dst,c -[tm]->* dst /\ freeAt n Fb R (Q+q) s dst.
Proof.
 intros B T H. destruct q as [|q].
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) H).
 - destruct (run_flat _ _ _ _ _ _ _ _ _ _ _ B T H) as (dst & P & F).
   exists dst. exact (conj (progress_evstep _ _ _ P) F).
Qed.
Theorem expose_marker n Fb R ds C g j t c x P y u v :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 marked C (g j) t P y u v ->
 let h:=clockAt ds (S j)-1 in let Q:=callDate h in
 exists dst z w,c -[tm]->* dst /\ freeAt n Fb R Q z dst /\ rootCall k h z /\
 marked (upperP k) (atDate k Q) z P y u w /\
 callers ds (upstairs k) (ageBase k) (List.tl w) C g (S j) v.
Proof.
 intros k K X L (s & B & T & H) D U.
 destruct (marker_lift _ _ _ _ _ _ _ _ T P y u v D U)
   as (h & w & A & (q & a & Eq & Path & Step) & Y).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite Eq in Call. rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 destruct (marker_root _ _ _ _ _ _ _ K Call J Step) as (b & V & Z0).
 pose proof (proj2 (ceiling_count n _ K J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (flat_prefix n Fb R (callDate (clockAt ds j)) (4*q) 0 s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H) as (dst & Path0 & S0).
 cbv zeta. exists dst,z,b. split;[exact Path0|].
 replace (clockAt ds (S j)-1) with h by lia.
 rewrite Z0. rewrite W in S0. exact (conj S0 (conj Call (conj V Y))).
Qed.
End lin3e634_expose.

Module lin3e634_loop.
Import lin3e221_loop lin3e617_path lin3e91_chain lin3r_rules lin3e626_kind lin3e615_edit lin3e20_zone lin3e550_first lin3e617_lift lin3b2_rle
 lin3e631_shape lin3e633_law lin3e633_edit lin3e633_clock lin3e634_pass lin3e634_expose.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize
 lin3e578_head.rootCall paidRows evenReady.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem occupied_pending n D C g j t w s p R P y u c x :
 let k:=level n in let Fb:=Fb1R (S n) in let q:=PEof P in
 6<=k -> firstPrice k x -> clockAt D (S j)<=x -> due D (S j) ->
 evenReady s p q -> suffix s p=den R 0inf ->
 lin3e617_lift.pending n Fb R D C g j t c ->
 marked C (g j) t P y u w ->
 exists Rt v dst,suffix (evenKind s) (evenWidth s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D C g (S j) (paidRows v w) dst.
Proof.
 intros k Fb q K X L B G E H T.
 assert (N:w<>[]) by (destruct T as (ds & ss & _ & _ & ->);apply refill_nonempty).
 destruct (expose_marker _ _ _ _ _ _ _ _ _ _ _ _ _ _ K X L H B T)
   as (mid & z & a & Path & F & Call & (ds & ss & U & -> & ->) & J).
 destruct (scheduled_return n D C g j w s p R Occupied q _ _ mid x K X L Call
    (by_marker _ _ _ _ _ ds ss P y u G E U) J N F)
   as (_ & _ & _ & Rt & v & dst & Tail & Band & Run & End).
 exists Rt,v,dst. exact (conj Tail (conj Band (conj (evstep_progress_trans _ _ _ _ Path Run) End))).
Qed.
End Far.
End lin3e634_loop.

Module lin3e636_short.
Import lin3e221_loop lin3e279_rows lin3e529_join lin3e540_touch lin3e549_bounds lin3e582_flow lin3e582_path lin3e617_path lin3e626_close lin3e91_chain
 lin3e628_ratio lin3r_rules lin3e223_place lin3e626_kind lin3e615_cross lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3e550_first
 lin3e619_top lin3e617_lift lin3b2_rle lin3e521_scale lin3e633_law lin3e633_clock lin3e629_hit lin3e629_loop lin3e633_odd.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate newRows stableSize paidRows lin3e631_shape.evenReady clockAt digitAt atDate
 lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e570_lift.emptySlots.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma plan_internal k Q s p R d ds row ss C h :
 let r:=atDate k Q in let A:=d::ds in let B:=row::ss in let e:=dbHeight C h in
 let q:=S (Pnx C) in
 dP d=upperP k -> shortPath d ds row ss r -> RegA C -> child_size A=q ->
 stableSize s p q -> suffix s p=den R 0inf ->
 exists rho,farPlan k Q s p R (Short rho) q (zoneT A B []) (newRows A B r e).
Proof.
 intros r A B e q D T G J H E.
 exists (contactDigit s 0 A B r).
 assert (U:shortInput s p (child_size A) e 0 R /\ contactScale s (child_size A) e=q).
 { rewrite J. destruct s;[destruct H as [Y _];contradiction| | |];
   exact (conj (conj H E) eq_refl). }
 rewrite <-(proj2 U). exact (by_short k Q s p R d ds row ss e 0 C D T G J (proj1 U)).
Qed.
Theorem inner_request n D P g j t w s p R C h c x :
 let k:=level n in let Fb:=Fb1R (S n) in let q:=S (Pnx C) in
 6<=k -> firstPrice k x -> clockAt D (S j)<=x -> due D (S j) ->
 RegA C -> stableSize s p q -> suffix s p=den R 0inf ->
 lin3e617_lift.pending n Fb R D P g j t c ->
 routeAt P (g j) true (dbHeight C h) t false (dvHeight C h) w ->
 exists rho Rt v dst,rho<4 /\ suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D P g (S j) (paidRows v w) dst.
Proof.
 intros k Fb q K X L B G Size E H T.
 pose proof (response_exists _ _ _ _ _ _ T) as N.
 destruct (expose_request _ _ _ _ _ _ _ _ _ _ _ _ _ K X L H B T)
   as (mid & Path & z & a & F & Call & Step & U).
 destruct (open_plan _ _ _ _ _ _ Step) as (d & ds & row & ss & J & A & _ & -> & Y & ->).
 destruct (plan_internal k (callDate (clockAt D (S j)-1)) s p R d ds row ss C h
   J A G (same_child _ _ _ Y) Size E) as (rho & V).
 destruct (scheduled_return n D P g j w s p R (Short rho) q _ _ mid x K X L Call V U N F)
   as (_ & _ & Digit & Rt & v & dst & Tail & Band & Run & End).
 exists rho,Rt,v,dst. exact (conj (Digit rho eq_refl) (conj Tail (conj Band
    (conj (evstep_progress_trans _ _ _ _ Path Run) End)))).
Qed.
End Far.
End lin3e636_short.
