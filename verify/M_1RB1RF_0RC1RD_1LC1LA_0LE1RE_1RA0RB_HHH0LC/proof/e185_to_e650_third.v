(* 26 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi
 e106_to_e194_cut e110_to_h08_path e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e221_to_e613_wide
 e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e261_to_e355_merge e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e292_to_e624_price e305_to_e311_small e305_to_e568_ratio e343_to_e695_law
 e38_to_e579_speed e394_to_e633_odd e39_to_e523_paid e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e491_to_e706_join
 e503_to_e538_tests e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e549_to_i12_two e554_to_e596_marker e558_to_h89_step e565_to_exv_law
 e569_to_e597_land e570_to_e617_path e583_to_e619_place e585_to_e684_depth e630_to_e674_lift e74_to_e196_spill e83_to_e89_tokj e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e185_overflow.
Import lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope N_scope.
Definition oddEnd p := (1%nat::0%nat::dg (blkFast p (lin3e0_fastphi.LpF p-1)) ++ [0%nat],t1).
Lemma oddEnd_eq p : oddEnd p = endF (FO p t1).
Proof.
  unfold oddEnd. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq.
  replace (LpN p-1) with (N.of_nat (Lp p-1)) by (rewrite LpN_eq;lia).
  rewrite blkN_eq. reflexivity.
Qed.
Import String.
Local Open Scope string_scope.
End lin3e185_overflow.

Module lin3e188_resume.
Import lin3k_phi lin3b1_jump.
Local Open Scope N_scope. Local Open Scope nat_scope.
Definition fresh p := enc (phiON p (2*LpN p-2)).
Lemma fresh_ok p : fresh p = enc (phiO p (2*Lp p-2)).
Proof.
 unfold fresh. rewrite <- lin3d31_orbit.phiO_N,LpN_eq.
 replace (N.to_nat (2*N.of_nat (Lp p)-2)) with (2*Lp p-2) by lia. reflexivity.
Qed.
End lin3e188_resume.

Module lin3e194_child.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_phi lin3d25_window lin3e184_edge lin3e185_overflow lin3e188_resume.
Definition bornAt p := (2*LpN p-2)%N.
Definition newCount p := 3*(2*Lp p-2)+2.
Definition spill p l n g r := cfgR l (3+n) (enc (fst (oddEnd p))) (tc t1 *> [S0]^^g *> r).
Theorem child_countdown p l G r g :
 2<=p -> Z.of_nat G = (UoN p + Z.of_nat g)%Z ->
 cfgR l 2 (fresh p) (tc t1 *> [S0]^^G *> r) -[tm]->+
 spill p l (newCount p) g r.
Proof.
 intros P B. pose proof (Lp_ge5 p ltac:(lia)).
 assert (I:(0<bornAt p<=2*LpN p)%N) by (unfold bornAt;rewrite LpN_eq;lia).
 unfold UoN in B. fold (bornAt p) in B.
 pose proof (jump_progress (FO p t1) (bornAt p) (bornAt p) (N.of_nat G)
   l 2 r (or_intror eq_refl) (proj2 I) (proj1 I) (N.le_refl _) ltac:(lia)) as M.
 rewrite Nat2N.id,N.sub_diag in M.
 replace (N.to_nat (N.of_nat G - usedFN (FO p t1) (bornAt p) (bornAt p))) with g in M by lia.
 replace (3*N.to_nat (bornAt p)+2) with (newCount p) in M by
   (unfold newCount,bornAt;rewrite LpN_eq;lia).
 eapply progress_trans;[exact M|]. unfold spill. rewrite oddEnd_eq.
 change (fst (phiFN (FO p t1) 0)) with (phiON p 0).
 rewrite <-lin3d31_orbit.phiO_N. exact (shedO_machine p t1 l (newCount p) ([S0]^^g *> r)).
Qed.
End lin3e194_child.

Module lin3e569_rank.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition firstOver (M:Z) (f:nat->Z) m j :=
 j<=m /\ (M<f j)%Z /\ forall i,i<j -> (f i<=M)%Z.
Lemma first_over M f m :
 (M<f m)%Z -> exists! j,firstOver M f m j.
Proof.
 intro H. assert (A:exists j,firstOver M f m j).
 { assert (B:forall n,(forall i,i<=n -> (f i<=M)%Z) \/ exists j,firstOver M f n j).
   { intro n. induction n as [|n IH].
     - destruct (Z_lt_dec M (f 0)) as [L|L].
       + right. exists 0. split;[lia|]. split;[exact L|intros;lia].
       + left. intros i I. replace i with 0 by lia. lia.
     - destruct IH as [A|[j [J F]]].
       + destruct (Z_lt_dec M (f (S n))) as [L|L].
         * right. exists (S n). split;[lia|]. split;[exact L|intros;apply A;lia].
         * left. intros i I. destruct (Nat.eq_dec i (S n)) as [->|D];[lia|apply A;lia].
       + right. exists j. split;[lia|exact F]. }
   destruct (B m) as [C|D];[specialize (C m (le_n _));lia|exact D]. }
 destruct A as (j & B & J & I). exists j. split;[exact (conj B (conj J I))|].
 intros t (_ & T & D). destruct (Nat.lt_trichotomy j t) as [L|[L|L]];[specialize (D j L)| |specialize (I t L)];lia.
Qed.
End lin3e569_rank.

Module lin3e635_stream.
Import Individual62 lin3e41_tow lin3e570_row lin3e630_odd lin3e630_seed lin3e549_error lin3e570_slots lin3e42_fast lin3e572_step lin3e570_lift
 lin3e583_pass lin3e582_flow.
Local Opaque lin3e549_fee.toRow lin3e549_weight.nextCore lin3e549_fee.fromRow lin3e288_reserve.rich lin3e549_field.cycleCore.
Definition parent_age h i:=h+4*i+4.
Local Opaque lin3e39_link.scG rowIn sentAt keptAt.
End lin3e635_stream.

Module lin3e631_shape.
Import Individual62 lin3e628_ratio lin3e626_kind lin3e292_end lin3e292_choose lin3e366_train lin3e233_train lin3e20_zone.
Section Far.
Definition evenKind s :=
 match s with DeathTrain=>FrozenV | PlainB=>DeathTrain | FrozenV=>PlainB | _=>s end.
Definition evenWidth s p q := p+q+match s with DeathTrain=>3 | _=>1 end.
Definition evenReady s p q :=
 (match s with Swept _=>False | _=>True end) /\ 20<=p /\ p+6<=q<=2*p.
Definition widthBudget s p q n := stableSize s p q /\ p+6+n<=q.
End Far.
End lin3e631_shape.

Module lin3e625_root.
Import Individual62 lin3e34_tr lin3e556_head lin3e551_gap lin3e595_mass lin3e551_stamp lin3e551_read lin3e558_pass lin3e525_tick lin3e544_write
 lin3e578_head lin3e614_lift lin3e578_gap lin3e223_place lin3e540_touch lin3e544_head lin3e546_gate lin3e549_bounds lin3e615_edit lin3e617_path
 lin3e615_parent.
Lemma call_rest ka u rs G g gf t w :
 6<=ka -> rootCall ka u (lvOf (upperP ka) (rs,G,Some g,Some gf)::t) ->
 rootLimit ka (callDate u) ->
 resumeAt ka (S u)
   (lvOf (upperP ka) (afterCarry (upperP ka) (atDate ka (callDate u)) rs g)::w).
Proof.
 intros K0 T L. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite visible_row in A. destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 T) as R.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite <-H in Pay.
 split.
 - replace (launch (S u)) with (S (callDate u)) by (unfold callDate,launch;lia).
   exact (write_drop ka (callDate u) rs _ g (Some gf) t _ 0%N w K R (proj2 (budget_solid _ _ _ (M i h k)))).
 - split;[exact (carry_stock _ _ _ _ _ w Pay)|].
   apply (gap_call ka u _ _ K T). exact (sent_full _ _ _ _ _ _ _ _ K R (proj1 (proj2 (proj1 Pay)))).
Qed.
Lemma paid_callers ds P f z C g j w v :
 callers ds P f z C g j w -> w<>[] ->
 z<>[] /\ callers ds P f (paidRows v z) C g j (paidRows v w).
Proof.
 intro H. induction H as [|d r xs z t C g j w D A B IH];intro N.
 - split;[exact N|constructor].
 - destruct (IH N) as [V E]. split.
   + destruct A as ((((rs & G & a & b & s & -> & _) & _) & _) & _). discriminate.
   + exact (oneCaller _ _ _ _ _ _ _ _ _ D (paid_parent _ _ _ _ _ _ A V) E).
Qed.
End lin3e625_root.

Module lin3e633_marker.
Import lin3e540_touch lin3e546_gate lin3e549_bounds lin3e578_head lin3e34_tr lin3e223_place lin3e20_zone lin3e41_tow lin3e42_fast lin3e614_lift
 lin3e539_unwind lin3e299_loose lin3e537_drive lin3e257_budget lin3e258_forecast lin3e261_pay lin3e280_gap lin3e281_clear lin3e306_gap lin3e537_cross
 lin3e582_child lin3e582_rows lin3e625_root.
Local Opaque lin3e279_rows.child_size atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Inductive markerPlan : nat -> list ldat -> list lst -> Z -> nat -> Z -> Z -> Prop :=
| at_marker w x v : RegA (dP w) -> loneAdmission w x -> short_gap (dP w) v ->
    markerPlan (dP w) [] [] x (dP w) x v
| to_marker w ds ss r rs G g gf C x v :
   let row:lst:=(rs,G,Some g,Some gf) in
   readyRow w r rs G g gf ->
   markerPlan (Pnx (dP w)) ds ss (forecast w r (brief row)) C x v ->
   markerPlan (dP w) (w::ds) (row::ss) r C x v.
Lemma markerPlan_sound P ds ss r C x v :
 markerPlan P ds ss r C x v -> drives P ds ss r C x v.
Proof.
 intro D. induction D.
 - exact (final_drive _ _ _ H H0 H1).
 - exact (route_drive _ _ _ _ _ _ _ _ _ _ _ H IHD).
Qed.
Lemma marker_limit P ds ss r C x v :
 markerPlan P ds ss r C x v -> RegA C /\ (0<=x /\ 4*x<=4^Z.of_nat C)%Z.
Proof.
 intro T. induction T.
 - exact (conj H (proj2 (lone_range _ _ H0))).
 - exact IHT.
Qed.
Lemma marker_head k u P ds ss C x v :
 let Q:=callDate u in let r:=atDate k Q in
 let z:=zoneT ds ss [loose C v] in let w:=refill ds ss r 2 in
 6<=k -> rootLimit k Q -> rootCall k u z -> P=upperP k ->
 markerPlan P ds ss r C x v -> List.tl w<>[] ->
 resumeAt k (S u) w.
Proof.
 intros Q r z w K B H E A N. unfold w,z in *. clear w z.
 remember r as a eqn:Ar in A. revert N H. rewrite <-Ar.
 destruct A as [d a v G L F|d ds ss a rs Z0 g gf C x v row T U];intros N H.
 - exfalso;apply N;reflexivity.
 - subst a. destruct T as [(M & F & J) _].
   cbn [refill]. unfold row. unfold empty_row at 1.
   unfold coin at 1. cbn [payment brief]. rewrite <-J.
   cbn [zoneT] in H. unfold row in H. rewrite E in H |- *.
   exact (call_rest k u rs Z0 g gf _ _ K H B).
Qed.
End lin3e633_marker.

Module lin3e634_pass.
Import Individual62 lin3e583_pass lin3e20_zone lin3e230_cost lin3e274_return lin3e288_class lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick
 lin3e526_scan lin3e551_read lin3e552_scan lin3e558_quiet lin3e561_cash lin3e565_pass lin3e582_flow lin3e582_route lin3e582_tick lin3e630_odd
 lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e583_lift lin3e633_marker lin3e539_unwind lin3e299_loose.
Definition marked P r z C x v w :=
 exists ds ss,markerPlan P ds ss r C x v /\ z=zoneT ds ss [loose C v] /\ w=refill ds ss r 2.
Lemma marker_transfer d r rs x g gf C y u t v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 marked (Pnx P) (further P x g gf) t C y u v ->
 exists w m,marked P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) C y u w /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ List.tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split.
 { destruct V as (ds & ss & T & -> & ->).
   pose proof (proj2 (proj2 B)) as J0.
   exists (d::ds),((rs,sixGap P,Some g,Some gf)::ss).
   unfold P in *. rewrite J0 in L,T |- *.
   split;[exact (to_marker _ _ _ _ _ _ _ _ _ _ _ (conj B (conj (conj eq_refl F) (conj L A))) T)|].
   split;[reflexivity|]. cbn [refill]. unfold afterCarry. rewrite J0. reflexivity. }
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem marked_four d r h G z C0 y u t v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 marked (Pnx (dP d)) (sentAt d r h G) t C0 y u v ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 false 0 z false 0 s /\
   marked (dP d) (rowIn d r (h+3)) s C0 y u w /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z false 0 (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (marker_transfer d _ _ _ _ _ C0 y u t v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
End lin3e634_pass.

Module lin3e636_ports.
Import lin3e221_loop lin3e540_touch lin3e582_flow lin3e91_chain lin3e628_ratio lin3r_rules lin3e223_place lin3e626_kind lin3e525_bridge lin3e615_edit
 lin3e20_zone lin3e42_fast lin3b2_rle lin3e631_shape lin3e521_scale lin3e634_pass lin3e583_pass lin3e627_arrive lin3e635_stream.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows stableSize paidRows evenReady lin3e617_path.clockAt atDate freeAt lin3e578_head.rootCall
 lin3e570_row.rowIn marked lin3e570_lift.emptySlots.
Section Far. Context {ic:lin3e476_step.Far}.
Definition visitState := list run -> nat -> list lev -> state * (side * sym * Stream sym) -> Prop.
Definition flatVisits P g m (A:visitState) :=
 forall R j t c q a p w, j+q<=m -> 0<q -> A R j t c ->
 routeActions P g j q a p t a p w ->
 exists dst,c -[tm]->+ dst /\ A R (j+q) w dst.
Definition shortVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c w C h s p, let q:=S (Pnx C) in
 S j<=m -> RegA C -> stableSize s p q -> suffix s p=den R 0inf -> A R j t c ->
 routeAt P (g j) true (dbHeight C h) t false (dvHeight C h) w ->
 exists rho Rt v dst,rho<4 /\ suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ A Rt (S j) (paidRows v w) dst.
Definition markerVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c w C y u s p, let q:=PEof C in
 S j<=m -> evenReady s p q -> suffix s p=den R 0inf -> A R j t c ->
 marked P (g j) t C y u w ->
 exists Rt v dst,suffix (evenKind s) (evenWidth s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ A Rt (S j) (paidRows v w) dst.
Definition enterVisits n D (Q:nat->nat) P (g:nat->Z) m (A:visitState) :=
 forall R j t c, S j<=m -> A R j t c ->
 exists dst z,c -[tm]->* dst /\ freeAt n (Fb1R (S n)) R (Q j) z dst /\
 transfers D (upperP (level n)) (atDate (level n) (Q j)) z P (g j) t.
Definition visits n D Q P g m A :=
 flatVisits P g m A /\ shortVisits P g m A /\ markerVisits P g m A /\ enterVisits n D Q P g m A.
End Far.
End lin3e636_ports.

Module lin3e637_depth.
Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e635_stream lin3e572_step lin3e636_ports lin3e583_four.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e570_lift.emptySlots lin3e230_cost.thirdGap lin3e288_reserve.save initialBill
 lin3e630_seed.fourFund lin3e631_shape.widthBudget payBand.
Section Far.
Fixpoint horizon b m :=
 match b with 0=>m | S a=>parent_age 5 (horizon a m) end.
Lemma horizon_exact b m : horizon b m+3=4^b*(m+3).
Proof.
 induction b as [|b IH];[cbn;lia|].
 cbn [horizon]. unfold parent_age. rewrite Nat.pow_succ_r',<-Nat.mul_assoc,<-IH. lia.
Qed.
Local Opaque nextRow loneAdmission RegA.
End Far.
End lin3e637_depth.

Module lin3e639_limit.
Import lin3e92_crossz lin3e83_law lin3e547_unit lin3e547_bounds lin3e550_early lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_path
 lin3e626_clock lin3e635_stream lin3e637_depth.
Local Opaque pK firstPrice clockAt horizon.
Definition need D b m := clockAt D (parent_age 3 (horizon b m)).
Lemma need_exact D b m : length D=3 ->
 need D b m+131=256*(4^b*(m+3)).
Proof.
 intro L. unfold need. pose proof (caller_clock D (parent_age 3 (horizon b m))) as H.
 rewrite L in H. change (4^3) with 64 in H. unfold parent_age in *.
 rewrite <-(horizon_exact b m). lia.
Qed.
Lemma scale_level k : 1<=k -> (3*pK k=23*4^Z.of_nat k-11)%Z.
Proof.
 intro K. pose proof (uK_l k K) as Y. unfold uK in Y. rewrite pK_l. lia.
Qed.
Lemma admt_age k x j :
 6<=k -> firstPrice k x ->
 (447*Z.of_nat j+6*Z.of_nat k+1919<=23*4^Z.of_nat k)%Z -> j<=x.
Proof.
 intros K X A. apply Nat.lt_le_incl. apply (proj1 (X j)).
 apply safe_second;[lia|]. pose proof (scale_level k ltac:(lia)). lia.
Qed.
Lemma refuse_age k x j :
 6<=k -> firstPrice k x ->
 (64*(23*4^Z.of_nat k-11)<=3*(2367*(4*Z.of_nat j+11)-63+64*(2*Z.of_nat k+162)))%Z -> x<j.
Proof.
 intros K X A. apply Nat.nle_gt. intro L.
 pose proof (regular_limit k x (callDate j) K X ltac:(unfold callDate;lia)) as B.
 refine (late_date k (callDate j) ltac:(lia) ltac:(unfold callDate;lia) _ B).
 pose proof (scale_level k ltac:(lia)). unfold slow.
 pose proof (Z.div_mod (2367*Z.of_nat (callDate j)) 64 ltac:(lia)).
 pose proof (Z.mod_pos_bound (2367*Z.of_nat (callDate j)) 64 ltac:(lia)).
 unfold callDate in *. lia.
Qed.
End lin3e639_limit.

Module lin3e641_seed.
Import lin3e27_geo lin3e302_rise lin3e39_inst lin3e305_room lin3e305_transfer lin3e305_rate lin3e223_place lin3e547_product lin3e547_unit
 lin3e549_second lin3e549_curve lin3e549_normal lin3e550_early lin3e83_law lin3e550_gain lin3e639_limit.
Local Open Scope Z_scope.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale basePrice startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
Definition covers k i V h :=
 let t:=Z.of_nat h in
 0<V /\ 2^(2*t+16)*lamT i^t*V<=row_scale k i.
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma bound_exact a : Z.of_nat (bound_age a)+4=13*4^Z.of_nat a.
Proof.
 induction a as [|a IH];[reflexivity|]. cbn [bound_age].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma covers_start k h : (6<=k)%nat ->
 150*Z.of_nat h+2*Z.of_nat k+648<=pK k ->
 covers k 1 (basePrice k) h.
Proof.
 intros K U. pose proof (base_positive k ltac:(lia)) as B.
 split;[exact B|]. set (t:=Z.of_nat h) in *.
 pose proof (transfer_step k 0 4 (lam2^8*startMass k) (150*t+153) (150*t+16)
   ltac:(lia) ltac:(pose proof (proj1 (proj2 (proj2 (initial_ratio k ltac:(lia)))));unfold lam2;lia)
   ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
   (seed_scale k (150*t+153) ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 pose proof (regular_transfer k 0) as D.
 change (upward (upperP k) lam2 4 (lam2^8*startMass k)=1*basePrice k) in D.
 rewrite Z.mul_1_l in D. change (2^(150*t+16)*upward (upperP k) lam2 4 (lam2^8*startMass k)<=row_scale k 1) in A. rewrite D in A.
 eapply Z.le_trans;[|exact A]. apply Z.mul_le_mono_nonneg_r;[lia|].
 replace (150*t+16) with ((2*t+16)+148*t) by ring.
 rewrite (Z.pow_add_r 2 (2*t+16)),(Z.pow_mul_r 2 148) by lia.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l].
 change (0<=lam3<=2^148). pose proof high_scale. lia.
Qed.
Lemma start_rate6 a : 93600*4^Z.of_nat a+6*Z.of_nat a+191<=94208*4^Z.of_nat a.
Proof. induction a as [|a IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Theorem covers_level6 k a : k=(a+6)%nat ->
 covers k 1 (basePrice k) (bound_age (S (S a))).
Proof.
 intro E. apply covers_start;[lia|]. pose proof (scale_level k ltac:(lia)) as H.
 rewrite E,Nat2Z.inj_add,Z.pow_add_r in H by lia.
 pose proof (bound_exact (S (S a))) as B.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in B by lia.
 rewrite E. pose proof (start_rate6 a). lia.
Qed.
End lin3e641_seed.

Module lin3e619_short.
Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e537_cross lin3e521_scale lin3e582_flow lin3e552_scan lin3e583_four
 lin3e93_sweep lin3e261_birth lin3e614_seed lin3e271_full lin3e619_balance lin3e619_place lin3e619_guard.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL savedWord train_cost mergeFee hitY hitValue lin3e230_cost.thirdGap.
Definition armed d u x y r z :=
 let P:=dP d in
 RegA P /\ seedRoom d u /\ loneAdmission d x /\ budgeted d y [] /\
 scanned d r [y] /\ lastPaid P r [y]=z /\ hitReady P (hitY P x y z).
Lemma place_visit d u x y a p :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 routeAt (dP d) y a p (merged (dP d) x u) a p (readyPair (dP d) x y u).
Proof.
 intros S0 A B. apply ascendAt. exact (rise_sound _ _ _ _ (proj1 (arm_pair d x y u S0 A B))).
Qed.
Theorem short_pair d u x y r z p :
 let P:=dP d in
 armed d u x y r z -> shortInterval P x u ->
 (4*hitY P x y z<=p4 (2*S P+2))%Z -> spacing P p ->
 exists w,routeAt P r true (dbHeight P p) (readyPair P x y u) false (dvHeight P p) w /\
    observed P r (readyPair P x y u) w /\ w<>[] /\ List.tl w=[].
Proof.
 intros P (R & H & A & B & D & E & F) J L Size.
 refine (route_choice d r [y] z (train_cost P x y) (savedWord P x u) p
    ltac:(pose proof (proj1 (proj1 R));lia) D E (proj2 (arm_pair _ _ _ _ H A B))
    (proj2 (pair_route _ _ _ _ R A B) F) _ (proj2 (interval_exact _ _ _ H A) J) Size).
 unfold P. rewrite (pair_hit _ _ _ _ R A B). exact L.
Qed.
End lin3e619_short.

Module lin3e623_detail.
Import Individual62 lin3e229_hit lin3e41_tow lin3e521_scale lin3e552_scan lin3e583_pass lin3e93_sweep lin3e614_seed lin3e619_place lin3e619_guard
 lin3e617_path lin3e617_lift lin3e221_loop lin3e550_first lin3r_rules lin3e619_top lin3e619_short.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e619_balance.savedWord lin3e271_full.train_cost lin3e619_balance.mergeFee
 hitY hitValue lin3e230_cost.thirdGap.
Lemma earlier_clock ds i j : i<=j -> clockAt ds i<=clockAt ds j.
Proof.
 intro A. replace j with (i+(j-i)) by lia. rewrite clock_ticks. lia.
Qed.
Lemma paid_prefix ds i j : i<=j -> due ds j -> due ds i.
Proof.
 intro A. induction ds as [|[d r] ds IH];[trivial|].
 intros [B V]. split;[|exact (IH V)]. intros x H.
 exact (B x (Nat.le_trans _ _ _ H (earlier_clock ds _ _ A))).
Qed.
Theorem detailed_request n Fb R ds d g u c x p z :
 let k:=level n in let P:=dP d in
 6<=k -> firstPrice k x -> clockAt ds 3<=x ->
 lin3e617_lift.pending n Fb R ds P g 1 (merged P (g 0) u) c ->
 due ds 3 -> armed d u (g 0) (g 1) (g 2) z -> shortInterval P (g 0) u ->
 (4*hitY P (g 0%nat) (g 1%nat) z<=p4 (2*S P+2))%Z -> spacing P p ->
 exists v dst,c -[tm]->+ dst /\
  waitingAt n Fb R ds P g 2 (dbHeight P p) (dvHeight P p) v dst /\
  observed P (g 2) (readyPair P (g 0) (g 1) u) v /\ v<>[] /\ List.tl v=[].
Proof.
 intros k P K X H T B A J U S0.
 pose proof A as (_ & Seed & L & F & _).
 assert (M:routeActions P g 1 1 false 0 (merged P (g 0) u) false 0 (readyPair P (g 0) (g 1) u)).
 { exists false,0,(readyPair P (g 0) (g 1) u).
   split;[exact (place_visit _ _ _ _ _ _ Seed L F)|]. repeat split. }
 destruct (advance_calls n Fb R ds P g 1 _ c x 1 _ K X
   (Nat.le_trans _ _ _ (earlier_clock ds 2 3 (le_S _ _ (le_n 2))) H)
   (le_n 1) T (paid_prefix ds 2 3 ltac:(lia) B) M) as (b & Run & N).
 destruct (short_pair _ _ _ _ _ _ p A J U S0) as (v & V & At).
 destruct (expose_request n Fb R ds P g 2 _ b x _ _ v K X H N B V) as (dst & Path & W).
 exists v,dst. exact (conj (progress_evstep_trans _ _ _ _ Run Path) (conj W At)).
Qed.
End lin3e623_detail.

Module lin3e625_resume.
Import Individual62 lin3e578_head lin3e614_lift lin3e223_place lin3e540_touch lin3e546_gate lin3e549_bounds lin3e582_flow lin3e615_root lin3e615_edit
 lin3e617_path lin3e41_tow lin3e529_join lin3e582_path lin3e261_pay lin3e281_clear lin3e280_gap lin3e257_budget lin3e514_deficit lin3e555_age
 lin3e625_root lin3e615_cross.
Local Opaque upperP atDate resumeAt rootCall.
Lemma carried_head k u d ds row ss p :
 let Q:=callDate u in let r:=atDate k Q in
 let z:=zoneT (d::ds) (row::ss) [] in let w:=newRows (d::ds) (row::ss) r p in
 6<=k -> rootLimit k Q -> rootCall k u z -> dP d=upperP k ->
 shortPath d ds row ss r -> List.tl w<>[] ->
 resumeAt k (S u) w.
Proof.
 intros Q r z w K B H E A N. destruct row as [[[rs G] [g|]] [gf|]];try (destruct ds;contradiction).
 destruct ds as [|e ds];[exfalso;apply N;reflexivity|].
 destruct A as [((M & F & J) & _) _].
 unfold w,newRows. cbn [zoneT cleared]. unfold empty_row at 1.
 unfold coin at 1. cbn [payment brief]. rewrite <-J.
 unfold z in H. cbn [zoneT] in H. rewrite E in H |- *.
 exact (call_rest k u rs G g gf _ _ K H B).
Qed.
Lemma paid_route k u s p e z D C g j w v :
 6<=k -> rootLimit k (callDate u) -> rootCall k u s ->
 routeAt (upperP k) (atDate k (callDate u)) true p s false e z ->
 callers D (upstairs k) (ageBase k) (List.tl z) C g j w -> w<>[] ->
 resumeAt k (S u) (paidRows v z) /\
 callers D (upstairs k) (ageBase k) (List.tl (paidRows v z)) C g j (paidRows v w).
Proof.
 intros K B H T J N.
 destruct (paid_callers _ _ _ _ _ _ _ _ v J N) as [U Y].
 assert (R:resumeAt k (S u) z).
 { destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & E & A & _ & Eq & _ & F).
   rewrite Eq in H. rewrite F in U |- *.
   exact (carried_head k u d ds row ss p K B H E A U). }
 destruct (resume_paid _ _ _ v R U) as [Rest Eq]. rewrite Eq. exact (conj Rest Y).
Qed.
End lin3e625_resume.

Module lin3e626_law.
Import Individual62 lin3r_rules lin3e221_loop lin3e91_chain lin3e525_bridge lin3b2_rle lin3e615_edit lin3e626_kind lin3e626_clock lin3e617_path
 lin3e614_lift lin3e555_age lin3e514_deficit.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt lin3e612_all.exitRear
 lin3e540_touch.atDate level lin3e584_plan.altitude lin3e597_height.contactHeight.
Section Far. Context {ic:lin3e476_step.Far}.
Definition restoredAt n D C g j w s p q rho z c :=
 let k:=level n in let h:=clockAt D (S j) in let Q:=afterDate D j in
 Q+4=4^(S (length D))*(j+4) /\
 exists R v dst, let a:=paidRows v z in
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ freeAt n (Fb1R (S n)) R Q a dst /\
 resumeAt k h a /\ callers D (upstairs k) (ageBase k) (List.tl a) C g (S j) (paidRows v w).
Local Opaque lin3e578_head.rootCall resumeAt paidRows clockAt.
End Far.
End lin3e626_law.

Module lin3e627_cost.
Import Individual62 lin3e41_tow lin3e15_ucls lin3e530_ledger lin3e567_order lin3e569_rank lin3e570_row lin3e573_order lin3e587_edge lin3e594_edge
 lin3e594_row lin3e594_walk.
Definition failsPrice d r u :=
 LvD d /\ (0<=capital d r)%Z /\ 0<u /\
 inRange d r (u-1) /\ (dM d<rowPrice d r u)%Z.
Definition landsUntil d r u :=
 forall i,i<=u/2 -> (dlo d<=valueAt d r u i<=dM d)%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Definition firstLoss d r u j :=
 firstOver (dM d) (valueAt d r u) (u/2) j /\
 (forall i,i<=u/2 -> ((dlo d<=valueAt d r u i<=dM d)%Z <-> i<j)) /\
 throughRow d r u j.
Theorem row_loss d r u :
 failsPrice d r u -> landsUntil d r u -> exists! j,firstLoss d r u j.
Proof.
 intros (D & B & U & W & X) A.
 destruct (first_over (dM d) (valueAt d r u) (u/2) X) as (j & J & Only).
 exists j. split;[|intros i [T _];exact (Only _ T)].
 split;[exact J|]. destruct J as (M & Over & Before).
 pose proof (Nat.Div0.mul_div_le u 2) as P.
 assert (E:forall i,i<=u/2 -> ((dlo d<=valueAt d r u i<=dM d)%Z <-> i<j)).
 { intros i I. split.
   - intros [_ Q]. apply Nat.lt_nge. intro H.
     pose proof (mark_order d r u j u i D B ltac:(lia) ltac:(lia) (le_n _) H). lia.
   - intro H. split;[|exact (Before i H)].
     pose proof (mark_order d r 0 0 u i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G.
     unfold valueAt,passAt in G. rewrite marker_zero in G by exact (proj1 (proj2 D)).
     exact (Z.le_trans _ _ _ (proj1 W) G). }
 split;[exact E|]. apply keep_suffix;[exact M|].
 apply cross_paid;[exact D|exact (previous_saved _ _ _ _ D B W M)|lia|].
 intros i I. pose proof (proj2 (E i ltac:(lia)) I) as L.
 split;[pose proof (proj1 (proj2 (proj2 (proj2 D))));lia|exact (A i ltac:(lia) L)].
Qed.
End lin3e627_cost.

Module lin3e627_scan.
Import Individual62 lin3r_rules lin3r_round lin3b1_jump lin3e9_inv lin3e230_enter lin3e20_zone lin3e34_tr lin3e41_tow lin3e9_unit lin3e526_path
 lin3e525_bridge lin3e540_touch lin3e223_place lin3e570_row lin3e573_order lin3b2_rle lin3e221_loop lin3e11_inv lin3e627_arrive lin3e627_cost.
Definition restRow P G a b t R :=
 trailR [G] (den (runsA P a (runsB P b (runsZ (Pnx P) t R))) 0inf).
Definition atLoss d r u j l G a b t R dst :=
 let P:=dP d in let h:=valueAt d r u j in
 let gs:=gapsOf P (rowList d r u) in
 exists s n Y Bs s2 n2 Y2,
 (s<=2*LpN (S P))%N /\ (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z /\
 (s2<=2*LpN (S P))%N /\ (Z.of_N Y2-Z.of_N (bOf (S P) s2)=h)%Z /\
 (dM d<h)%Z /\
 (List.map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s2+n2)] =
    Z.of_N (6+3*s+n) :: List.map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
 dst=upAt P (ls l (btoks Bs)) s2 n2 Y2 (trailR (skipn j gs) (restRow P G a b t R)).
Theorem cut_scan d r u j l G a b t R c :
 let P:=dP d in let row:=lvOf P (rowList d r u,G,a,b) in
 firstLoss d r u j -> entering P (rowIn d r u) (row::t) R l c ->
 exists dst,c -[tm]->* dst /\ atLoss d r u j l G a b t R dst.
Proof.
 intros P row ((_ & X & _) & _ & Through) (s & n & Y & A & B & ->).
 destruct (Through s n Y l (restRow P G a b t R) A B) as (Bs & s2 & n2 & Y2 & L & E & Pay & Path).
 unfold row,lvOf. rewrite denZ_cons,trailR_app.
 eexists. split;[exact Path|]. exists s,n,Y,Bs. exists s2,n2,Y2.
 exact (conj A (conj B (conj L (conj E (conj X (conj Pay eq_refl)))))).
Qed.
Definition cutoffAt n Fb Q depth d r u j G a b t R dst :=
 exists l,savedLeft depth (freeLeft n Fb Q) l /\ atLoss d r u j l G a b t R dst.
Theorem depth_cut n Fb Q depth d r u j G a b t R z c :
 let k:=level n in let P:=dP d in let row:=lvOf P (rowList d r u,G,a,b) in
 transfers (S depth) (upperP k) (atDate k Q) z P (rowIn d r u) (row::t) ->
 firstLoss d r u j -> freeAt n Fb R Q z c ->
 exists dst,c -[tm]->+ dst /\ cutoffAt n Fb Q (S depth) d r u j G a b t R dst.
Proof.
 intros k P row H Cut Free.
 destruct (free_up _ _ _ _ _ _ Free) as (s & m & Y & Data & A & E & Eq).
 assert (Start:entering (upperP k) (atDate k Q) z R (freeLeft n Fb Q) c).
 { exists s,m,Y. exact (conj A (conj E Eq)). }
 destruct (descend _ _ _ _ _ _ _ _ _ _ H Start) as (l & mid & Save & _ & Move & Here).
 destruct (cut_scan d r u j l G a b t R mid Cut Here) as (dst & Path & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (Move (Nat.lt_0_succ _)) Path)|]. exists l. exact (conj Save End).
Qed.
End lin3e627_scan.

Module lin3e628_law.
Import lin3e626_law lin3e221_loop lin3e224_rear lin3e279_rows lin3e422_light lin3e514_deficit lin3e525_depth lin3e526_path lin3e529_join
 lin3e540_touch lin3e546_gate lin3e548_count lin3e549_bounds lin3e555_age lin3e578_head lin3e582_flow lin3e582_path lin3e617_path lin3e625_resume
 lin3e626_clock lin3e626_close lin3e91_chain lin3e628_close lin3e223_place.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem wide_contact_law n D C g j w s p e b d ds row ss u x c z f :
 let k:=level n in let h:=clockAt D (S j)-1 in let Q:=callDate h in let r:=atDate k Q in
 let q:=contactScale s (child_size (d::ds)) e in
 let rho:=contactDigit s b (d::ds) (row::ss) r in
 let a:=newRows (d::ds) (row::ss) r e in
 6<=k -> rootLimit k Q -> rootCall k h z ->
 routeAt (upperP k) r true e z false f a ->
 callers D (upstairs k) (ageBase k) (List.tl a) C g (S j) w -> w<>[] ->
 shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 wide_farHit s p e b (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) c ->
 restoredAt n D C g j w s p q rho a c.
Proof.
 intros k h Q r q rho a K L H T J N Short Light Carry Hit.
 pose proof (proj2 (ceiling_count n Q K L)) as Room.
 destruct (wide_far_closed n Q s p e b d ds row ss u x c
    (earlier_room n Q _ (Nat.le_succ_diag_r _) Room) Short Light Carry Hit)
   as (R & v & dst & Tail & Band & Run & F).
 destruct (paid_route k h z e f a D C g (S j) w v K L H T J N) as (Rest & Next).
 split;[exact (proj2 (family_clock D j))|].
 exists R,v,dst. refine (conj Tail (conj Band (conj Run (conj F _)))).
 replace (S h) with (clockAt D (S j)) in Rest.
 - exact (conj Rest Next).
 - unfold h. pose proof (caller_clock D (S j)). pose proof (Nat.pow_nonzero 4 (length D) ltac:(lia)). nia.
Qed.
End Far.
End lin3e628_law.

Module lin3e629_resume.
Import Individual62 lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e221_loop lin3e525_bridge
 lin3e525_depth lin3e548_count lin3e614_lift lin3e614_run lin3e617_path lin3e617_lift lin3e626_clock.
Local Opaque firstPrice resumeAt lin3e578_head.rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
Theorem resume_root n Fb R D C g j w x z c :
 let k:=level n in let h:=clockAt D (S j) in
 6<=k -> firstPrice k x -> h<=x ->
 resumeAt k h z -> callers D (upstairs k) (ageBase k) (List.tl z) C g (S j) w ->
 freeAt n Fb R (afterDate D j) z c ->
 exists dst,c -[tm]->+ dst /\ lin3e617_lift.pending n Fb R D C g (S j) w dst.
Proof.
 intros k h K X L Start T H. rewrite (proj1 (family_clock D j)) in H. fold h in H.
 destruct (resume_calls k h x 0 z (List.tl z) K X ltac:(lia) Start ltac:(repeat split))
   as (s & Run & End & Eq).
 rewrite Nat.add_0_r in End.
 pose proof (proj2 (ceiling_count n (callDate h) K
    (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)))) as B.
 assert (J:launch h+3=callDate h) by (unfold launch,callDate;lia).
 destruct (run_flat n Fb R (launch h) 2 false 0 z false s c
    (earlier_room n (launch h+3) (S (callDate h)) ltac:(lia) B) Run H) as (dst & P & F).
 rewrite J in F. exists dst. split;[exact P|]. exists s.
 split;[exact End|]. rewrite Eq. exact (conj T F).
Qed.
End lin3e629_resume.

Module lin3e632_cut.
Import lin3s3_fdesc lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r19_jump lin3e9_unit lin3e190_merge lin3e194_cut lin3e215_cut
 lin3e230_enter.
Definition spent P := Z.of_N (usedFN (FO P t1) (scN P) (scN P)).
Definition reading P x := (psiC P-x)%Z.
Definition weight P x := 2+cellsFN (FO P t1) (scN P)+Z.to_nat x.
Definition stopIndex P x := stopAt (FO P t1) (reading P x).
Definition stopGap P x := remGap (FO P t1) (reading P x).
Definition rowStop P x l r := boundary (FO P t1) (reading P x) (weight P x) l r.
Lemma exact_cost P x :
 lin3e194_cut.deficit (FO P t1) (reading P x)=(spent P-x)%Z.
Proof.
 unfold spent. rewrite used_psi by (try exact (or_intror eq_refl);unfold scN;cbn [maxSN];lia).
 rewrite N.sub_diag. unfold lin3e194_cut.deficit,reading,psiC. lia.
Qed.
Definition stopSpec P x :=
 let F:=FO P t1 in let i:=stopIndex P x in let h:=stopGap P x in
 Result F (reading P x) (weight P x) /\
 ((spent P<=x)%Z /\ i=0%N /\ Z.of_nat h=(x-spent P)%Z \/
  (x<spent P)%Z /\ (1<=i)%N /\ h<=3 /\ (N.of_nat h<usedFN F i 1)%N).
Theorem full_countdown P x l s n G r :
 1<=P -> (0<=x)%Z -> (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=x)%Z ->
 let t:=ls l [2;6+3*N.to_nat s+N.to_nat n] in
 stopSpec P x /\ upAt P l s n G r -[tm]->* rowStop P x t r.
Proof.
 intros A X H E t.
 pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:(lia)) as F.
 pose proof (proj2 (flevel_spec (S P) t1 s G _ l (N.to_nat n) r
   (or_intror eq_refl) ltac:(lia) H F)) as Run.
 replace (S P-1) with P in Run by lia.
 replace (N.to_nat (G-bOf (S P) s)) with (Z.to_nat x) in Run by lia.
 assert (M:(scN P<=maxSN (FO P t1))%N) by (unfold scN;cbn [maxSN];lia).
 destruct (to_boundary (FO P t1) (reading P x) (weight P x) (scN P) 2 (Z.to_nat x) t r
   (or_intror eq_refl) M ltac:(unfold offset,reading,psiC;rewrite Z2Nat.id by lia;reflexivity) eq_refl) as [D B].
 split.
 - split;[exact D|]. destruct D as (_ & _ & _ & J).
   unfold stopIndex,stopGap. rewrite exact_cost in J. intuition lia.
 - unfold scene in B. destruct (phiFN_O P (scN P)) as [U V]. rewrite U,V in B.
   replace (N.to_nat (scN P)) with (2*Lp P-2) in B by (unfold scN;rewrite LpN_eq;lia).
   exact (evstep_trans _ _ _ _ Run B).
Qed.
End lin3e632_cut.

Module lin3e632_branch.
Import lin3s3_fdesc lin3e230_enter lin3e632_cut lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_window lin3d27_death lin3e9_unit
 lin3e194_child lin3e12_place lin3e227_upper lin3e188_resume lin3c3_marker lin3d25_train.
Local Opaque tollL spent.
Definition planted P x (l:side) r :=
 l {{C}}> [S1] *> [S0]^^(6*Lp P+2) *> trainR (dtr P)
    (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (x-tollL P)) *> r).
Definition action P x l r :=
 if (tollL P<=?x)%Z then planted P x l r
 else if (spent P<=?x)%Z then spill P l (newCount P) (Z.to_nat (x-spent P)) r
 else rowStop P x l r.
Local Transparent tollL spent.
Lemma placement P x s G :
 (s<=2*LpN (S P))%N -> (0<=x)%Z ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=x)%Z ->
 placeB P s G=if (tollL P<=?x)%Z then Some (Z.to_N (x-tollL P)) else None.
Proof.
 intros H X E. unfold placeB.
 rewrite (proj2 (N.leb_le _ _) H),(proj2 (N.leb_le (bOf (S P) s) G) ltac:(lia)).
 replace (Z.of_N (G-bOf (S P) s)-lin3d25_window.UoN P-lin3s6_kd.KdC P)%Z
   with (x-tollL P)%Z by (unfold tollL;lia).
 cbn [andb]. destruct (Z.leb_spec 0 (x-tollL P));destruct (Z.leb_spec (tollL P) x);try lia;reflexivity.
Qed.
Theorem choose P x l s n G r :
 2<=P -> (0<=x)%Z -> (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=x)%Z ->
 let t:=ls l [2;6+3*N.to_nat s+N.to_nat n] in
 stopSpec P x /\ upAt P l s n G r -[tm]->* action P x t r.
Proof.
 intros A X H E t. destruct (full_countdown P x l s n G r ltac:(lia) X H E) as [Y Run].
 split;[exact Y|]. unfold action. pose proof (placement _ _ _ _ H X E) as Pay.
 destruct (Z.leb_spec (tollL P) x).
 - unfold planted. replace (Z.to_nat (x-tollL P)) with (N.to_nat (Z.to_N (x-tollL P))) by lia.
   exact (progress_evstep _ _ _ (e12_placeB P s n G _ l r ltac:(lia) Pay)).
 - destruct (Z.leb_spec (spent P) x);[|exact Run].
   pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:(lia)) as F.
   pose proof (proj2 (flevel_spec (S P) t1 s G _ l (N.to_nat n) r
     (or_intror eq_refl) ltac:(lia) H F)) as M.
   replace (S P-1) with P in M by lia. rewrite <-fresh_ok in M.
   refine (evstep_trans _ _ _ _ M (progress_evstep _ _ _ (child_countdown P t _ r _ A _))).
   change (lin3d25_window.UoN P) with (spent P). unfold spent in *. lia.
Qed.
End lin3e632_branch.

Module lin3e632_row.
Import lin3e9_inv lin3e41_tow lin3e526_path lin3e530_ledger lin3e567_order lin3e570_row lin3e573_order lin3e11_inv lin3e627_arrive lin3e627_cost
 lin3e632_branch lin3e632_cut lin3e627_scan lin3r_rules lin3r_round lin3b1_jump lin3e9_unit.
Definition exactRow n Fb Q depth d r u j G a b t R dst :=
 let P:=dP d in let x:=valueAt d r u j in
 let gs:=gapsOf P (rowList d r u) in
 exists l s m Y Bs s2 m2,
 savedLeft depth (freeLeft n Fb Q) l /\
 (s<=2*LpN (S P))%N /\ (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z /\
 (s2<=2*LpN (S P))%N /\ (dM d<x)%Z /\
 (List.map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s2+m2)] =
    Z.of_N (6+3*s+m) :: List.map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
 stopSpec P x /\
 dst=lin3e632_branch.action P x (ls (ls l (btoks Bs)) [2;6+3*N.to_nat s2+N.to_nat m2])
   (trailR (skipn j gs) (restRow P G a b t R)).
Lemma full_row n Fb Q depth d r u j G a b t R c :
 failsPrice d r u -> firstLoss d r u j ->
 cutoffAt n Fb Q depth d r u j G a b t R c ->
 exists dst,c -[tm]->* dst /\ exactRow n Fb Q depth d r u j G a b t R dst.
Proof.
 intros (D & B & U & W & _) ((J & _) & _) (l & L & s & m & Y & Bs & s2 & m2 & Y2 & E & F & H & T & O & M & ->).
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as I.
 assert (V:valueAt d r 0 0=r).
 { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
 assert (X:(0<=valueAt d r u j)%Z).
 { pose proof (proj1 (proj2 (proj2 (proj2 D)))). pose proof (proj1 W). lia. }
 destruct (lin3e632_branch.choose (dP d) _ (ls l (btoks Bs)) s2 m2 Y2
   (trailR (skipn j (gapsOf (dP d) (rowList d r u))) (restRow (dP d) G a b t R))
   ltac:(pose proof (proj1 D);lia) X H T) as (Spec & Run).
 eexists. split;[exact Run|]. exists l,s,m,Y. exists Bs,s2,m2.
 exact (conj L (conj E (conj F (conj H (conj O (conj M (conj Spec eq_refl))))))).
Qed.
End lin3e632_row.

Module lin3e650_second.
Import lin3e514_deficit lin3e555_age lin3e20_zone lin3e570_row lin3e573_order lin3e570_block lin3e627_cost lin3e596_link lin3e596_price
 lin3e596_marker lin3e566_law lin3e437_six lin3e522_land lin3e554_source lin3e550_first.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude
 lin3e584_row.profile lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue.
Lemma second_input k :
 rowIn (secondD k) (initialUpper k)=ageBase k.
Proof. unfold rowIn,ageBase. rewrite scale3_here,offset3_here. reflexivity. Qed.
Lemma second_loss k x :
 let d:=secondD k in let r:=initialUpper k in
 6<=k -> firstPrice k x -> failsPrice d r x /\ landsUntil d r x.
Proof.
 intros d r K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (regular_paid3 k x (x-1) ltac:(lia) X ltac:(lia)) as F.
 destruct (first_band k ltac:(lia)) as [U V].
 split.
 - split;[exact (proj1 (proj1 F))|]. split.
   + unfold capital,d. rewrite scale3_here,offset3_here. exact V.
   + split;[lia|]. split;[exact (conj U (proj2 (price_bounds _ _ _ F)))|].
     unfold rowPrice,d. rewrite scale3_here,offset3_here.
     apply Z.nle_gt. intro A.
     exact (Nat.lt_irrefl x (proj1 (X x) (proj1 (regular_prices k x (x/2) ltac:(lia)) A))).
 - intros i I. unfold valueAt,d. rewrite scale3_here,offset3_here. intro B.
   apply (proj2 (upper_land_iff (upstairs k) _ ltac:(unfold upstairs,Pnx;lia))).
   exact (proj1 (proj2 (proj2 (marker_iff k x i ltac:(lia) I) B))).
Qed.
End lin3e650_second.

Module lin3e650_third.
Import lin3e41_tow lin3e530_ledger lin3e570_block lin3e40_w4 lin3e627_cost lin3e566_law lin3e597_fund lin3e597_order lin3e597_cut lin3e597_permit
 lin3e569_scan lin3e565_tail lin3e41_fin lin3e39_inst lin3e550_first.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn
 lin3e584_plan.altitude lin3e584_row.profile lamT kapT thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Lemma third_loss k x y :
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 failsPrice d r y /\ landsUntil d r y.
Proof.
 intros d r K X Y T. destruct Y as (L & U & H).
 pose proof (proj2 (fund_regular k x y (y-1) ltac:(lia) X (conj L (conj U H)) ltac:(lia)) ltac:(lia)) as F.
 destruct (band_regular k x ltac:(lia) X) as [[Lo _] V].
 split.
 - split;[exact (proj1 (proj1 F))|]. split;[exact V|]. split;[lia|].
   split;[exact (conj Lo (proj2 (price_bounds _ _ _ F)))|].
   apply Z.nle_gt. intro A. apply (Nat.lt_irrefl y). apply (proj1 (H _ T)).
   apply (proj2 (priced_regular k x y ltac:(lia) X T)).
   rewrite <-(at_regular k x y _ ltac:(lia) X T). exact A.
 - intros i I.
   change ((lo4K k<=passAt (lamT 2) (kapT k 2) r y i<=M4K k)%Z ->
     lin3e15_ucls.LandG (dcl d) (dP d) (Z.to_N (passAt (lamT 2) (kapT k 2) r y i))).
   unfold r. rewrite (at_regular k x y i ltac:(lia) X T). intro B.
   exact (proj2 (individual_land _ _ (admt_regular k x y i ltac:(lia) X T
     ltac:(pose proof (Nat.Div0.mul_div_le y 2);lia) B))).
Qed.
End lin3e650_third.
