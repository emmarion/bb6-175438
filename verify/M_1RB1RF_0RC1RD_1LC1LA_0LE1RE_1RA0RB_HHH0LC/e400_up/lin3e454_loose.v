From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e245_window lin3e255_run lin3e257_budget lin3e258_scale lin3e261_birth lin3e267_class lin3e267_law lin3e272_lift lin3e281_clear lin3e287_test lin3e288_profile lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_edge lin3e390_guard lin3e391_column lin3e394_scale lin3e401_scale lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e421_budget lin3e423_amount lin3e424_lifts lin3e425_enter lin3e426_reset lin3e426_rows lin3e426_six lin3e427_room lin3e427_wide lin3e428_return lin3e428_rows lin3e428_six lin3e429_block lin3e429_six lin3e42_fast lin3e430_six lin3e454_base lin3e454_four lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund lin3e257_budget lin3e258_scale lin3e287_test lin3e390_depth lin3e245_window lin3e255_run lin3e374_dates lin3e372_entry lin3e388_link lin3e390_edge lin3e390_guard lin3e267_law lin3e272_lift lin3e391_column lin3e137_cnt lin3e394_scale lin3e401_scale lin3e223_cycle lin3e409_rows lin3e281_clear lin3e288_profile lin3e261_birth lin3e267_class lin3e419_tune lin3e420_clock lin3e420_room lin3e421_budget lin3e423_amount lin3e424_lifts lin3e425_enter lin3e426_reset lin3e426_rows lin3e426_six lin3e428_rows lin3e428_return lin3e428_six lin3e427_room lin3e429_block lin3e427_wide lin3e429_six lin3e430_six lin3e454_base lin3e454_four.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
Local Opaque outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt column_input column_fits lin3e422_light.light_rows.
Definition at_bounded_date n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let e:=D 3 in
 let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 336 /\ idx=indexB irr 24 336 /\ wait=waitB irr 24 336 /\
 exists R v u dst,
 let top:=brief (seedRow e u) in let out:=outputB 3 D ka irr fourMode 24 144 top 191 in
 offer_band h u /\ capped_bare ds h v R /\ c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix R ds 24 fourMode 336 (empty_top out v) dst.
Local Opaque outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt column_input column_fits lin3e422_light.light_rows.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt cntA installed_bare.
Theorem at_bounded_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 irr=false -> far_scale (acrossSize n) p -> at_four_stopped n p w chunks idx wait ->
 at_bounded_date n p w (2*pairsB irr 24 336) (indexB irr 24 336) (waitB irr 24 336).
Proof.
 intros ka irr D N Test M Gate Br Scale (_ & _ & _ & _ & Rt & a & u & src & mid & c &
     Train & Seed & Offer & Short & Start & _ & Run & At & Limit & _ & Step & Stop).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (last_room n N Test) as W. fold ka irr in W.
 pose proof (span_room n irr 24 335 47 1 W ltac:(lia)) as Count.
 pose proof At as ((_ & _ & _ & I & _ & J & _) & _).
 assert (Space:2*fourMore (pairsB irr 24 335)<=cntA (S n) irr) by
   (clear - Count;destruct irr;exact Count).
 set (h:=height (threeD ka 3) (returnSize n) p) in *.
 set (ds:=descriptors 3 D).
 pose proof (window_shrink _ _ _ _ 2 W ltac:(lia) ltac:(lia)) as Small.
 pose proof (dated_light_four n irr bottomSix Rt _ mid w h Test M Gate Short Limit (proj1 At)) as Light.
 destruct (bounded_return_four n irr (pairsB irr 24 335) (indexB irr 24 335) (waitB irr 24 335)
   bottomSix ds _ (remB ka irr 24 335) Rt h c I J Space Small
   (bare_scale n p w Br Scale) (proj1 (proj1 Train)) Light Stop) as (R & v & dst & Paid & Back & Next).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists R,v,u,dst. split;[exact Offer|]. split;[exact Paid|].
 split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Step Back))|].
 pose proof (bare_reserve (D 0) (row_tail 3 D) h v R ka K eq_refl (four_ready ka w K) (proj1 Paid)) as Cap.
 refine (reset_reserved 3 n irr bottomSix Rt 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w 24 fourMode 335 _ mid R v
   dst ltac:(lia) (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate)
   (call335 (D 0) (D 1) (D 2) (D 3) (D 4)) (proj1 Short) Limit Small (proj1 At) Cap _).
 fold irr in Next |- *. destruct irr;exact Next.
Qed.
Local Opaque outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled TInv lin3e227_relay.balanceAt column_input column_fits lin3e422_light.light_rows.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt cntA installed_bare.
Local Opaque at_four_stopped.
Definition at_capped_request n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 591 /\ idx=indexB irr 24 591 /\ wait=waitB irr 24 591 /\
 first_request ds (D 4) fourMode 336 255 /\
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 offer_band h u /\ capped_bare ds h v R /\
 DatedBoth n irr bottomSix R ds 24 fourMode 336 top src /\ c0 -[tm]->+ src /\
 c0 -[tm]->+ dst /\ at_request n irr bottomSix R ds 24 fourMode 591 out dst.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt cntA.
Theorem at_capped_block n p w ch i t :
 let ka:=level n in let irr:=branch n in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 at_bounded_date n p w ch i t ->
 at_capped_request n p w (2*pairsB irr 24 591) (indexB irr 24 591) (waitB irr 24 591).
Proof.
 intros ka irr N Test M Gate (_ & _ & _ & R & v & u & src & Offer & Train & Path & Start).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (bare_window n N Test) as W. set (D:=payTable ka w).
 destruct bare_clock as (Clock & Cover & _).
 destruct (priced_request 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 _ src 96 255 12200%Z c0 ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia) ltac:(lia) W
   (span_room n irr 24 336 350 255 W ltac:(lia)) Path Start) as (First & dst & Run & At).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact First|].
 exists R,v,u,src,dst. exact (conj Offer (conj Train (conj Start (conj Path (conj Run At))))).
Qed.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt cntA.
Local Opaque at_bounded_date.
Definition at_loose_request n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 591 /\ idx=indexB irr 24 591 /\ wait=waitB irr 24 591 /\
 first_request ds (D 4) fourMode 336 255 /\
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 offer_band h u /\ capped_bare ds h v R /\
 DatedBoth n irr bottomSix R ds 24 fourMode 336 top src /\ c0 -[tm]->+ src /\
 let r:=remB ka irr 24 591 in
 column_fits 3 D fourMode 591 r /\ past_short (D 3) (bare_size ds h-2) out /\
 missing_reserve (D 3) (column_input 3 D fourMode 591 r,out) /\
 c0 -[tm]->+ dst /\ at_request n irr bottomSix R ds 24 fourMode 591 out dst.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR past_short.
Theorem at_assess_loose n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 irr=false -> far_scale (acrossSize n) p -> at_capped_request n p w chunks idx wait ->
 at_loose_request n p w chunks idx wait.
Proof.
 intros ka irr D N Test M Gate Br Scale (C & I & V & First & R & v & u & src & dst &
     Offer & Train & Start & Path & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (ds:=descriptors 3 D).
 set (h:=height (threeD ka 3) (returnSize n) p).
 destruct bare_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 3 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 src 95 255 12200%Z _ ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (bare_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 destruct (far_bare ds h v R (dP (D 3)) eq_refl (proj1 Train)) as [Size Min].
 pose proof (cleared_wide (D 3) _ _ v _ L (regA_PL ka 4 K) Size Min Pay) as Wide.
 pose proof (eq_ind_r (past_short (D 3) (bare_size ds h-2)) Wide (f_equal (@snd Z fields) Eq)) as Bound.
 pose proof (uncovered (D 3) _ _ v ds h R L (regA_PL ka 4 K) (regA_PL ka 5 K)
   eq_refl (bare_separation n p w Br Scale) Train Pay) as U.
 pose proof (eq_ind_r (missing_reserve (D 3)) U Eq) as Gap.
 split;[exact C|]. split;[exact I|]. split;[exact V|]. split;[exact First|].
 exists R,v,u,src,dst. exact (conj Offer (conj Train (conj Start (conj Path
   (conj Fit (conj Bound (conj Gap (conj Run At)))))))).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR past_short.
Local Opaque at_capped_request.
Definition at_ready_loose n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 591 /\ idx=indexB irr 24 591 /\ wait=waitB irr 24 591 /\
 first_request ds (D 4) fourMode 336 255 /\
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 offer_band h u /\ capped_bare ds h v R /\
 DatedBoth n irr bottomSix R ds 24 fourMode 336 top src /\ c0 -[tm]->+ src /\
 let r:=remB ka irr 24 591 in
 column_fits 3 D fourMode 591 r /\ past_short (D 3) (bare_size ds h-2) out /\
 missing_reserve (D 3) (column_input 3 D fourMode 591 r,out) /\
 allowed (D 3) (column_input 3 D fourMode 591 r) out /\
 c0 -[tm]->+ dst /\ at_request n irr bottomSix R ds 24 fourMode 591 out dst.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR past_short missing_reserve.
Theorem at_ready_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 ad_gates (D 3) -> at_loose_request n p w chunks idx wait ->
 at_ready_loose n p w chunks idx wait.
Proof.
 intros ka irr D N Test M Gate G (C & I & V & First & R & v & u & src & dst &
     Offer & Train & Start & Path & Fits & Wide & Gap & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (ds:=descriptors 3 D).
 set (h:=height (threeD ka 3) (returnSize n) p).
 destruct bare_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 3 3 n irr bottomSix R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 src 95 255 12200%Z _ ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (bare_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 assert (Class:fixedClass (D 3)) by
   exact (proj2 (proj2 (proj2 (ch45_K ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 K)))).
 pose proof (cleared_payment (D 3) _ _ _ _ _ _ L Class (standard_regular ka 3 3 w 3 K)
     G Pay Eq Wide Gap) as Permit.
 split;[exact C|]. split;[exact I|]. split;[exact V|]. split;[exact First|].
 exists R,v,u,src,dst. exact (conj Offer (conj Train (conj Start (conj Path
   (conj Fit (conj Wide (conj Gap (conj Permit (conj Run At))))))))).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR past_short missing_reserve.
Local Opaque at_loose_request.
