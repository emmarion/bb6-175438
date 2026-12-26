From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e245_window lin3e257_budget lin3e257_measured lin3e261_birth lin3e262_seed lin3e267_law lin3e272_lift lin3e283_scheme lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e389_date lin3e390_depth lin3e390_guard lin3e394_scale lin3e401_scale lin3e409_rows lin3e411_block lin3e411_clock lin3e411_width lin3e412_six lin3e412_wide lin3e413_row lin3e414_six lin3e418_link lin3e419_grow lin3e419_six lin3e419_tune lin3e420_clock lin3e422_rows lin3e422_six lin3e423_amount lin3e423_block lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e262_seed lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e283_scheme lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e389_date lin3e390_guard lin3e267_law lin3e272_lift lin3e394_scale lin3e401_scale lin3e409_rows lin3e374_dates lin3e257_measured lin3e411_clock lin3e411_width lin3e411_block lin3e412_wide lin3e412_six lin3e261_birth lin3e413_row lin3e414_six lin3e419_grow lin3e419_tune lin3e419_six lin3e420_clock lin3e422_rows lin3e422_six lin3e423_amount lin3e418_link lin3e423_block lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition funded_four n p w :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in let e:=D 3 in
 exists l R v u c,
 priced_train (threeD ka 3) (returnSize n) p v R /\
 offer_band (height (threeD ka 3) (returnSize n) p) u /\ seedRoom e u /\ c0 -[tm]->+ c /\
 DatedBoth n irr l R (descriptors 3 D) 24 fourMode 144 (brief (seedRow e u)) c.
Local Opaque lin3e283_test.canPay lin3e273_local.payable lin3e261_pay.birthOK lin3e258_forecast.forecast outputB rows_at scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt wide_request lin3e391_column.column_input.
Theorem fund_four n p w :
 let irr:=branch n in
 1<=n -> initialTests n -> lifts3 (level n) 3 -> irr=false ->
 far_scale (acrossSize n) p ->
 frozenLifts (contactWidth (level n)) (level n+9) w (target (level n) 1) -> priced_date n p ->
 funded_four n p w.
Proof.
 intros irr N Test L Br Scale Gate (l & R & y & v & src & _ & _ & Train & Path & Start).
 rewrite marked_reset in Start.
 pose proof (next_window n N Test) as W.
 destruct (full_block 1 n irr l R _ src (proj2 Test) L W Path Start) as (Early & dst & Run & At).
 pose proof (proj2 (proj2 (proj1 Train))) as Min.
 set (e:=height (threeD (level n) 3) (returnSize n) p) in *.
 change (p4 (S e)<=Z.of_nat v-2)%Z in Min.
 pose proof (wide_block 1 n irr l R e _ v src w (proj2 Test) L Gate W
   (past_child n p) (Z.le_trans _ _ (Z.of_nat v) Min ltac:(lia)) Start) as Wide.
 pose proof (proj1 (proj2 Wide)) as Pay.
 pose proof (block_link 1 n irr l R _ v src w ltac:(lia) Test L W Start Pay) as Join.
 destruct (scheduled_markers (lowD (level n) 3) (middle (level n) 3) (highD (level n))
   _ _ (proj1 (proj1 At))) as [Phase Count].
 destruct (seed_test (level n) w e 175 _ _ ltac:(unfold level;lia)
   (reserve_after n p Br Scale) Phase Count Wide) as [Seed Eq].
 pose proof (proj2 Eq Join) as Birth.
 pose proof (reserve_after n p Br Scale) as Sep. fold e in Sep.
 pose proof (block_offer 1 n irr l R _ v src w e ltac:(lia) Test L W Start ltac:(lia)
   Min (proj2 Train) Phase Pay) as Offer.
 destruct At as ((X & T) & _). destruct Wide as (Fit & _).
 set (ka:=level n) in *. fold irr in X,T,Fit,Pay,Seed,Birth.
 match type of X with scheduled _ _ _ _ ?a => set (top:=a) in * end.
 change (start3 1+63) with 175 in *.
 set (r:=remB ka irr 8 175) in *.
 set (ss:=rows_at (threeD ka 3) highMode 175 r top) in *.
 set (D:=payTable ka w).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (last_window n N Test) as Last.
 pose proof (span_room n irr 8 175 23 1 Last ltac:(lia)) as Room.
 destruct (retune_three n irr _ _ _ l R dst ss highMode 175 top ka w X T) as [Y U].
 destruct (two_lower (highTable ka) D highMode 175 r eq_refl eq_refl) as [Col Same].
 rewrite Col in Pay,Birth,Seed,Offer. apply Same in Fit.
 destruct (grow_both 2 D n irr l R (ka+5) (ka+6) 3 (D 3) 8 highMode 175 top dst ss 23
   eq_refl ltac:(lia) (four_ready ka w K) Last Room Y (lower_rows ka w K (proj2 Test) L)
   eq_refl Fit delays175 Pay Birth U) as (endpt & Move & End).
 exists l,R,v. eexists. exists endpt.
 split;[exact Train|]. split;[exact Offer|]. split;[exact Seed|].
 split;[exact (progress_trans _ _ _ _ Run Move)|].
 exact (rebase_four n irr l R w _ _ End).
Qed.
Local Opaque priced_date.
