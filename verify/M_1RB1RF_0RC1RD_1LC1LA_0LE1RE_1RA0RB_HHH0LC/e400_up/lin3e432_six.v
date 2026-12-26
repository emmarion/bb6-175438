From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_cycle lin3e245_window lin3e257_budget lin3e258_forecast lin3e261_birth lin3e267_law lin3e272_lift lin3e281_clear lin3e283_scheme lin3e287_test lin3e299_loose lin3e300_plan lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e38_k2 lin3e390_depth lin3e390_guard lin3e391_column lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e427_room lin3e428_rows lin3e429_six lin3e42_fast lin3e430_six lin3e431_column lin3e431_six lin3e431_step lin3e432_reset lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e283_scheme lin3e287_test lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_guard lin3e267_law lin3e272_lift lin3e223_cycle lin3e409_rows lin3e281_clear lin3e20_zone lin3e391_column lin3e261_birth lin3e419_tune lin3e38_k2 lin3e137_cnt lin3e420_clock lin3e420_room lin3e423_amount lin3e427_room lin3e428_rows lin3e429_six lin3e430_six lin3e431_column lin3e431_step lin3e299_loose lin3e431_six lin3e432_reset lin3e374_dates lin3e300_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma dates591 : dates_ready 3 fourMode 591.
Proof. vm_compute. repeat split;lia. Qed.
Definition fresh_loose n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 592 /\ idx=indexB irr 24 592 /\ wait=waitB irr 24 592 /\
 exists l R v u dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in let ss:=rows_at ds fourMode 591 r out in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr l (runsZ Q [loose Q a] R) ds 24 fourMode 592 (reset_top (D 3) x out) dst.
Local Opaque scheduled rows_at outputB column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short forecast lin3e299_pay.reset_rows.
Theorem date_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 ready_loose n p w chunks idx wait ->
 fresh_loose n p w (2*pairsB irr 24 592) (indexB irr 24 592) (waitB irr 24 592).
Proof.
 intros ka irr D N Test M Gate (_ & _ & _ & _ & l & R & v & u & src & dst &
     Offer & Train & Start & Path & Fits & Wide & Gap & Permit & Run & (X & U) & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window591 n N Test) as W. fold ka irr in W.
 pose proof (span_room n irr 24 591 95 1 W ltac:(lia)) as Count.
 assert (Space:2*fourMore (pairsB irr 24 591)<=cntA (S n) irr) by
   (clear - Count;destruct irr;exact Count).
 set (ds:=descriptors 3 D) in *.
 set (r:=remB ka irr 24 591) in *.
 set (out:=outputB 3 D ka irr fourMode 24 336
   (empty_top (outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191) v) 255) in *.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 fold ka irr D ds r out in X,U,Fits,Permit,Gap |- *.
 destruct (rows_at ds fourMode 591 r out) as [|s t] eqn:E.
 { exact (False_rect _ (proj1 (proj2 U))). }
 pose proof Gap as (Slim & (_ & Band) & _).
 pose proof (pay_column 3 D fourMode 591 r out s t (D 4) (four_ready ka w K)
   (hres2_K ka K) (proj1 U) (proj2 (proj1 (proj2 U))) X
   (four_uniform ka w K (proj2 Test) M Gate) (call591 _ _ _ _ _) Fits
   (conj (regA_PL ka 4 K) (conj Slim Permit))) as Paid.
 pose proof (reset_column 3 D fourMode 591 r out s t (D 4) (four_ready ka w K)
   (hres2_K ka K) (proj1 U) (proj2 (proj1 (proj2 U))) X
   (four_uniform ka w K (proj2 Test) M Gate) (call591 _ _ _ _ _) dates591 Fits
   (conj (regA_PL ka 4 K) (conj Slim Permit))) as Date.
 destruct (place_both n irr (pairsB irr 24 591) (indexB irr 24 591) (waitB irr 24 591) l R
    (ka+5) (ka+6) 3 (row_tail 3 D) s t dst 95 _ _
    (four_ready ka w K) (regA_PL ka 5 K) Band Paid W Space U) as (endpt & Move & Next).
 exists l,R,v,u,endpt. split;[exact Offer|]. split;[exact Train|]. split;[exact Gap|].
 split;[exact (progress_trans _ _ _ _ Run Move)|].
 fold ka irr D ds r out.
 refine (enter_both n irr l _ (ka+5) (ka+6) 3 (row_tail 3 D) _ 24 fourMode 592 _ endpt
    (four_ready ka w K) Date _).
 destruct irr;exact Next.
Qed.
Local Opaque ready_loose.
