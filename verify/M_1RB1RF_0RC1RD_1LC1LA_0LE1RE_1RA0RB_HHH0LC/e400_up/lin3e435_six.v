From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e245_window lin3e257_budget lin3e258_forecast lin3e261_birth lin3e267_law lin3e272_lift lin3e281_clear lin3e283_test lin3e289_lower lin3e299_loose lin3e300_plan lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e391_column lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e432_six lin3e435_edge lin3e435_exact lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e245_window lin3e372_entry lin3e388_link lin3e267_law lin3e272_lift lin3e409_rows lin3e228_loop lin3e281_clear lin3e20_zone lin3e391_column lin3e261_birth lin3e419_tune lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e374_dates lin3e300_plan lin3e432_six lin3e390_depth lin3e435_exact lin3e435_edge lin3e283_test lin3e289_lower.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loose_limit n p w q chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 (592+q) /\ idx=indexB irr 24 (592+q) /\ wait=waitB irr 24 (592+q) /\
 exists l R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr l tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high q in
 ~canPay ds (D 4) fourMode (592+q) (remB ka irr 24 (592+q)) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr l tail ds 24 fourMode (592+q) (outputB 3 D ka irr fourMode 24 592 high q) dst.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short forecast lin3e299_pay.reset_rows lin3e137_cnt.cntA.
Theorem at_limit n p w chunks idx wait q j :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 synced 3 fourMode 592 q -> synced 3 fourMode 592 (S q) ->
 exact_prices ka irr 24 592 3 fourMode q ->
 ~exact_prices ka irr 24 592 3 fourMode (S q) ->
 2<=j -> window ka (indexB irr 24 592) (waitB irr 24 592) (q+j) ->
 fresh_loose n p w chunks idx wait ->
 loose_limit n p w q (2*pairsB irr 24 (592+q)) (indexB irr 24 (592+q)) (waitB irr 24 (592+q)).
Proof.
 intros ka irr D Test M Gate Clock Next Good Bad J W (_ & _ & _ & l & R & v & u & src &
     Offer & Train & Gap & Run & Start).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (first_unpaid 3 n irr l _ 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 592 _ src j q c0 ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate)
   Clock Next Good Bad J W Run Start) as (Fail & dst & Path & End).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists l,R,v,u,src,dst.
 exact (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail (conj Path End))))))).
Qed.
Lemma clocks592 : synced 3 fourMode 592 203 /\ synced 3 fourMode 592 204.
Proof. vm_compute. repeat split;try lia;try discriminate. Qed.
Local Opaque fresh_loose.
