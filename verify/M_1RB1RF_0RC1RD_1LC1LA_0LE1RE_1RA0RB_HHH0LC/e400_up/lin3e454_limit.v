From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_cycle lin3e228_loop lin3e245_window lin3e257_budget lin3e257_measured lin3e258_forecast lin3e261_birth lin3e267_law lin3e272_lift lin3e281_clear lin3e283_scheme lin3e283_test lin3e287_level lin3e287_test lin3e289_lower lin3e299_loose lin3e300_plan lin3e313_peel lin3e315_run lin3e316_place lin3e316_turn lin3e317_one lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e38_k2 lin3e38_up lin3e390_depth lin3e390_guard lin3e391_column lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e427_room lin3e428_rows lin3e429_six lin3e42_fast lin3e431_column lin3e431_six lin3e431_step lin3e432_reset lin3e432_six lin3e435_edge lin3e435_exact lin3e437_six lin3e439_six lin3e440_bill lin3e440_solo lin3e454_base lin3e454_loose lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund lin3e257_budget lin3e258_forecast lin3e283_scheme lin3e287_test lin3e289_lower lin3e390_depth lin3e228_loop lin3e245_window lin3e374_dates lin3e372_entry lin3e388_link lin3e390_guard lin3e267_law lin3e272_lift lin3e391_column lin3e137_cnt lin3e223_cycle lin3e409_rows lin3e281_clear lin3e287_level lin3e257_measured lin3e20_zone lin3e261_birth lin3e283_test lin3e38_up lin3e419_tune lin3e38_k2 lin3e420_clock lin3e420_room lin3e423_amount lin3e427_room lin3e428_rows lin3e429_six lin3e431_column lin3e431_step lin3e299_loose lin3e431_six lin3e432_reset lin3e300_plan lin3e432_six lin3e435_exact lin3e435_edge lin3e313_peel lin3e437_six lin3e317_one lin3e316_turn lin3e316_place lin3e315_run lin3e439_six lin3e440_bill lin3e440_solo lin3e454_base lin3e454_loose.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
Definition at_fresh_loose n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 592 /\ idx=indexB irr 24 592 /\ wait=waitB irr 24 592 /\
 exists R v u dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in let ss:=rows_at ds fourMode 591 r out in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix (runsZ Q [loose Q a] R) ds 24 fourMode 592 (reset_top (D 3) x out) dst.
Local Opaque scheduled rows_at outputB column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short forecast lin3e299_pay.reset_rows.
Theorem at_date_four n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 at_ready_loose n p w chunks idx wait ->
 at_fresh_loose n p w (2*pairsB irr 24 592) (indexB irr 24 592) (waitB irr 24 592).
Proof.
 intros ka irr D N Test M Gate (_ & _ & _ & _ & R & v & u & src & dst &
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
 destruct (place_both n irr (pairsB irr 24 591) (indexB irr 24 591) (waitB irr 24 591) bottomSix R
    (ka+5) (ka+6) 3 (row_tail 3 D) s t dst 95 _ _
    (four_ready ka w K) (regA_PL ka 5 K) Band Paid W Space U) as (endpt & Move & Next).
 exists R,v,u,endpt. split;[exact Offer|]. split;[exact Train|]. split;[exact Gap|].
 split;[exact (progress_trans _ _ _ _ Run Move)|].
 fold ka irr D ds r out.
 refine (enter_both n irr bottomSix _ (ka+5) (ka+6) 3 (row_tail 3 D) _ 24 fourMode 592 _ endpt
    (four_ready ka w K) Date _).
 destruct irr;exact Next.
Qed.
Local Opaque scheduled rows_at outputB column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short forecast lin3e299_pay.reset_rows.
Local Opaque at_ready_loose.
Definition at_loose_limit n p w q chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 (592+q) /\ idx=indexB irr 24 (592+q) /\ wait=waitB irr 24 (592+q) /\
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr bottomSix tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high q in
 ~canPay ds (D 4) fourMode (592+q) (remB ka irr 24 (592+q)) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix tail ds 24 fourMode (592+q) (outputB 3 D ka irr fourMode 24 592 high q) dst.
Local Opaque scheduled rows_at outputB column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short forecast lin3e299_pay.reset_rows cntA.
Theorem at_at_limit n p w chunks idx wait q j :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 synced 3 fourMode 592 q -> synced 3 fourMode 592 (S q) ->
 exact_prices ka irr 24 592 3 fourMode q ->
 ~exact_prices ka irr 24 592 3 fourMode (S q) ->
 2<=j -> window ka (indexB irr 24 592) (waitB irr 24 592) (q+j) ->
 at_fresh_loose n p w chunks idx wait ->
 at_loose_limit n p w q (2*pairsB irr 24 (592+q)) (indexB irr 24 (592+q)) (waitB irr 24 (592+q)).
Proof.
 intros ka irr D Test M Gate Clock Next Good Bad J W (_ & _ & _ & R & v & u & src &
     Offer & Train & Gap & Run & Start).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (first_unpaid 3 n irr bottomSix _ 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 592 _ src j q c0 ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate)
   Clock Next Good Bad J W Run Start) as (Fail & dst & Path & End).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists R,v,u,src,dst.
 exact (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail (conj Path End))))))).
Qed.
Local Opaque scheduled rows_at outputB column_input TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short forecast lin3e299_pay.reset_rows cntA.
Local Opaque at_fresh_loose.
Local Opaque remB scheduled rows_at TInv lin3e228_free.Aligned lin3e227_relay.balanceAt place_guard next_cash.
Definition at_post_middle n p w j chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 796 /\ idx=indexB irr 24 796 /\ wait=waitB irr 24 796 /\
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr bottomSix tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high 203 in
 ~canPay ds (D 4) fourMode 795 (remB ka irr 24 795) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix tail ds 24 fourMode 795 (outputB 3 D ka irr fourMode 24 592 high 203) dst /\
 let e:=secondD ka in let cash:=secondR n in let money:=remB ka irr 24 795 in
 exists es low st ts last,
 row_tail 3 D=e::es /\ length low=1 /\ rows_at ds fourMode 795 money current=low++st::ts /\
 length (rsOf st)=103 /\ length (rsOf (remaining st j))=103-j /\
 c0 -[tm]->+ last /\
 DatedBoth n irr bottomSix (changed e cash st j es ts tail) [D 0] 24 fourMode 796
   (carry_top (D 0) fourMode 795 money) last.
Local Opaque remB scheduled rows_at TInv lin3e228_free.Aligned lin3e227_relay.balanceAt place_guard next_cash.
Local Opaque outputB canPay changed carry_top.
Theorem at_middle_return n p w j chunks idx wait :
 let ka:=level n in let irr:=branch n in
 initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 window ka (indexB irr 24 592) (waitB irr 24 592) 205 ->
 due_here (lowD ka 3) fourMode 795 (remB ka irr 24 795) ->
 j<=103 -> place_guard (secondD ka) (secondR n) j ->
 at_loose_limit n p w 203 chunks idx wait ->
 at_post_middle n p w j (2*pairsB irr 24 796) (indexB irr 24 796) (waitB irr 24 796).
Proof.
 intros ka irr Test M Gate W Due J Guard (_ & _ & _ & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End).
 destruct (reset_second n w bottomSix _ _ dst j Test M Gate W Due J Guard End) as
   (es & low & st & ts & last & E & L & Rows & Size & Move & Next).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists R,v,u,src,dst.
 refine (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail
   (conj Path (conj End _)))))))).
 exists es,low,st,ts,last.
 exact (conj E (conj L (conj Rows (conj Size (conj (remains st 103 j Size)
   (conj (progress_trans _ _ _ _ Path Move) Next)))))).
Qed.
Local Opaque remB scheduled rows_at TInv lin3e228_free.Aligned lin3e227_relay.balanceAt place_guard next_cash.
Local Opaque outputB canPay changed carry_top.
Local Opaque at_loose_limit.
Definition at_solo_stop n p w j chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 799 /\ idx=indexB irr 24 799 /\ wait=waitB irr 24 799 /\
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr bottomSix tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high 203 in
 ~canPay ds (D 4) fourMode 795 (remB ka irr 24 795) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix tail ds 24 fourMode 795 (outputB 3 D ka irr fourMode 24 592 high 203) dst /\
 let e:=secondD ka in let cash:=secondR n in let money:=remB ka irr 24 795 in
 exists es low st ts last,
 row_tail 3 D=e::es /\ length low=1 /\ rows_at ds fourMode 795 money current=low++st::ts /\
 length (rsOf st)=103 /\ length (rsOf (remaining st j))=103-j /\
 c0 -[tm]->+ last /\
 DatedBoth n irr bottomSix (changed e cash st j es ts tail) [D 0] 24 fourMode 796
   (carry_top (D 0) fourMode 795 money) last /\
 let rest:=changed e cash st j es ts tail in
 let here:=carry_top (D 0) fourMode 795 money in
 let single:=table_at ka 3 0 0 0 0 0 0 in
 let z:=outputB 0 single ka irr fourMode 24 796 here 3 in
 let s:=remB ka irr 24 799 in
 due_here (D 0) fourMode 799 s /\ ~canPay [D 0] (D 1) fourMode 799 s z /\
 exists final, c0 -[tm]->+ final /\ DatedBoth n irr bottomSix rest [D 0] 24 fourMode 799 z final.
Local Opaque rows_at scheduled outputB changed carry_top canPay lin3e227_relay.balanceAt remB.
Theorem at_single_run n p w j chunks idx wait :
 let ka:=level n in let irr:=branch n in
 window ka (indexB irr 24 796) (waitB irr 24 796) 26 ->
 exact_prices ka irr 24 796 0 fourMode 3 ->
 due_here (lowD ka 3) fourMode 799 (remB ka irr 24 799) ->
 at_post_middle n p w j chunks idx wait ->
 at_solo_stop n p w j (2*pairsB irr 24 799) (indexB irr 24 799) (waitB irr 24 799).
Proof.
 intros ka irr W Good Due (_ & _ & _ & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End & es & low & st & ts & last &
    E & L & Rows & Size & Rest & Move & Next).
 assert (Cl:synced 0 fourMode 796 3) by (vm_compute;lia).
 destruct (paid_single n irr bottomSix _ 3 24 fourMode 796 _ last 24 3 c0 ltac:(lia) Cl Good
   ltac:(lia) W (span_room n irr 24 796 26 3 W ltac:(lia)) Move Next) as [final [P T]].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists R,v,u,src,dst.
 refine (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail
   (conj Path (conj End _)))))))).
 exists es,low,st,ts,last.
 refine (conj E (conj L (conj Rows (conj Size (conj Rest (conj Move (conj Next _))))))).
 split;[exact Due|]. split;[apply no_append799|].
 exists final. exact (conj P T).
Qed.
Local Opaque rows_at scheduled outputB changed carry_top canPay lin3e227_relay.balanceAt remB.
Local Opaque at_post_middle.
Local Opaque outputB changed remB rows_at scheduled reset_top lin3e257_gate.scaleR next_cash place_guard.
Local Opaque outputB changed remB rows_at scheduled reset_top lin3e257_gate.scaleR next_cash place_guard.
Local Opaque at_solo_stop.
