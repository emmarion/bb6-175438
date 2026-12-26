From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e245_window lin3e255_run lin3e257_budget lin3e257_measured lin3e258_forecast lin3e261_birth lin3e267_law lin3e272_lift lin3e281_clear lin3e283_scheme lin3e283_test lin3e287_test lin3e299_loose lin3e300_plan lin3e313_peel lin3e315_run lin3e316_place lin3e316_turn lin3e316_wide lin3e317_one lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e38_up lin3e390_depth lin3e390_guard lin3e390_span lin3e391_column lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e435_six lin3e437_six lin3e439_dated lin3r_rules.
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
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e283_scheme lin3e287_test lin3e245_window lin3e372_entry lin3e388_link lin3e267_law lin3e272_lift lin3e409_rows lin3e255_run lin3e228_loop lin3e281_clear lin3e257_measured lin3e20_zone lin3e391_column lin3e261_birth lin3e38_up lin3e419_tune lin3e390_span lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e374_dates lin3e300_plan lin3e390_depth lin3e283_test lin3e435_six lin3e313_peel lin3e316_wide lin3e437_six lin3e439_dated lin3e317_one lin3e316_turn lin3e316_place lin3e315_run lin3e390_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma after_prefix_window ka irr A Q i :
 2<=A -> window ka (indexB irr A Q) (waitB irr A Q) (i+2) ->
 window ka (indexB irr A (Q+i)) (waitB irr A (Q+i)) 2.
Proof.
 intros B W. destruct (advance_indices irr A Q i B) as [H L].
 rewrite H,L. exact (window_tail _ _ _ _ i W ltac:(lia)).
Qed.
Local Opaque remB scheduled rows_at TInv lin3e228_free.Aligned lin3e227_relay.balanceAt place_guard next_cash.
Theorem reset_second n w l R top c j :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 window ka (indexB irr 24 592) (waitB irr 24 592) 205 ->
 due_here (lowD ka 3) fourMode 795 (remB ka irr 24 795) ->
 j<=103 -> place_guard (secondD ka) (secondR n) j ->
 DatedBoth n irr l R (descriptors 3 D) 24 fourMode 795 top c ->
 returned_both n irr l R 3 D 24 fourMode 795 top c 0 j.
Proof.
 intros ka irr D Test M Gate W Due J Guard H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (after_prefix_window ka irr 24 592 203 ltac:(lia) W) as Win.
 pose proof (span_room n irr 24 592 205 204 W ltac:(lia)) as Count.
 refine (place_dated_both n irr l R 3 D 3 24 fourMode 795 top c 0 j ltac:(lia) Win Count
   eq_refl ltac:(lia) (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) _ _ H).
 - split;[reflexivity|]. split;[exact (Nat.le_0_l _)|]. exact (conj Due I).
 - exact (conj (wide_middle ka (ka+7) (ka+8) 3 K) (conj J Guard)).
Qed.
Lemma remains st n j : length (rsOf st)=n -> length (rsOf (remaining st j))=n-j.
Proof.
 destruct st as [[[xs G] a] b]. change (length xs=n -> length (skipn j xs)=n-j).
 rewrite skipn_length. intros ->. reflexivity.
Qed.
Definition post_middle n p w j chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 796 /\ idx=indexB irr 24 796 /\ wait=waitB irr 24 796 /\
 exists l R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr l tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high 203 in
 ~canPay ds (D 4) fourMode 795 (remB ka irr 24 795) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr l tail ds 24 fourMode 795 (outputB 3 D ka irr fourMode 24 592 high 203) dst /\
 let e:=secondD ka in let cash:=secondR n in let money:=remB ka irr 24 795 in
 exists es low st ts last,
 row_tail 3 D=e::es /\ length low=1 /\ rows_at ds fourMode 795 money current=low++st::ts /\
 length (rsOf st)=103 /\ length (rsOf (remaining st j))=103-j /\
 c0 -[tm]->+ last /\
 DatedBoth n irr l (changed e cash st j es ts tail) [D 0] 24 fourMode 796
   (carry_top (D 0) fourMode 795 money) last.
Local Opaque outputB canPay changed carry_top.
Theorem middle_return n p w j chunks idx wait :
 let ka:=level n in let irr:=branch n in
 initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 window ka (indexB irr 24 592) (waitB irr 24 592) 205 ->
 due_here (lowD ka 3) fourMode 795 (remB ka irr 24 795) ->
 j<=103 -> place_guard (secondD ka) (secondR n) j ->
 loose_limit n p w 203 chunks idx wait ->
 post_middle n p w j (2*pairsB irr 24 796) (indexB irr 24 796) (waitB irr 24 796).
Proof.
 intros ka irr Test M Gate W Due J Guard (_ & _ & _ & l & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End).
 destruct (reset_second n w l _ _ dst j Test M Gate W Due J Guard End) as
   (es & low & st & ts & last & E & L & Rows & Size & Move & Next).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists l,R,v,u,src,dst.
 refine (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail
   (conj Path (conj End _)))))))).
 exists es,low,st,ts,last.
 exact (conj E (conj L (conj Rows (conj Size (conj (remains st 103 j Size)
   (conj (progress_trans _ _ _ _ Path Move) Next)))))).
Qed.
Local Opaque loose_limit.
