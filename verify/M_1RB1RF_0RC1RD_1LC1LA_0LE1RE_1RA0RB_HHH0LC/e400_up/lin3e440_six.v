From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e257_budget lin3e257_measured lin3e258_forecast lin3e261_birth lin3e281_clear lin3e283_scheme lin3e283_test lin3e287_level lin3e287_test lin3e289_lower lin3e299_loose lin3e300_plan lin3e313_peel lin3e315_run lin3e316_turn lin3e317_one lin3e368_opening lin3e374_dates lin3e386_fund lin3e388_link lin3e38_up lin3e390_depth lin3e390_guard lin3e391_column lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e423_amount lin3e428_rows lin3e429_six lin3e435_exact lin3e437_six lin3e439_six lin3e440_bill lin3e440_solo lin3r_rules.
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
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e283_scheme lin3e287_test lin3e388_link lin3e409_rows lin3e228_loop lin3e281_clear lin3e287_level lin3e257_measured lin3e20_zone lin3e391_column lin3e261_birth lin3e38_up lin3e419_tune lin3e420_clock lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e374_dates lin3e300_plan lin3e390_depth lin3e283_test lin3e289_lower lin3e313_peel lin3e437_six lin3e317_one lin3e316_turn lin3e315_run lin3e390_guard lin3e439_six lin3e440_bill lin3e435_exact lin3e440_solo.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition solo_stop n p w j chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 799 /\ idx=indexB irr 24 799 /\ wait=waitB irr 24 799 /\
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
   (carry_top (D 0) fourMode 795 money) last /\
 let rest:=changed e cash st j es ts tail in
 let here:=carry_top (D 0) fourMode 795 money in
 let single:=table_at ka 3 0 0 0 0 0 0 in
 let z:=outputB 0 single ka irr fourMode 24 796 here 3 in
 let s:=remB ka irr 24 799 in
 due_here (D 0) fourMode 799 s /\ ~canPay [D 0] (D 1) fourMode 799 s z /\
 exists final, c0 -[tm]->+ final /\ DatedBoth n irr l rest [D 0] 24 fourMode 799 z final.
Local Opaque rows_at scheduled outputB changed carry_top canPay lin3e227_relay.balanceAt remB.
Theorem single_run n p w j chunks idx wait :
 let ka:=level n in let irr:=branch n in
 window ka (indexB irr 24 796) (waitB irr 24 796) 26 ->
 exact_prices ka irr 24 796 0 fourMode 3 ->
 due_here (lowD ka 3) fourMode 799 (remB ka irr 24 799) ->
 post_middle n p w j chunks idx wait ->
 solo_stop n p w j (2*pairsB irr 24 799) (indexB irr 24 799) (waitB irr 24 799).
Proof.
 intros ka irr W Good Due (_ & _ & _ & l & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End & es & low & st & ts & last &
    E & L & Rows & Size & Rest & Move & Next).
 assert (Cl:synced 0 fourMode 796 3) by (vm_compute;lia).
 destruct (paid_single n irr l _ 3 24 fourMode 796 _ last 24 3 c0 ltac:(lia) Cl Good
   ltac:(lia) W (span_room n irr 24 796 26 3 W ltac:(lia)) Move Next) as [final [P T]].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists l,R,v,u,src,dst.
 refine (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail
   (conj Path (conj End _)))))))).
 exists es,low,st,ts,last.
 refine (conj E (conj L (conj Rows (conj Size (conj Rest (conj Move (conj Next _))))))).
 split;[exact Due|]. split;[apply no_append799|].
 exists final. exact (conj P T).
Qed.
Local Opaque post_middle.
