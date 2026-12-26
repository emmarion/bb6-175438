From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e257_budget lin3e258_forecast lin3e261_birth lin3e281_clear lin3e283_test lin3e288_table lin3e299_loose lin3e300_plan lin3e368_opening lin3e372_entry lin3e374_dates lin3e379_lift lin3e386_fund lin3e388_link lin3e38_lvl lin3e390_depth lin3e391_column lin3e392_lift lin3e401_six lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e432_window lin3e434_test lin3e435_exact lin3e437_six lin3e454_base lin3e467_record lin3e468_date lin3e468_join lin3e468_res lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e221_loop lin3e368_opening lin3e386_fund lin3e257_budget lin3e258_forecast lin3e390_depth lin3e228_loop lin3e374_dates lin3e372_entry lin3e379_lift lin3e388_link lin3e391_column lin3e392_lift lin3e401_six lin3e409_rows lin3e281_clear lin3e20_zone lin3e261_birth lin3e283_test lin3e419_tune lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e300_plan lin3e432_window lin3e435_exact lin3e434_test lin3e437_six lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e38_lvl lin3e288_table.
Local Open Scope nat_scope.
Local Opaque lin3e283_scheme.rows_at outputB lin3e227_relay.balanceAt lin3e316_place.behind TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e467_record lin3e468_date lin3e468_join lin3e468_res.
Local Open Scope nat_scope.
Definition two_lower n p w base :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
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
 last_shape (PL ka 3) (PL ka 4) current base tail.
Theorem last_at n p w j base :
 let ka:=level n in let irr:=branch n in
 uniform 3 (payTable ka w) -> exact_prices ka irr 24 592 3 fourMode 203 ->
 window ka (indexB irr 24 592) (waitB irr 24 592) 205 ->
 under795 n p w j base -> two_lower n p w base.
Proof.
 intros ka irr G Good W (R & v & u & src & dst & Offer & Train & Gap & Run & Start & Fail & Path &
    (S0 & T) & es & low & st & ts & E & L & Rows & Size & Rest & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (D:=payTable ka w).
 change (secondD ka::[D 2;D 3]=secondD ka::es) in E.
 assert (Eq:[D 2;D 3]=es) by exact (f_equal (@tl _) E).
 subst es. exists R,v,u,src,dst.
 refine (conj Offer (conj Train (conj Gap (conj Run (conj Start
   (conj Fail (conj Path (conj (conj S0 T) _)))))))).
 rewrite Rows in S0,T.
 destruct low as [|s [|s' low]];try discriminate L.
 destruct ts as [|a out];[exact (False_rect _ (proj2 (proj2 S0)))|].
 pose proof (reserve795 n w _ _ _ _ _ _ _ _ G (third_res ka w K) Good W Start L Rows) as M.
 pose proof (four_ready ka w K) as H.
 exact (last_shape_at (D 2) (D 3) a out s st (D 0) (D 1) _ _
   (proj2 (proj2 (proj2 (proj2 H)))) (regPL ka 3 K) (regPL ka 4 K)
   (third_res ka w K) (fourth_res ka w K)
   (proj2 (proj2 (proj2 (proj2 (proj1 T))))) S0 M).
Qed.
Definition two6 := two_lower 2 remSix 0.
Theorem last795 base : below795 base -> two6 base.
Proof.
 exact (last_at 2 remSix 0 93 base
   (four_uniform 6 0 ltac:(lia) (proj2 initial_tests_six) front_lifts_six lifts_at_six)
   lin3e434_test.six_prices (proj2 (window_5124 205) ltac:(lia))).
Qed.
