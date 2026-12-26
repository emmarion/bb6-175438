From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e255_clock lin3e257_budget lin3e258_forecast lin3e261_birth lin3e281_clear lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e299_loose lin3e300_plan lin3e315_run lin3e316_place lin3e336_rows lin3e344_word lin3e345_join lin3e368_opening lin3e372_entry lin3e374_dates lin3e379_lift lin3e386_fund lin3e388_link lin3e38_lvl lin3e38_up lin3e390_depth lin3e391_column lin3e392_lift lin3e401_six lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e42_fast lin3e432_window lin3e434_test lin3e435_exact lin3e437_six lin3e454_base lin3e465_back lin3e465_origin lin3e465_rate lin3e466_split lin3e467_date lin3e467_read lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund lin3e257_budget lin3e258_forecast lin3e283_scheme lin3e287_test lin3e390_depth lin3e228_loop lin3e374_dates lin3e372_entry lin3e379_lift lin3e388_link lin3e391_column lin3e392_lift lin3e401_six lin3e409_rows lin3e281_clear lin3e20_zone lin3e261_birth lin3e283_test lin3e38_up lin3e419_tune lin3e420_clock lin3e420_room lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e300_plan lin3e432_window lin3e435_exact lin3e434_test lin3e437_six lin3e316_place lin3e315_run lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e465_rate lin3e336_rows lin3e466_split lin3e465_back lin3e465_origin lin3e255_clock lin3e42_fast lin3e38_lvl lin3e288_table lin3e345_join lin3e344_word.
Local Open Scope nat_scope.
Local Opaque rows_at outputB lin3e227_relay.balanceAt behind TInv scheduled lin3e285_index.payable_at lin3e287_feed.affine_feed.
From L3 Require Import lin3e467_date lin3e467_read.
Local Open Scope nat_scope.
Definition under795 n p w j base :=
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
 let e:=secondD ka in let money:=remB ka irr 24 795 in
 exists es low st ts,
 row_tail 3 D=e::es /\ length low=1 /\ rows_at ds fourMode 795 money current=low++st::ts /\
 length (rsOf st)=103 /\ length (rsOf (remaining st j))=103-j /\
 base=runsZ (Pnx (dP e)) (zoneT es ts []) tail.
Lemma detect_frozen d e f g low st ts top R i :
 TowD [d;e;f;g] -> RegA (dP e) -> residues e -> length low=1 ->
 scheduled [d;e;f;g] (low++st::ts) fourMode 795 top ->
 TInv [d;e;f;g] (low++st::ts) ->
 HighB (dP e) (brief st) ->
 exists gf, frozen_high (dP e) gf /\ cap_train (dP e) (length (rsOf st)-i)
   (behind e [f;g] st ts i R) gf (runsZ (Pnx (dP e)) (zoneT [f;g] ts []) R).
Proof.
 intros D B Mod L X H.
 destruct low as [|s [|s' low]];try discriminate L.
 destruct X as [_ [[_ [Ph _]] X]]. rewrite brief_phase in Ph.
 change (digit st=2) in Ph. destruct ts as [|hi ts];[contradiction|].
 exact (read_frozen e f [g] st hi ts i R B Mod (proj2 (proj2 D)) (proj2 (proj2 H)) Ph).
Qed.
Theorem split_frozen n p w j base :
 let ka:=level n in
 uniform 3 (payTable ka w) -> exact_prices ka (branch n) 24 592 3 fourMode 203 ->
 window ka (indexB (branch n) 24 592) (waitB (branch n) 24 592) 205 ->
 residues (secondD ka) -> from795 n p w j base ->
 exists gf R, under795 n p w j R /\ frozen_high (PL ka 2) gf /\ cap_train (PL ka 2) (103-j) base gf R.
Proof.
 intros ka G Good W Mod (R & v & u & src & dst & Offer & Train & Gap & Run & Start & Fail & Path &
    (S0 & T) & es & low & st & ts & E & L & Rows & Size & Rest & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (D:=payTable ka w).
 change (secondD ka::[D 2;D 3]=secondD ka::es) in E.
 assert (Eq:[D 2;D 3]=es) by exact (f_equal (@tl _) E).
 subst es. pose proof (read795 n w _ _ _ _ _ _ _ G Mod Good W Start L Rows) as Band.
 pose proof (conj S0 T) as End. rewrite Rows in S0,T.
 match goal with |- context [behind _ _ _ _ _ ?Rt] => set (tail:=Rt) end.
 destruct (detect_frozen (D 0) (secondD ka) (D 2) (D 3) low st ts _ tail j
   (four_ready ka w K) (regA_PL ka 2 K) Mod L S0 (proj1 T) Band) as (gf & H).
 rewrite Size in H. exists gf. eexists. split;[|exact H].
 exists R,v,u,src,dst. refine (conj Offer (conj Train (conj Gap (conj Run (conj Start
   (conj Fail (conj Path (conj End _)))))))).
 exists [D 2;D 3],low,st,ts. exact (conj eq_refl (conj L (conj Rows (conj Size (conj Rest eq_refl))))).
Qed.
Definition below795 := under795 2 remSix 0 93.
Theorem frozen795 base : lower795 base ->
 exists gf R, below795 R /\ frozen_high (PL 6 2) gf /\ cap_train (PL 6 2) 10 base gf R.
Proof.
 exact (split_frozen 2 remSix 0 93 base
   (four_uniform 6 0 ltac:(lia) (proj2 initial_tests_six) front_lifts_six lifts_at_six)
   lin3e434_test.six_prices (proj2 (window_5124 205) ltac:(lia)) res_second).
Qed.
