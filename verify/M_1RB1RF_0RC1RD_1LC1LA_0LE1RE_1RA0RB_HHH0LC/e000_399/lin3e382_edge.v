From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e236_fresh lin3e236_turns lin3e243_affine lin3e243_range lin3e244_cap lin3e245_fund lin3e245_last lin3e245_rise lin3e245_test lin3e255_clock lin3e255_run lin3e256_boundary lin3e256_join lin3e34_tr lin3e368_origin lin3e369_depth lin3e372_fresh lin3e372_split lin3e378_refusal lin3e378_visit lin3e379_expose lin3e382_rise lin3e38_up lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e255_clock lin3e221_loop lin3e255_run lin3e38_up lin3e236_turns lin3e229_window lin3e137_cnt lin3e369_depth lin3e368_origin lin3e228_two lin3e34_tr lin3r_rules lin3e372_split lin3e236_fresh lin3e256_join lin3e256_boundary lin3e244_cap lin3e243_affine lin3e243_range lin3e378_visit lin3e245_last lin3e245_fund lin3e245_test lin3e378_refusal lin3e245_rise lin3e379_expose lin3e372_fresh.
Import ListNotations.
From L3 Require Import lin3e382_rise.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque path lin3e255_tick.tick lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned balanceAt.
Theorem rise_refusal n irr k i t l R rs y r h u st token c :
 let ka:=level n in let z:=visits ka r u 3 st in let d:=shift3 ka (3+u) r in
 let left:=restAt ka irr (cntA (S n) irr) (k+60) l in
 lifts ka 3 -> window ka i t 17 -> length rs+6<=32 ->
 2*(k+60)<=cntA (S n) irr -> series3 ka r h ->
 u+length (rsOf st)+6<=h -> digit st+3=3 ->
 passes3 ka 3 d z -> funded3 ka token z -> fits3 ka d z ->
 paired n irr k i t l R rs y (shift3 ka u r) st c ->
 boundary n irr k i t l R 15 [freshL rs y;st] c ->
 aligned3 ka d z /\
 exists mid dst ys v, c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 TowerBoth n irr (k+60) (i+120) (t+30) l R (specs ka 3)
    [triple ka (i+96) (t+24) ys v;z] mid /\
 rise4 ka 0 0 (i+96) (t+24) (length rs+6) left R d z token 3 dst.
Proof.
 intros ka z d left L W Len J F Room D0 Pass3 Fund Fit H
    (xs & w & other & mid & _ & _ & _ & X & Fail & Run & End).
 destruct (before_full 3 n irr k i t l R rs y r h u st c L W
    Len J F Room D0 H)
    as (ts & a & pre & M & X1 & P & Pair).
 assert (W1:window ka (i+96) (t+24) 5) by exact (window_tail ka i t 5 12 W ltac:(lia)).
 pose proof Pair as (_ & _ & _ & _ & _ & _ & A & _).
 destruct (first_three ka (i+96) (t+24) ts a 2 3 0 0 0 ltac:(unfold ka,level;lia)
   L W1 (le_n _) ltac:(lia) A) as (_ & D & B & Pass & Ready).
 assert (Full:fullRow ka (i+96) (t+24) ts a 3).
 { unfold fullRow. unfold thrice,twice,nextEight,twoExtra in Pass.
   replace (i+96+24) with (i+96+8+8+8) by lia.
   replace (t+24+6) with (S (S (S (S (S (S (t+24))))))) by lia.
   exact (conj D (conj B (conj Pass Ready))). }
 set (s:=triple ka (i+96) (t+24) ts a).
 assert (X2:path 15 (specs ka 3) ka i t [freshL rs y;st]=Some [s;z]).
 { change 15 with (12+3). apply path_split. eexists. split;[exact X1|].
   exact (lower_three ka (i+96) (t+24) 3 ts a z Ready). }
 fold ka in X. rewrite X2 in X. assert (Eq:forall x y:list lst, Some x=Some y -> x=y) by (intros x z0 E;injection E;auto).
 fold ka in End. rewrite <-(Eq _ _ X) in End.
 pose proof Pair as (_ & _ & _ & _ & Al & _).
 destruct (rise_both n irr (k+48) (i+96) (t+24) l R ts a d z token pre mid
    Pass3 Fund Fit Pair Full
    ltac:(replace (i+96+24) with (i+120) by lia;replace (t+24+6) with (t+30) by lia;
      replace (k+48+12) with (k+60) by lia;exact End)) as (dst & Q & Rise).
 split;[exact Al|]. exists mid,dst,ts,a.
 replace (k+48+12) with (k+60) in Rise by lia. rewrite M in Rise.
 exact (conj Run (conj Q (conj End Rise))).
Qed.
