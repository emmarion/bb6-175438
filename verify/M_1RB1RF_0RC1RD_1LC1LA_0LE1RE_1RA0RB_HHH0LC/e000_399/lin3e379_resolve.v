From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_loop lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e236_fresh lin3e236_turns lin3e243_affine lin3e243_range lin3e244_five lin3e245_fire lin3e245_window lin3e246_phase lin3e246_stop lin3e255_run lin3e256_boundary lin3e256_join lin3e34_tr lin3e368_origin lin3e369_depth lin3e372_fresh lin3e372_split lin3e377_date lin3e378_refusal lin3e378_visit lin3e379_bounds lin3e379_contact lin3e379_expose lin3e379_tests lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e221_loop lin3e255_run lin3e236_turns lin3e229_window lin3e137_cnt lin3e369_depth lin3e368_origin lin3e228_two lin3e34_tr lin3r_rules lin3e372_split lin3e236_fresh lin3e377_date lin3e256_join lin3e256_boundary lin3e243_affine lin3e243_range lin3e378_visit lin3e245_window lin3e245_fire lin3e244_five.
Import ListNotations.
From L3 Require Import lin3e378_refusal lin3e246_phase lin3e246_stop lin3e379_expose lin3e379_bounds lin3e379_tests lin3e372_fresh lin3e379_contact lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition selected n irr k i t l R rs y r v c :=
 let ka:=level n in let d:=specs ka 3 in let st:=both3 ka r v in
 let a:=i+96 in let b:=t+24 in let left:=restAt ka irr (cntA (S n) irr) (k+60) l in
 exists s mid dst,
 path 15 d ka i t [freshL rs y;freshL [] v]=Some [s;st] /\
 path 16 d ka i t [freshL rs y;freshL [] v]=None /\
 c -[tm]->+ mid /\
 TowerBoth n irr (k+60) (i+120) (t+30) l R d [s;st] mid /\
 upperTests ka r v /\
 mid -[tm]->+ dst /\
 FourthState ka 0 0 a b 12 left r v 3 (stoppedOdd (fourthSize ka) (den R 0inf) dst).
Local Opaque path lin3e255_tick.tick lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned balanceAt both3.
Theorem resolve n irr k i t l R rs y r v c :
 let ka:=level n in
 lifts ka 3 -> lifts3 ka 3 -> window ka i t 17 ->
 length rs=6 -> 2*(k+60)<=cntA (S n) irr ->
 series3 ka r 7 -> (p4 (shape n)<=Z.of_nat v<=10*p4 (shape n))%Z ->
 paired n irr k i t l R rs y (shift3 ka 1 r) (freshL [] v) c ->
 boundary n irr k i t l R 15 [freshL rs y;freshL [] v] c ->
 selected n irr k i t l R rs y r v c.
Proof.
 intros ka L G W Len J F V H (xs & w & z & mid & _ & _ & _ & X & Fail & Run & End).
 pose proof H as (_ & _ & _ & _ & Al & _).
 pose proof (upper_tests n r v G F V Al) as Tests.
 destruct (before_full 3 n irr k i t l R rs y r 7 1 (freshL [] v) c L W
    ltac:(rewrite Len;lia) J F (le_n _) eq_refl H)
    as (ts & a & pre & M & X1 & P & Pair).
 rewrite visits_three in Pair,X1.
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
 assert (X2:path 15 (specs ka 3) ka i t [freshL rs y;freshL [] v]=Some [s;both3 ka r v]).
 { change 15 with (12+3). apply path_split. eexists. split;[exact X1|].
   exact (lower_three ka (i+96) (t+24) 3 ts a (both3 ka r v) Ready). }
 fold ka in X. rewrite X2 in X. assert (Eq:forall x y:list lst, Some x=Some y -> x=y) by (intros x z0 E;injection E;auto).
 fold ka in End. rewrite <-(Eq _ _ X) in End.
 destruct (short_contact n irr (k+48) (i+96) (t+24) l R ts a r v pre mid Tests Pair Full
    ltac:(replace (k+48+12) with (k+60) by lia;replace (i+96+24) with (i+120) by lia;
      replace (t+24+6) with (t+30) by lia;exact End)) as (dst & Q & Stop).
 exists s,mid,dst. split;[exact X2|]. split;[exact Fail|]. split;[exact Run|].
 split;[exact End|]. split;[exact Tests|]. split;[exact Q|].
 replace (length ts) with 12 in Stop by lia.
 replace (k+48+12) with (k+60) in Stop by lia. exact Stop.
Qed.
