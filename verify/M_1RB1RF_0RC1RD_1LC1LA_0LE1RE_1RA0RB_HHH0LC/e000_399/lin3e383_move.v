From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r_rules lin3e230_cost lin3e236_deposit lin3e244_cap lin3e243_affine lin3e245_fire lin3e245_last lin3e245_test lin3e246_short lin3e244_five lin3e379_tests lin3e246_stop lin3e247_move lin3e190_merge lin3e229_hit.
Import ListNotations.
From L3 Require Import lin3e383_mass lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem bounded_move ka N k i t m l r a w (P R:Phase4) c :
 3<=ka -> upperTests ka r a -> aligned3 ka (shift3 ka 4 r) (both3 ka r a) ->
 (forall l' s b G,
    (Z.of_nat (mass (FO (fourthSize ka) t1) s (N.to_nat b) (N.to_nat G))<=8192*p4 (fourthSize ka))%Z ->
    P c l' s b G -> exists dst, c -[tm]->* dst /\ R dst l' s b G) ->
 FourthState ka N k i t m l r a w (P c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (R dst).
Proof.
 intros K (Pass & _ & _ & Short & Fit & _) Al Act (rs & y & Len & Ne & Ready & Sync & Test & g & gf & u & x & Bs & rho & v &
    s & inc & h & hf & Bs' & rho' & v' & s' & inc' & E & J & L & T & M & Y &
    D & Z0 & L' & T' & M' & Y' & B).
 set (z:=both3 ka r a) in *.
 set (d:=shift3 ka 4 r) in *.
 pose proof (proj2 (proj2 (proj1 (front_last ka d z K Al Fit)))) as X.
 assert (U:(0<=hitValue (front3 ka) (frontLast ka d z) (Z.of_N h))%Z).
 { unfold passes3 in Pass. rewrite Z0 in Pass. rewrite Z0. exact (proj1 Pass). }
 unfold short4 in Short. rewrite Z0 in Short.
 pose proof (fired_mass4 ka _ _ _ _ _ _ (Z.to_N (thirdGap (front3 ka) hf))
   K X U (proj1 M') ltac:(clear - Y' Short;lia)) as Cap.
 destruct (Act _ _ _ _ Cap B) as (dst & Run & Out).
 exists dst. split;[exact Run|].
 exists rs,y. split;[exact Len|]. split;[exact Ne|]. split;[exact Ready|].
 split;[exact Sync|]. split;[exact Test|].
 exists g,gf,u,x. exists Bs,rho,v,s,inc. exists h,hf,Bs',rho'. exists v',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[exact Z0|].
 exact (conj L' (conj T' (conj M' (conj Y' Out)))).
Qed.
