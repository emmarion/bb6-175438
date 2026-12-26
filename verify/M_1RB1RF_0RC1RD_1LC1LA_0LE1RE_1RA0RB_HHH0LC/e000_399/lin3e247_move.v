From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e221_loop lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e243_rear lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e194_cut lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e246_phase lin3e246_stop lin3e247_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition Phase4 := (Q*tape)%type -> side -> N -> N -> N -> Prop.
Theorem move4 ka N k i t m l r a w (P R:Phase4) c :
 (forall l' s b G, (s<=2*LpN (fourthSize ka))%N ->
    P c l' s b G -> exists dst, c -[tm]->* dst /\ R dst l' s b G) ->
 FourthState ka N k i t m l r a w (P c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (R dst).
Proof.
 intros Act (rs & y & Len & Ne & Ready & Sync & Test & g & gf & u & x & Bs & rho & v &
    s & inc & h & hf & Bs' & rho' & v' & s' & inc' & E & J & L & T & M & Y &
    D & Z0 & L' & T' & M' & Y' & B).
 destruct (Act _ _ _ _ (proj1 (proj1 M')) B) as (dst & Run & Out).
 exists dst. split;[exact Run|].
 exists rs,y. split;[exact Len|]. split;[exact Ne|]. split;[exact Ready|].
 split;[exact Sync|]. split;[exact Test|].
 exists g,gf,u,x. exists Bs,rho,v,s,inc. exists h,hf,Bs',rho'. exists v',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[exact Z0|].
 exact (conj L' (conj T' (conj M' (conj Y' Out)))).
Qed.
Definition swept4 q p b r dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in let I:=atOdd q s G in
 let st:=lin3e233_end.after3 q p I b in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 dst=cfgS st W l u ([S0]^^(N.to_nat Z) *> r) /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p b).
Theorem sweep4 n N k i t m l r a w b tail c :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 (p4 p<=Z.of_nat b)%Z ->
 FourthState ka N k i t m l r a w (stoppedOdd q (lin3e243_rear.far3 n b tail) c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (swept4 q p b tail dst).
Proof.
 intros ka q p H. apply (move4 _ _ _ _ _ _ _ _ _ _ (stoppedOdd q _) (swept4 q p b tail)).
 intros L s v G _ (A & B & ->).
 match goal with |- context [scene _ _ _ ?x _ _] =>
   destruct (pass_train4 n b q s G _ _ (proj2 (train_scale4 n)) B A H L x tail)
      as (dst & Run & _ & M) end.
 exists dst. exact (conj Run (conj A (conj B M))).
Qed.
