From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e107_cfold lin3e190_merge lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e20_asc lin3e9_inv lin3e221_loop lin3e223_place lin3e224_cross lin3e224_rear lin3e227_relay lin3e229_facts lin3e229_test lin3e230_cost lin3e230_cross lin3e230_fire lin3e232_high lin3e233_middle lin3e232_odd lin3e233_word lin3e233_end lin3e227_start lin3e233_pass lin3e232_train lin3e232_short lin3e230_loop lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition swept3 n N k i t l st y b r dst :=
 let ka:=level n in let P:=upperP ka in let d:=balanceAt ka i t in
 let q:=third ka in let p:=span3 n in let F:=FO q t1 in
 exists rs g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in let h:=N.to_nat G in
 let U:=offset F s h in let j:=stopAt F U in let z:=remGap F U in
 let B:=mass F s (N.to_nat (inc+m)) h in
 let I:=atOdd q s G in let l':=ls (relayLeft ka N k i t l) (btoks Bs) in
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ fired ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\ oddHit q j z (shortOdd q s G) /\
 middle q I /\
 exists W Z v X,
 Rep (firstOdd q I) X (N.of_nat z) /\ Rep (after3 q p I b) W Z /\
 dst=cfgS (after3 q p I b) W l' v ([S0]^^(N.to_nat Z) *> r) /\
 v+clS (after3 q p I b) W+N.to_nat Z=
 (B-(cellsFN F j+z))+clS (firstOdd q I) X+z+olen1 (lastObj p b).
Theorem pass3 n N k i t l Rt st y c w b r :
 let ka:=level n in let d:=balanceAt ka i t in
 tailAt n b r=den Rt 0inf -> (p4 (span3 n)<=Z.of_nat b)%Z ->
 passesU ka w d st -> tooShort ka st -> smallWindow ka d st ->
 thirdStop ka N k i t l Rt st y c ->
 exists dst, c -[tm]->* dst /\ swept3 n N k i t l st y b r dst.
Proof.
 intros ka d O A P D B (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & J & V & H & ->).
 subst st. destruct P as (Y & _).
 assert (F:(0<=thirdGap (upperP ka) gf)%Z) by (clear - V;lia).
 pose proof (fired_middle ka _ _ _ _ _ _ gf ltac:(unfold ka,level;lia) J Y B F D) as M.
 pose proof (proj2 (train_scale n)) as Q. fold ka in Q.
 rewrite <- O.
 match goal with |- context [scene _ _ _ ?v _ _] =>
 destruct (pass_train n b _ _ _ _ _ Q M H A
   (ls (relayLeft ka N k i t l) (btoks Bs)) v r) as (dst & Run & _ & W) end.
 exists dst. split;[exact Run|]. exists rs,g,gf,u,x. exists Bs,rho,m,s,inc.
     exact (conj eq_refl (conj C (conj L (conj T (conj J (conj V (conj H (conj M W)))))))).
Qed.
