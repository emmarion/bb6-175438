From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e190_merge lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e20_asc lin3e221_loop lin3e223_place lin3e224_cross lin3e224_rear lin3e227_relay lin3e229_facts lin3e230_cost lin3e230_cross lin3e230_fire lin3e234_scale lin3e234_paid lin3e234_fall lin3e233_pass lin3e233_middle lin3e234_down lin3e233_pass3 lin3e230_loop lin3e233_word lin3e232_odd lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition overState n N k i t l st y b r dst :=
 let ka:=level n in let P:=upperP ka in let d:=balanceAt ka i t in
 let q:=third ka in let p:=span3 n in let F:=FO q t1 in
 exists rs g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in let h:=N.to_nat G in
 let U:=offset F s h in let j:=stopAt F U in let z:=remGap F U in
 let B:=mass F s (N.to_nat (inc+m)) h in
 let I:=atOdd q s G in let l':=relayLeft ka N k i t l in
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ fired ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\ oddHit q j z (shortOdd q s G) /\
 middle q I /\
 exists a X amount,
 let tail:=evenRemain n I b in let f:=even3 n in
 Rep (firstOdd q I) X (N.of_nat z) /\
 amount=(B-(cellsFN F j+z))+clS (firstOdd q I) X+z+olen1 (lastObj p (paid3 n))+(b-paid3 n) /\
 (Z.of_N a=5+Z.of_nat amount+evenValue n I b+lin3e190_merge.bias [] f tE)%Z /\
 (2<=a)%N /\ (8*p4 f<=Z.of_nat tail)%Z /\
 dst=overflow3 l' Bs f a tail r.
Theorem swept_down n N k i t l st y b r c :
 (16*p4 (even3 n)<=Z.of_nat b)%Z ->
 swept3 n N k i t l st y (paid3 n) (far3 n b r) c ->
 exists dst, c -[tm]->+ dst /\ overState n N k i t l st y b r dst.
Proof.
 intros R (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & J & V & H & M &
   W & Z & v & X & A & P & -> & Mass).
 destruct (down3 n _ b W Z v M R P (relayLeft (level n) N k i t l) Bs r)
   as (a & a0 & G & Y & Run).
 eexists. split;[exact Run|]. exists rs,g,gf,u,x. exists Bs,rho,m,s,inc. cbv zeta.
 split;[exact E|]. split;[exact C|]. split;[exact L|]. split;[exact T|].
 split;[exact J|]. split;[exact V|]. split;[exact H|]. split;[exact M|].
 exists a,X,(full KE [] W v (N.to_nat Z+(b-paid3 n))). cbv zeta.
 split;[exact A|]. split;[|exact (conj Y (conj a0 (conj G eq_refl)))].
 unfold full. rewrite Nat.add_assoc. rewrite <- Mass. reflexivity.
Qed.
