From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e237_amount.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e237_meet lin3e243_place lin3e223_cycle lin3e224_rear lin3e244_cap lin3e245_last lin3e245_test lin3e230_cost lin3e230_enter lin3e245_cross lin3e245_fund lin3e245_fire.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition FourthAt ka N k i t l Rt rs y d z a dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in let Q:=front3 ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let e:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc h hf Bs' rho' m' s' inc',
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka e (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka e st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) d (Z.of_N (deposit s m inc)) /\
 z=(rsOf z,topSix ka,Some h,Some hf) /\
 labels3 ka d (rsOf z) s (inc+m)%N Bs' /\ ge2 Bs' /\
 measured4 ka (frontLast ka d z) h rho' m' s' inc' /\
 (Z.of_nat a<=2*thirdGap Q hf)%Z /\
 dst=upAt (Pnx Q)
   (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs)) (btoks Bs'))
   s' (inc'+m')%N (Z.to_N (thirdGap Q hf)) (den Rt 0inf).
Theorem fourth_meet ka N k i t l Rt rs y d z a w c :
 3<=ka -> aligned3 ka d z -> fits3 ka d z -> passes3 ka w d z -> funded3 ka a z ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=d ->
 linked3 ka N k i t l (runsZ (front3 ka) (zone3 ka z) Rt) rs y c ->
 exists dst, c -[tm]->+ dst /\ FourthAt ka N k i t l Rt rs y d z a dst.
Proof.
 intros K H C P F B (g & gf & u & x & Bs & rho & m & s & inc & E & J & L & T & M & Y & D & ->).
 pose proof (eq_trans (proj1 (proj2 D)) B) as G. rewrite G in D.
 destruct z as [[[ss b] [h|]] [hf|]];try contradiction.
 assert (U:b=topSix ka) by exact (proj1 (proj2 (proj1 H))). subst b.
 destruct (fire_measured4 ka w d ss h hf s (inc+m)%N _ a K (proj1 (proj1 M)) G H C P F)
   as (Bs' & rho' & m' & s' & inc' & L' & T' & M' & Y' & Run).
 specialize (Run (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i)
   (thrice twoExtra t) l) (btoks Bs)) Rt).
 eexists. split;[exact Run|].
 exists g,gf,u,x. exists Bs,rho,m,s,inc. exists h,hf,Bs',rho'. exists m',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[reflexivity|].
 exact (conj L' (conj T' (conj M' (conj Y' eq_refl)))).
Qed.
