From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3e9_inv lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e236_back lin3e237_amount lin3e230_cost lin3e223_cycle lin3e224_rear.
Import ListNotations.
From L3 Require Import lin3e237_meet lin3e238_guard lin3e238_cross lin3e238_down.
Local Open Scope nat_scope.
Definition at4 ka N k i t l Rt rs y h r dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc rho4 m4,
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) r (Z.of_N (deposit s m inc)) /\
 (rho4<LpN (even4 ka))%N /\ merged4 ka r rho4 m4 /\
 dst=down4 ka (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs))
    (btoks [deposit s m inc])) rho4 m4 h Rt.
Theorem linked_merge ka N k i t l Rt rs y h r c :
 (3<=ka)%nat -> 4100<=h -> allows3 ka r ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=r ->
 linked3 ka N k i t l (stored3 ka h Rt) rs y c ->
 exists dst, c -[tm]->+ dst /\ at4 ka N k i t l Rt rs y h r dst.
Proof.
 intros K H F B (g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & M & Y & J & ->).
 pose proof (eq_trans (proj1 (proj2 J)) B) as G.
 rewrite G in J.
 destruct (descend3 ka r s (inc+m)%N _ h Rt
  (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i) (thrice twoExtra t) l) (btoks Bs))
  K (proj1 (proj1 M)) G F H) as (a & b & R & W & Run).
 eexists. split;[exact Run|]. exists g. exists gf,u,x,Bs,rho,m. exists s. exists inc,a,b.
 exact (conj E (conj C (conj L (conj T (conj M (conj Y (conj J (conj R (conj W eq_refl))))))))).
Qed.
