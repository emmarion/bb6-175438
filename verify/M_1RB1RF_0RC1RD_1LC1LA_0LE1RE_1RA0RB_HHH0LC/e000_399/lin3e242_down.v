From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e9_inv lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e240_size lin3e221_loop lin3e223_cycle lin3e224_rear lin3e230_cost lin3e235_resume lin3e237_amount lin3e238_cross lin3e239_point lin3e239_edge lin3e239_band lin3e242_exit lin3e241_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition fell4 n N k i t l rs y h r g tail dst :=
 let ka:=level n in let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 let q:=even4 ka in let p:=depositSize n in let D:=debt4 ka r h in let B:=mass4 ka r h in
 exists a gf u x Bs rho m s inc,
 st=(rsOf st,bigSix ka,Some a,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) a rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) r (Z.of_N (deposit s m inc)) /\
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 output4 q p D B g (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs))
    (btoks [deposit s m inc])) tail dst.
Theorem fall4 n N k i t l rs y h r g tail c :
 (32*p4 (odd4 n)<=Z.of_nat g)%Z ->
 stopped4 (level n) N k i t l rs y h r (keep3 n g tail) c ->
 exists dst, c -[tm]->+ dst /\ fell4 n N k i t l rs y h r g tail dst.
Proof.
 intros H (a & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & M & Y & J & Band & Ready & ->).
 unfold keep3. rewrite (proj2 (proj2 (deposit_scale n))).
 match goal with |- context [point _ _ _ ?left _] =>
   destruct (through4 _ _ _ _ g left tail (fourth_scale n) H Band Ready) as (dst & Run & Z0) end.
 exists dst. split;[exact Run|]. exists a. exists gf,u,x,Bs,rho,m. exists s. exists inc.
 exact (conj E (conj C (conj L (conj T (conj M (conj Y (conj J (conj Band Z0)))))))).
Qed.
