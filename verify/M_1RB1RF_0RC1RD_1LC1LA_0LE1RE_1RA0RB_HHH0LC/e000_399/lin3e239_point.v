From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e238_guard lin3e238_cross lin3e239_band lin3e239_edge lin3e238_merge lin3e237_amount lin3e230_cost lin3e224_rear lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition stopped4 ka N k i t l rs y h r tail dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 let q:=even4 ka in let D:=debt4 ka r h in let B:=mass4 ka r h in
 exists g gf u x Bs rho m s inc,
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) r (Z.of_N (deposit s m inc)) /\
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D B /\
 dst=point q D B (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs))
    (btoks [deposit s m inc])) tail.
Theorem stop4 ka N k i t l Rt rs y h r c tail :
 3<=ka -> allows3 ka r -> 4<=h -> (2*Z.of_nat h<=p4 (even4 ka))%Z ->
 tail=den Rt 0inf -> at4 ka N k i t l Rt rs y h r c ->
 exists dst, c -[tm]->* dst /\ stopped4 ka N k i t l rs y h r tail dst.
Proof.
 intros K F H V -> (g & gf & u & x & Bs & rho & m & s & inc & a & b &
  E & C & L & T & M & Y & J & A & U & ->).
 destruct (fourth_contact ka r a b h Rt
    (ls (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i) (thrice twoExtra t) l)
    (btoks Bs)) (btoks [deposit s m inc])) K F H V A U) as (Band & Ready & Run).
 eexists. split;[exact Run|]. exists g. exists gf,u,x,Bs,rho,m. exists s. exists inc.
 exact (conj E (conj C (conj L (conj T (conj M (conj Y (conj J (conj Band (conj Ready eq_refl))))))))).
Qed.
