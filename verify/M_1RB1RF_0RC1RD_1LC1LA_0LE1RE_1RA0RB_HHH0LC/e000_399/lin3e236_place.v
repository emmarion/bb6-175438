From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e12_place lin3e20_asc lin3e221_loop lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e224_rear lin3e42_fast lin3e227_relay lin3e38_up lin3e229_facts lin3e229_test lin3e230_cost lin3e230_fire lin3e230_cross lin3e230_loop lin3e34_tr lin3e236_measure lin3e12_ret lin3e236_deposit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition out3 ka h Rt:=trRuns (dtr (front3 ka)) (endRuns (N.of_nat h) Rt).
Definition ret3 ka:=N.of_nat (6*Lp (front3 ka)+2).
Definition placed3 ka N k i t l Rt st z dst:=
 let P:=upperP ka in let d:=balanceAt ka i t in
 exists g gf u x Bs rho m s inc h,
 let a:=deposit s m inc in
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\ measured ka (highLast ka d st) g rho m s inc /\
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (B0of P (M2K ka)<=Z.of_N (a-2))%Z /\
 (p4 z<=3*Z.of_nat h)%Z /\
 (Z.of_nat h=thirdGap P gf-upperCost (front3 ka) s)%Z /\
 dst=Walk (relayLeft ka N k i t l) (a::Bs) (ret3 ka) (out3 ka h Rt).
Theorem place3 n N k i t l Rt st y c w z :
 let ka:=level n in
 front3 ka+5<=z -> (p4 z<=Z.of_nat y)%Z ->
 passesU ka w (balanceAt ka i t) st ->
 MeasuredAt ka N k i t l Rt st y c ->
 exists dst, c -[tm]->+ dst /\ placed3 ka N k i t l Rt st z dst.
Proof.
 intros ka D Y B (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & F & H & ->).
 subst st. set (st:=(rs,bigSix ka,Some g,Some gf)) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (deposit_room n _ _ _ _ _ _ (proj1 F) (proj1 (proj2 B))) as (A & _ & R).
 set (p:=front3 ka) in *. set (G:=Z.to_N (thirdGap (upperP ka) gf)) in *.
 assert (U:(Z.of_nat (N.to_nat G)=thirdGap (upperP ka) gf)%Z) by (unfold G;lia).
 assert (Reg:RegSz p) by exact (proj2 (proj2 (regA_PL ka 1 K))).
 destruct (enough_upper p s (N.to_nat G) z Reg (proj1 (proj1 F)) D ltac:(lia)) as (M & J & P).
 rewrite N2Nat.id in P. rewrite U in J.
 pose proof (end_run (relayLeft ka N k i t l) _ _ _ _ _ _ _ _ _
   (End_place Bs p s (inc+m)%N G _ Rt ltac:(pose proof (proj1 Reg);lia) P) T) as X.
 eexists. split;[exact (proj1 X)|].
 exists g. exists gf,u,x,Bs,rho,m. exists s. exists inc. eexists.
 exact (conj eq_refl (conj C (conj L (conj T (conj F
    (conj A (conj R (conj M (conj J eq_refl))))))))).
Qed.
