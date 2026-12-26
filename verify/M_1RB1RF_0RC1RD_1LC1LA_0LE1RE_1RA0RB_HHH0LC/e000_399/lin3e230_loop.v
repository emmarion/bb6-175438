From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e20_asc lin3e9_unit lin3e9_inv lin3e222_child lin3e221_blocks lin3e221_loop lin3e223_place lin3e223_eight lin3e224_cross lin3e224_rear lin3e227_relay lin3e228_loop lin3e229_facts lin3e229_test lin3e230_cost lin3e230_tight lin3e230_cross lin3e230_enter lin3e230_fire.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition relayLeft ka N k i t l :=
 ls (pending ka N k l) (btoks (blocks ka (nextEight i+6) (twoExtra (twoExtra t)))).
Definition ThirdAt ka N k i t l Rt st y dst :=
 let P:=upperP ka in let d:=balanceAt ka i t in
 exists rs g gf u x Bs rho m s2 inc,
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ fired ka (highLast ka d st) g rho m s2 inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 dst=upAt (Pnx P) (ls (relayLeft ka N k i t l) (btoks Bs)) s2 (inc+m)%N
   (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Theorem fire_loop n N k i t l Rt st c y w :
 let ka:=level n in let d:=balanceAt ka i t in
 Loop n N k i t l Rt st c -> fits ka d st -> passesU ka w d st -> funded ka y st ->
 exists dst, c -[tm]->+ dst /\ ThirdAt ka N k i t l Rt st y dst.
Proof.
 intros ka d (P & _ & _ & _ & G & A & s & m & u & x & B & C & ->) F W Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct st as [[[rs L] [g|]] [gf|]];try contradiction.
 assert (EL:L=bigSix ka) by exact (proj1 (proj2 (proj1 P))). subst L.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=d)%Z).
 { unfold R,gap,d. fold ka in D. lia. }
 destruct (fire ka w d rs g gf u x R y K T E P F W Y)
   as (Bs & rho & v & s2 & inc & Z0 & H & J & L0 & Run).
 specialize (Run (relayLeft ka N k i t l) Rt).
 unfold upAt at 1 in Run. unfold R in Run. rewrite Nat2N.id in Run.
 unfold ascent. rewrite upperSize. rewrite lin3d31_orbit.phiO_N in Run.
 eexists. split;[exact Run|].
 exists rs,g,gf,u,x. exists Bs,rho,v,s2,inc.
 exact (conj eq_refl (conj C (conj Z0 (conj H (conj J (conj L0 eq_refl)))))).
Qed.
