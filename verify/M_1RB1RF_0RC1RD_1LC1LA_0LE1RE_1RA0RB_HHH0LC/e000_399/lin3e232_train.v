From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e190_merge lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e20_asc lin3e9_inv lin3e223_place lin3e224_cross lin3e224_rear lin3e227_relay lin3e229_facts lin3e229_test lin3e230_cost lin3e230_cross lin3e230_fire lin3e232_psi lin3e232_short lin3e232_odd lin3e230_loop lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition thirdStop ka N k i t l Rt st y dst :=
 let P:=upperP ka in let d:=balanceAt ka i t in let F:=FO (third ka) t1 in
 exists rs g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in let h:=N.to_nat G in
 let U:=offset F s h in let j:=stopAt F U in let z:=remGap F U in
 let B:=mass F s (N.to_nat (inc+m)) h in
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ fired ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 oddHit (third ka) j z (shortOdd (third ka) s G) /\
 dst=scene F j (ls (relayLeft ka N k i t l) (btoks Bs)) (B-(cellsFN F j+z)) z (den Rt 0inf).
Theorem at_train ka N k i t l Rt st y c w :
 3<=ka -> passesU ka w (balanceAt ka i t) st -> tooShort ka st ->
 ThirdAt ka N k i t l Rt st y c ->
 exists dst, c -[tm]->* dst /\ thirdStop ka N k i t l Rt st y dst.
Proof.
 intros K W H (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & J & V & ->).
 subst st. destruct W as (_ & B & _).
 pose proof (fired_large _ _ _ _ _ _ _ K J B) as P.
 change (2*thirdGap (upperP ka) gf<p4 (third ka))%Z in H.
 assert (D:(Z.of_N (Z.to_N (thirdGap (upperP ka) gf))<psi (FO (third ka) tE) s)%Z).
 { rewrite Z2N.id by (clear - V;lia). clear - H P. lia. }
 destruct (stop_odd (Pnx (upperP ka)) s (inc+m)%N _ (proj1 J) D) as (A & Run).
 specialize (Run (ls (relayLeft ka N k i t l) (btoks Bs)) (den Rt 0inf)).
 eexists. split;[exact Run|].
 exists rs,g,gf,u,x. exists Bs,rho,m,s,inc. cbv zeta.
 exact (conj eq_refl (conj C (conj L (conj T (conj J (conj V (conj A eq_refl))))))).
Qed.
