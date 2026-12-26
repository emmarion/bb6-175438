From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e20_asc lin3e9_unit lin3e9_inv lin3e20_carry lin3e222_child lin3e221_loop lin3e223_place lin3e223_eight lin3e224_cross lin3e38_fin lin3e224_rear lin3e34_tr lin3e227_relay lin3e227_upper lin3e228_loop lin3e229_hit lin3e229_facts lin3e229_test lin3e230_cost lin3e230_tight lin3e28_cert lin3e28_carry lin3e17_valb lin3e230_cross lin3e230_enter lin3e230_fire lin3e230_loop.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition measured ka x g rho m s inc :=
 fired ka x g rho m s inc /\ psi (FE (qHigh ka) tE) rho=heightU ka x.
Theorem fire_measured ka k d rs g gf s n G y :
 let st:lst:=(rs,bigSix ka,Some g,Some gf) in let P:=upperP ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 UpPre ka d st -> fits ka d st -> passesU ka k d st -> funded ka y st ->
 exists Bs rho m s2 inc,
 labelsU ka d rs s n Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s2 inc /\
 Z.of_nat y<=2*thirdGap P gf /\
 forall l Rt, upAt P l s n G (denZ P (zone ka st) Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+m)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros st P K T E H A (Y0 & Y5 & W) (D & U & B).
 destruct (cross_trail ka d rs g gf s n G K T E H A)
   as (Bs & a & b & rho & m & X & M & Z0 & O & J).
 destruct H as ([_ [_ Hg]] & _).
 destruct (mergeB_ok (S P) a b _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 set (c:=(2*P+3)%nat). set (q:=third ka).
 assert (Q:qHigh ka=S c) by (unfold qHigh,c,P;lia).
 assert (Q':(2*c+3)%nat=q) by (unfold q,third,c,P,Pnx;lia).
 assert (G4:Z.of_N (g-4)=Z.of_N g-4) by (clear - Hg;lia).
 set (x:=highLast ka d st).
 assert (C:certC c rho (g-4) (ka+5) (ka+6) k=true).
 { apply (certC_intro c (qHigh ka) rho (g-4) (hitValue P x (Z.of_N g)) _ _ _
     Q ltac:(unfold c;lia) I ltac:(clear - Hg;lia));[|exact Y0|exact Y5|exact W].
   rewrite J,G4. reflexivity. }
 destruct (certC_dec _ _ _ _ _ _ D C) as (ct & s2 & inc & HC & T2).
 fold P c in HC,T2. rewrite Q' in HC,T2.
 destruct (e20_carry_value _ _ _ _ _ _ _ _ _ HC T2) as (V & L).
 rewrite <- Q,J,G4 in V. rewrite G4 in L.
 exists Bs,rho,m,s2,inc. split;[exact Z0|]. split;[exact (proj1 X)|]. split.
 - split;[|exact J]. split;[exact T2|]. split;[exact O|]. split.
   + change (Z.of_nat 4) with 4 in V. rewrite Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V. exact V.
   + change (Z.of_nat 4) with 4 in L. refine (eq_trans L _). unfold c,P. ring.
 - split;[exact B|]. rewrite Q in M.
   exact (enter_child P s n G _ g gf Bs a b _ rho m ct s2 inc
      ltac:(pose proof (proj1 (lvk2_K ka K));unfold P,upperP;lia)
      X M Hg HC ltac:(unfold thirdGap in B |- *;fold P in B;clear - B;lia) U).
Qed.
Local Open Scope nat_scope.
Definition MeasuredAt ka N k i t l Rt st y dst :=
 let P:=upperP ka in let d:=balanceAt ka i t in
 exists rs g gf u x Bs rho m s2 inc,
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ measured ka (highLast ka d st) g rho m s2 inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 dst=upAt (Pnx P) (ls (relayLeft ka N k i t l) (btoks Bs)) s2 (inc+m)%N
   (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Theorem measured_loop n N k i t l Rt st c y w :
 let ka:=level n in let d:=balanceAt ka i t in
 Loop n N k i t l Rt st c -> fits ka d st -> passesU ka w d st -> funded ka y st ->
 exists dst, c -[tm]->+ dst /\ MeasuredAt ka N k i t l Rt st y dst.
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
 destruct (fire_measured ka w d rs g gf u x R y K T E P F W Y)
   as (Bs & rho & v & s2 & inc & Z0 & H & J & L0 & Run).
 specialize (Run (relayLeft ka N k i t l) Rt).
 unfold upAt at 1 in Run. unfold R in Run. rewrite Nat2N.id in Run.
 unfold ascent. rewrite upperSize. rewrite lin3d31_orbit.phiO_N in Run.
 eexists. split;[exact Run|].
 exists rs,g,gf,u,x. exists Bs,rho,v,s2,inc.
 exact (conj eq_refl (conj C (conj Z0 (conj H (conj J (conj L0 eq_refl)))))).
Qed.
