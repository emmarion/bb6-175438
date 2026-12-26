From BusyCoq Require Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e221_loop lin3e203_ret lin3e359_return lin3e25_body lin3r_round lin3e368_opening lin3e9_unit lin3e245_fire lin3e380_budget lin3e9_inv lin3e251_action lin3e251_deposit lin3e253_space.
Import ListNotations.
From L3 Require Import lin3e252_class lin3e306_gap lin3e306_contact lin3e20_zone lin3e385_gap lin3e371_end lin3e386_fund lin3e386_row lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition recovered n v h f tail next :=
 let ka:=level n in let P:=front4 ka in let q:=highQ n in
 let p:=exitHeight n in let e:=returnSize n in
 let d:=deficit P v h in let B:=contact_mass P v h in
 exists y b R,
 next=runsZ P (zone4 ka (row4 y)) R /\
 hitData ka v h /\ pre4 ka (row4 y) /\
 mk6 *> trainE e b tail=den R 0inf /\
 (p4 (S e)<=Z.of_nat y /\ Z.of_nat y=endToken q p d B /\
  Z.of_nat f-power e<=Z.of_nat b /\ Z.of_nat b=Z.of_nat f-debtR e (endValue q p d))%Z.
Theorem pass_train n v h R f tail s m G :
 let ka:=level n in let P:=front4 ka in let p:=exitHeight n in
 branch n=false -> Fin tail -> paidGap n h -> allows4 ka v ->
 mk6 *> end_train p f tail=den R 0inf ->
 (power (returnSize n)<=Z.of_nat f)%Z ->
 (s<=2*LpN (fourthSize ka))%N ->
 (Z.of_N G-Z.of_N (bOf (fourthSize ka) s)=v)%Z ->
 exists next, recovered n v h f tail next /\ accepts4 ka s m G (stored4 ka h R) next.
Proof.
 intros ka P p Br F Gap Ok Rear Paid U E.
 pose proof (stored_contact n v h 0inf s m G R Gap Ok U E) as (Info & _).
 set (q:=highQ n). set (d:=deficit P v h). set (B:=contact_mass P v h).
 set (e:=returnSize n) in *.
 destruct (high_scale n Br) as (Min & Scale).
 pose proof (train_stop q p d B) as Stop.
 destruct (Stop 0inf f tail Min Scale (proj1 Info) (proj2 Info) Paid)
   as (y & b & (Price & Val & Left & Bill) & _).
 destruct (fresh4_ready n y Price) as (Y & Pre).
 destruct (walk_back4 ka y b tail e F Y) as (T & Suffix & Walk0).
 exists (runsZ P (zone4 ka (row4 y)) T). split.
 - exists y,b,T. exact (conj eq_refl (conj Info (conj Pre (conj Suffix
     (conj Price (conj Val (conj Left Bill))))))).
 - intros l Bs Ge.
   set (a:=ls l (btoks Bs)). set (x:=bigToken s m).
   pose proof (proj2 (stored_contact n v h a s m G R Gap Ok U E)) as Path.
   destruct (Stop (ls a (btoks [x])) f tail Min Scale (proj1 Info) (proj2 Info) Paid)
     as (y' & b' & (_ & Val' & _ & Bill') & Run).
   assert (Ey:y'=y) by (apply Nat2Z.inj;rewrite Val';symmetry;exact Val).
   assert (Eb:b'=b) by (apply Nat2Z.inj;rewrite Bill';symmetry;exact Bill).
   subst y' b'. rewrite Rear in Run.
   destruct (Walk0 l Bs x ltac:(unfold x,bigToken;lia))
      as (extra & z & T0 & A & X & Eq & W).
   exists extra,z,T0. split;[exact A|]. split;[exact X|]. split;[exact Eq|].
   rewrite <-W. exact (progress_evstep_trans _ _ _ _ Path Run).
Qed.
