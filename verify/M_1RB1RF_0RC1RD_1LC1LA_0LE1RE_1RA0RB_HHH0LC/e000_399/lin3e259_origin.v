From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_cyc lin3e27_geo lin3e227_upper lin3e237_value lin3e257_exit lin3e27_law lin3e16_child lin3e257_gate lin3e39_link lin3e257_forget.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition undoR d r := (r-dkap d)/dlam d.
Definition priorR d a := Nat.iter a (undoR d).
Definition priorN (a n:nat) := (n-(a+1)/2)%nat.
Definition originLast d a n r := outR d (undoR d (priorR d a r)) (priorN a n -1)%nat.
Definition income d :=
 let P:=dP d in
 EXG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
    (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
    (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition originG d x :=
 let L0:=lamNext (dlam d) in
 Z.to_N (4+((income d 1-income d 0)*(x-tauG (dlam d) (dkap d))+L0*income d 0)/(L0*15)).
Lemma undo_scale d r : LvD d -> undoR d (scaleR d r)=r.
Proof.
 intro D. unfold undoR,scaleR,scG. apply exact_quotient;[pose proof (proj1 (proj2 D));lia|ring].
Qed.
Lemma base_last d rs G r :
 LvD d -> rs<>[] -> InvLd d (rs,G,None,None) -> Firstd d r rs ->
 originLast d O (length rs) r=last rs 0.
Proof.
 intros D N (( _ & _ & Geo & _) & _) (_ & _ & E).
 destruct rs as [|x tl];[contradiction|].
 change (dlam d*x+dkap d) with (scaleR d x) in E. rewrite E.
 unfold originLast. change (priorR d O (scaleR d x)) with (scaleR d x).
 rewrite undo_scale by exact D.
 replace (priorN O (length (x::tl))-1)%nat with (length tl) by (unfold priorN;cbn;lia).
 symmetry. exact (exit_value _ _ _ _ (proj1 (proj2 D)) Geo).
Qed.
Definition linked0 d e :=
 lin3e39_cyc.LinkI (dP d) (dlam d) (dkap d) (dh e) (dc e) (dlo e).
Local Opaque KR OGc PEc CD FF.
Lemma recover_G d e rs G u :
 LvD d -> linked0 d e rs G u -> originG d (last rs 0)=G.
Proof.
 intros D (S0a & _).
 set (x:=last rs 0) in *.
 set (L0:=lamNext (dlam d)).
 change (L0*15*(Z.of_N G-4)=
    (income d 1-income d 0)*(x-tauG (dlam d) (dkap d))+L0*income d 0) in S0a.
 assert (A:0<L0).
 { unfold L0,lamNext. apply Z.pow_pos_nonneg;[|lia].
   pose proof (proj1 (proj2 D)). unfold muL. nia. }
 unfold originG. fold L0. rewrite <-S0a.
 rewrite (exact_quotient _ (L0*15) (Z.of_N G-4) ltac:(lia) eq_refl).
 replace (4+(Z.of_N G-4)) with (Z.of_N G) by lia. apply N2Z.id.
Qed.
Definition linkPhi d :=
 let P:=dP d in let q:=(2*S P+2)%nat in
 phiG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
   (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
   (psi (FE q tE) 0) (Z.of_nat (lin3m2_ahalf.cOv q))
   (CD P) (FF (pc3 P)) (phi3 P 0) (final3 P)
   (Z.of_nat (debc (pc3 P))+U16' P).
Definition incoming d a n r :=
 let x:=originLast d a n r in (15*Z.of_N (originG d x)+linkPhi d x)/15.
Definition recover d a n r :=
 let x:=originLast d a n r in
 snd (atR d a (priorR d a r,(priorN a n,originG d x,None,None))).
Lemma recover_initial d e rs G u r :
 LvD d -> rs<>[] -> InvLd d (rs,G,None,None) -> Firstd d r rs ->
 linked0 d e rs G u ->
 recover d O (length rs) r=(length rs,G,None,None) /\ incoming d O (length rs) r=u.
Proof.
 intros D N H F B. unfold recover,incoming. rewrite (base_last d rs G r D N H F),
   (recover_G _ _ _ _ _ D B).
 split.
 - replace (priorN O (length rs)) with (length rs) by (unfold priorN;cbn;lia). reflexivity.
 - apply exact_quotient;[lia|exact (proj1 (proj2 B))].
Qed.
