From BusyCoq Require Helper.
From L3 Require lin3e52_even.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3m2_ahalf lin3e292_choose lin3e292_end lin3e197_span lin3e293_walk lin3e624_vpaid lin3e605_split lin3e612_all lin3e366_train lin3e77_real lin3e476_step lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive suffixKind := Swept (one:bool) | DeathTrain | PlainB | FrozenV.
Definition suffix (s:suffixKind) p :=
 match s with
 | Swept one => right_at one p
 | DeathTrain => mk6 *> lin3e197_span.behind (S (S p)) 0 0inf
 | PlainB => fzB (S p) 0inf
 | FrozenV => lin3e52_even.fzV (S (S p)) 0inf
 end.
Definition nextKind s rho :=
 match s with
 | Swept one => if Nat.eqb rho (if one then 0 else 1) then DeathTrain
                 else if one then FrozenV else PlainB
 | DeathTrain => PlainB
 | PlainB => if Nat.even rho then DeathTrain else FrozenV
 | FrozenV => if Nat.even rho then PlainB else DeathTrain
 end.
Definition nextSize s p q rho :=
 let o:=negb (Nat.even rho) in
 match s with
 | Swept one =>
    let w:=farSize one p in
    if Nat.eqb rho (if one then 0 else 1) then w+q
    else if one then S ((if Nat.eqb rho 1 then p-2 else p-1)+q)
    else S (w+q)
 | DeathTrain => sizeD q p-2
 | PlainB => sizeAt o q p-2
 | FrozenV => if o then heightAt o q p-1 else heightAt o q p
 end.
Definition payBand p q v :=
 (p4 (p+q)<=Z.of_nat v<=8192*p4 (p+q))%Z.
Lemma swept_transition one p q rho :
 snd (exitRear one p q rho)=
 suffix (nextKind (Swept one) rho) (nextSize (Swept one) p q rho).
Proof.
 unfold exitRear,nextKind,nextSize. rewrite Nat.add_succ_r.
 destruct (Nat.eqb rho (if one then 0 else 1));[reflexivity|].
 destruct one;reflexivity.
Qed.
Lemma train_transition p q rho :
 WOv (sizeD q p) *> 0inf=suffix (nextKind DeathTrain rho) (nextSize DeathTrain p q rho).
Proof.
 cbn [suffix nextKind nextSize]. set (u:=sizeD q p).
 assert (H:2<=u) by (unfold u,sizeD;lia).
 replace u with (S (S (u-2))) at 1 by lia. apply WOv_fzB. lia.
Qed.
Lemma B_transition p q rho :
 let o:=negb (Nat.even rho) in
 afterWord o (sizeAt o q p)=suffix (nextKind PlainB rho) (nextSize PlainB p q rho).
Proof.
 unfold nextKind,nextSize. destruct (Nat.even rho);cbn [negb suffix afterWord];
  match goal with |- context[sizeAt ?o q p]=> replace (S (S (sizeAt o q p-2))) with (sizeAt o q p) by (unfold sizeAt,extent;lia) end;reflexivity.
Qed.
Lemma V_transition p q rho :
 let o:=negb (Nat.even rho) in
 vTail o (heightAt o q p)=suffix (nextKind FrozenV rho) (nextSize FrozenV p q rho).
Proof.
 unfold nextKind,nextSize. destruct (Nat.even rho);[reflexivity|].
 cbn [negb suffix vTail].
 replace (S (S (heightAt true q p-1))) with (S (heightAt true q p)) by (unfold heightAt;lia).
 reflexivity.
Qed.
