From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e583_block lin3h12_route lin3h42_rect lin3h50_bridge lin3h50_lift.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h12_route lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h42_rect lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h50_bridge lin3h50_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Definition rowsT := list (ldat*Z*nat).
Definition botP (l:rowsT) (P0:nat) : nat := match l with [] => P0 | (d,_,_)::_ => dP d end.
Definition botF (l:rowsT) (f0:nat->Z) : nat->Z := match l with [] => f0 | (d,r,_)::_ => rowIn d r end.
Definition botU (l:rowsT) (u0:nat) : nat := match l with [] => u0 | (_,_,h)::_ => thirdDate h end.
Fixpoint cnt (l:rowsT) (q:nat) : nat := match l with [] => q | _::l' => 4*cnt l' q end.
Fixpoint linked (l:rowsT) (P0:nat) (f0:nat->Z) (u0 q:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' => RegA (dP d) /\ (forall i, i<=h+cnt l' q -> routePaid d r i) /\ botP l' P0=Pnx (dP d) /\
    (forall i, i<cnt l' q -> botF l' f0 (botU l' u0+i)=childClock d r (h+i)) /\ linked l' P0 f0 u0 q
 end.
Fixpoint stackOver (l:rowsT) (z t:list lev) : Prop :=
 match l with
 | [] => z=t
 | (d,r,h)::l' => exists y, overRow d r h z y /\ stackOver l' y t
 end.
Fixpoint moved (l:rowsT) (q:nat) : rowsT :=
 match l with [] => [] | (d,r,h)::l' => (d,r,h+cnt l' q)::moved l' q end.
Lemma actions_shiftD P f f' k : forall u u' a s g z b e h w,
 (forall i, i<k -> f (u+i)=f' (u'+i)) ->
 routeActionsD P f u k a s g z b e h w -> routeActionsD P f' u' k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u u' a s g z b e h w E T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 pose proof (E 0 ltac:(lia)) as E0. rewrite !Nat.add_0_r in E0. rewrite <-E0. split;[exact St|].
 apply (IH (S u));[|exact T]. intros i Hi. pose proof (E (S i) ltac:(lia)) as Ei.
 replace (S u+i) with (u+S i) by lia. replace (S u'+i) with (u'+S i) by lia. exact Ei.
Qed.
Theorem stack_chainD (l:rowsT) : forall P0 f0 u0 q z t a p y b e g v,
 linked l P0 f0 u0 q -> stackOver l z t -> routeActionsD P0 f0 u0 q a p y t b e g v ->
 exists w, routeActionsD (botP l P0) (botF l f0) (botU l u0) (cnt l q) a p y z b e g w /\ stackOver (moved l q) w v.
Proof.
 induction l as [|[[d r] h] l IH];intros P0 f0 u0 q z t a p y b e g v Lk St T.
 - cbn in St. subst z. exists v. split;[exact T|reflexivity].
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   destruct (IH P0 f0 u0 q y0 t a p y b e g v Lk St T) as (w1 & A & St1).
   rewrite EP in A.
   pose proof (actions_shiftD _ _ (childClock d r) _ _ h _ _ _ _ _ _ _ _ Ein A) as A'.
   destruct (route_chainD d r h (cnt l q) z y0 a p y b e g w1 RA Pay O A') as (w & B & O').
   exists w. split;[exact B|]. exists w1. exact (conj O' St1).
Qed.
Lemma cnt_len (l:rowsT) q : cnt l q=4^length l*q.
Proof. induction l as [|x l IH];cbn [cnt length];[cbn;lia|]. rewrite IH,Nat.pow_succ_r'. lia. Qed.
Lemma rect_paidN e W x U K m : lin3h42_rect.rowRect e W x U K -> 8+4*m<=U -> 4+2*m<=K ->
 forall i, i<=m -> routePaid e (x 0) i.
Proof. intros R HU HK i Hi. exact (lin3h50_bridge.rect_paid e W x U K R i ltac:(lia) ltac:(lia)). Qed.
