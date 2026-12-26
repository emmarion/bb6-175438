From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e583_block lin3e583_pass lin3h53_stack.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e42_fast.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowFund := lin3e570_row.rowFund.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation routeActions := lin3e583_pass.routeActions.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Open Scope nat_scope.
Lemma actions_ext P (f f':nat->Z) q : (forall i, f i=f' i) -> forall u a p z b e w,
 routeActions P f u q a p z b e w -> routeActions P f' u q a p z b e w.
Proof.
 intro E. induction q as [|q IH];intros u a p z b e w H;[exact H|].
 destruct H as (h & i & v & A & Y). exists h,i,v. rewrite <-(E u). exact (conj A (IH _ _ _ _ _ _ _ Y)).
Qed.
Fixpoint tcnt (l:rowsT) (qs:list nat) : nat :=
 match l with [] => 0 | _::l' => 4*tcnt l' (tl qs)+hd 0 qs end.
Fixpoint tieOK (l:rowsT) (qs:list nat) (P:nat) (g:nat->Z) (u:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' =>
    P=dP d /\ u=thirdDate h /\ (forall i, g i=rowIn d r i) /\ RegA (dP d) /\
    (forall i, i<=h+tcnt l' (tl qs) -> routePaid d r i) /\ hd 0 qs<=3 /\
    (forall v, thirdDate (h+tcnt l' (tl qs))<=v<thirdDate (h+tcnt l' (tl qs))+hd 0 qs -> rowFund d r v) /\
    tieOK l' (tl qs) (Pnx (dP d)) (childClock d r) h
 end.
Lemma stack_split (l1:rowsT) : forall l2 z t, stackOver (l1++l2) z t -> exists y, stackOver l1 z y /\ stackOver l2 y t.
Proof.
 induction l1 as [|[[d r] h] l1 IH];intros l2 z t St.
 - exists z. split;[reflexivity|exact St].
 - destruct St as (y & O & St). destruct (IH _ _ _ St) as (y2 & S1 & S2). exists y2. split;[exists y;exact (conj O S1)|exact S2].
Qed.
Local Opaque lin3h22_values.amountAt.
