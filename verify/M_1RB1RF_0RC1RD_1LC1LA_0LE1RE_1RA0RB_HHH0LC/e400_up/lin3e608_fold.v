From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e476_step lin3e93_sweep lin3e502_close lin3e123_tg lin3e206_toll lin3e91_sweep lin3e96_ind lin3e107_cfold lin3e608_map lin3e213_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition counted m s W G n obj :=
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition mass s W G n len := n+clS s W+N.to_nat G+len.
Inductive foldGate (m:nat) : bool -> nat -> nat -> Z -> Q*tape -> Prop :=
| toMarker q s W G n obj len h I :
 reserve_fits m false q -> Rep s W G -> StepOKC s obj len (KV,[h],q,I) ->
 h<=1 -> (12*Z.of_nat q+3<=I+Z.of_nat h*p4 (S q))%Z ->
 (credit m+3*p4 (reserve_at false q)<=
  Z.of_nat (mass s W G n len)+I+p4 (S q)-4*Z.of_nat q-1)%Z ->
 foldGate m false q (mass s W G n len) I (counted m s W G n obj)
| toFrozen q s W G n obj len c r I :
 reserve_fits m true q -> Rep s W G -> StepOKC s obj len (K1,[],q,I) ->
 Nat.odd m=true -> 64<=q -> (1<=c)%Z ->
 (credit m+12*Z.of_nat q+12<=p4 (q-17))%Z ->
 fitsT (K1,[],q,I) ((K1,0,q,r),c) ->
 foldGate m true q (mass s W G n len) I (counted m s W G n obj).
Lemma marker_digit c q t :
 (Z.of_N (aO 1 c)=t+p4 (S q)-4*Z.of_nat q-1)%Z ->
 chargeDigit (Z.of_N c)=chargeDigit t.
Proof.
 unfold chargeDigit,aO. rewrite fourS. intro E.
 rewrite N2Z.inj_add in E. change (Z.of_N (4+3*1)) with 7%Z in E. f_equal. lia.
Qed.
