From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e126_foldz lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rank (s:sst) :=
 let '(k,_,q,_):=s in q+match k with KV=>0 | _=>2 end.
Ltac price_branches H :=
 repeat (match type of H with
 | (if ?c then _ else _)=_ => destruct c
 | (match ?c with _ => _ end)=_ => destruct c end;try discriminate H);
 injection H as <-;cbn [rank];lia.
Lemma marker_rank s h t :
 vmk s h=Some t -> rank s+1<=rank t<=rank s+2.
Proof.
 destruct s as [[[k hd] q] I]. unfold vmk. cbv zeta. intro H.
 destruct k;destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma train_rank hs : forall s t,vtrain s hs=Some t ->
 rank s+length hs<=rank t<=rank s+2*length hs.
Proof.
 induction hs as [|h hs IH];intros s t H;cbn [vtrain] in H.
 - injection H as <-. cbn [length]. lia.
 - destruct (vmk s h) as [u|] eqn:B;[|discriminate].
   pose proof (marker_rank _ _ _ B). pose proof (IH _ _ H). cbn [length]. lia.
Qed.
Lemma end_rank s o g t :
 vend s o g=Some t -> rank s+1<=rank t<=rank s+3.
Proof.
 destruct s as [[[k hd] q] I]. unfold vend. cbv zeta. intro H.
 destruct k,o;destruct hd as [|x [|y hd]];price_branches H.
Qed.
Lemma v_end_rank s g t :
 vendV s g=Some t -> rank s+1<=rank t<=rank s+3.
Proof.
 destruct s as [[[k hd] q] I]. unfold vendV. cbv zeta. intro H.
 destruct k;destruct hd as [|x [|y hd]];try discriminate H;price_branches H.
Qed.
