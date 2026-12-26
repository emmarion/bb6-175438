From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e126_foldz.
Import ListNotations.
From L3 Require Import lin3e683_rank lin3e111_conv lin3e213_train lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lval.
Definition atom (s:sst) (g:N) (t:sst) :=
 (-11*cash s<=delta s /\ Z.of_N g+delta t<=512*cash s)%Z.
Lemma rank_base k hd q I : (p4 q<=cash (k,hd,q,I))%Z.
Proof. apply compare_p4. unfold rank. lia. Qed.
Lemma atom_intro k hd q I g t :
 (-11*p4 q<=I /\ Z.of_N g+delta t<=512*p4 q)%Z ->
 atom (k,hd,q,I) g t.
Proof. pose proof (rank_base k hd q I). unfold atom. cbn [delta snd]. lia. Qed.
Ltac atom_cases H :=
 repeat (match type of H with
 | (if ?c then _ else _)=_ => destruct c eqn:?
 | (match ?c with _ => _ end)=_ => destruct c eqn:? end;try discriminate H);
 apply Some_inj in H;rewrite <- H;bools;cbv beta iota delta [delta snd];rewrite ?fourS;lia.
Lemma marker_atom s g t : valid s -> vmk s g=Some t -> atom s g t.
Proof.
 destruct s as [[[k hd] q] I]. intros A H.
 apply atom_intro. destruct (valid_bound _ _ _ _ A) as [U L].
 destruct A as (W & G & _ & _ & Ok & _). pose proof (p4_pos q).
 unfold vmk in H. cbv zeta in H.
 destruct hd as [|x [|y hd]];try discriminate Ok;destruct k;atom_cases H.
Qed.
Lemma end_atom s o g t : valid s -> vend s o g=Some t -> atom s g t.
Proof.
 destruct s as [[[k hd] q] I]. intros A H.
 apply atom_intro. destruct (valid_bound _ _ _ _ A) as [U L].
 destruct A as (W & G & _ & _ & Ok & _). pose proof (p4_pos q).
 unfold vend in H. cbv zeta in H.
 destruct hd as [|x [|y hd]];try discriminate Ok;destruct k,o;atom_cases H.
Qed.
Lemma endV_atom s g t : valid s -> vendV s g=Some t -> atom s g t.
Proof.
 destruct s as [[[k hd] q] I]. intros A H.
 apply atom_intro. destruct (valid_bound _ _ _ _ A) as [U L].
 destruct A as (W & G & _ & _ & Ok & _). pose proof (p4_pos q).
 unfold vendV in H. cbv zeta in H.
 destruct hd as [|x [|y hd]];try discriminate Ok;destruct k;try discriminate H;atom_cases H.
Qed.
