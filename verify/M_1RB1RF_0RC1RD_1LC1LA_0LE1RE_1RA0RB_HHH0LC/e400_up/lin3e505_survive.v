From L3 Require lin3e223_place lin3e257_forget lin3e259_index lin3e38_fin lin3e502_date lin3e503_direct lin3e503_land lin3e504_age lin3e504_hist lin3e504_update lin3e505_clock lin3e505_pay lin3e505_turn.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_land lin3e503_direct lin3e504_hist lin3e504_update lin3e223_place lin3e38_fin lin3e257_forget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_pay lin3e502_date lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_turn lin3e505_clock lin3e504_age.
Local Open Scope nat_scope.
Definition atAge ka Q d := aged ka (Q-d) (due ka d).
Definition oldTests ka Q :=
 forall d, d<first_date ka -> d<=Q<=2*d+1 ->
 full_land (upperP ka) (Z.to_N (atAge ka Q d)) /\
 (Q=2*d+1 -> merge_test (upperP ka) (D02K ka) (atAge ka Q d)).
Lemma written_exit ka Q j : 6<=ka -> j<=Q ->
 exitPay ka Q j=atAge ka Q (Q-j).
Proof.
 intros K J. rewrite <-mark_out by exact K. unfold mark. rewrite written_value by lia.
 unfold old,atAge. replace (Q-(Q-j)) with j by lia.
 replace (S Q-S j) with (Q-j) by lia. reflexivity.
Qed.
Lemma present Q d : d<=Q -> (Q-d<=markerAt 2 Q <-> Q<=2*d+1).
Proof.
 intro H. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). unfold markerAt. lia.
Qed.
Lemma last_date Q G a b m :
 ordinary Q (m,G,a,b) ->
 (forall d, Q=2*d+1 <-> (exists g, a=Some g) /\ d=Q-m).
Proof.
 intros [P D] d. unfold phaseR,clockAt in P. unfold markers,markerAt in D.
 pose proof (Nat.div_mod Q 4 ltac:(lia)). pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)).
 destruct a as [g|],b;split.
 all: try (intros [[x E] F]; first [discriminate|lia]).
 all: intro Hs;try lia.
 all: split;[eauto|lia].
Qed.
Theorem old_exact ka Q v : 6<=ka -> ordinary Q v ->
 (legacy ka Q v <-> oldTests ka Q).
Proof.
 destruct v as [[[m G] a] b]. intros K O.
 pose proof (old_enough Q _ O) as B. change (m<=Q) in B.
 pose proof (proj2 O) as L. change (m=markerAt 2 Q) in L.
 split.
 - intros [A R] d D [I J].
   assert (M:Q-d<=m) by (rewrite L;apply (proj2 (present Q d I));exact J).
   replace (atAge ka Q d) with (exitPay ka Q (Q-d)) by
     (rewrite written_exit by lia;replace (Q-(Q-d)) with d by lia;reflexivity).
   split;[apply A;lia|]. intro H.
   destruct (proj1 (last_date Q G a b m O d) H) as ([g E] & F).
   subst a. replace (Q-d) with m by lia. apply R. lia.
 - intros A. split.
   + intros j J T. rewrite written_exit by lia. assert (E:Q-j<=Q<=2*(Q-j)+1) by
      (split;[lia|apply (proj1 (present Q (Q-j) ltac:(lia)));lia]).
     exact (proj1 (A (Q-j) ltac:(lia) E)).
   + destruct a as [g|];[|exact I]. intro T. rewrite written_exit by lia.
     assert (Y:Q=2*(Q-m)+1) by
      (apply (proj2 (last_date Q G (Some g) b m O (Q-m)));split;[eauto|reflexivity]).
     exact (proj2 (A (Q-m) ltac:(lia) ltac:(lia)) Y).
Qed.
