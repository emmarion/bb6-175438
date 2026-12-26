From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e227_relay lin3e228_free lin3e228_loop lin3e255_tick lin3e257_measured lin3e259_block lin3e263_rule lin3e283_age lin3e283_test lin3e285_index lin3e287_test lin3e287_feed lin3e287_orbit lin3e289_top lin3e289_lower lin3e374_dates.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma no_birth h (D:nat->ldat) e z Q q i :
 synced h z Q q -> i<q ->
 appendRow (D 0::row_tail h D) e z (Q+i)=[].
Proof.
 revert D z Q q i. induction h as [|h IH];intros D z Q q i S0 H.
 - cbn [appendRow]. rewrite before_hit by (cbn [synced] in S0;lia). reflexivity.
 - destruct S0 as [L R]. change ((if fullAt (Q+i) then appendRow (row_tail (S h) D) e (over z) (age z (Q+i)) else [])=[]).
   rewrite (Nat.div_mod i 4 ltac:(lia )).
   destruct (Nat.eq_dec (i mod 4) 3) as [E|E].
   + rewrite E. assert (V:fullAt (Q+(4*(i/4)+3))=true) by (unfold fullAt;rewrite clock_position by (destruct L;lia);reflexivity).
     rewrite V,upper_position by exact L.
     apply (IH (fun i=>D (S i)) _ _ (q/4));[exact R|apply Nat.div_le_lower_bound;pose proof (Nat.div_mod i 4 ltac:(lia));lia].
   + unfold fullAt. rewrite clock_position by (destruct L;try lia;apply Nat.mod_upper_bound;lia).
     apply Nat.eqb_neq in E. rewrite E. reflexivity.
Qed.
Definition feedB ka irr A Q i := remB ka irr A (Q+i).
Lemma advance_indices irr A Q i :
 2<=A -> indexB irr A (Q+i)=indexB irr A Q+8*i /\
 waitB irr A (Q+i)=waitB irr A Q+2*i.
Proof. unfold indexB,waitB,indexAt,waitingAt,pairsAt. lia. Qed.
Local Opaque balanceAt.
Lemma origin_feed ka irr A Q q w j :
 3<=ka -> 2<=A -> window ka (indexB irr A Q) (waitB irr A Q) (q-1+j) ->
 affine_feed q (lowD ka w) (remB ka irr A Q) (feedB ka irr A Q).
Proof.
 intros K B W i. induction i as [|i IH];intro H.
 - unfold feedB. rewrite Nat.add_0_r. symmetry. apply affine_zero. apply root_ok;exact K.
 - rewrite affine_next_i by (apply root_ok;exact K). rewrite <-IH by lia.
   pose proof (proj1 (window_checks _ _ _ _ K W i ltac:(lia))) as T.
   destruct (advance_indices irr A Q i B) as [I J].
   rewrite <-I,<-J in T. unfold feedB,remB.
   replace (Q+S i) with (Q+i+1) by lia.
   destruct (advance_indices irr A (Q+i) 1 B) as [X Y]. rewrite X,Y.
   replace (waitB irr A (Q+i)+2*1) with (twoExtra (waitB irr A (Q+i))) by (unfold twoExtra;lia).
   exact (next_value _ _ _ K T).
Qed.
