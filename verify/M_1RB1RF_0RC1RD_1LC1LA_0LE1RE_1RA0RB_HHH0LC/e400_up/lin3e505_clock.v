From L3 Require lin3e221_loop lin3e221_next lin3e224_class lin3e224_margin lin3e228_loop lin3e257_forget lin3e257_measured lin3e259_index lin3e368_origin lin3e369_depth lin3e36_resK lin3e502_date lin3e504_hist lin3e504_shape lin3e505_step lin3e92_crossz.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e257_measured lin3e257_forget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_step lin3e502_date lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e504_shape lin3e369_depth lin3e368_origin lin3e228_loop lin3e224_class lin3e224_margin lin3e221_next lin3e92_crossz lin3e221_loop lin3e36_resK.
Local Open Scope nat_scope.
Definition ordinary Q v := phaseR v=clockAt Q /\ markers v=markerAt 2 Q.
Lemma old_enough Q v : ordinary Q v -> markers v<=Q.
Proof.
 intros [_ E]. rewrite E. unfold markerAt. pose proof (Nat.Div0.mul_div_le (Q+1) 2). lia.
Qed.
Lemma next_ordinary ka Q v : ordinary Q v -> ordinary (S Q) (advance ka Q v).
Proof.
 intros [A B]. pose proof (markers_at (lowD ka 3) (due ka Q) v 1) as L.
 pose proof (phase_at (lowD ka 3) (due ka Q) v 1) as F.
 rewrite A,B,marker_add,Nat.add_1_r in L. rewrite A in F.
 unfold clockAt in F. rewrite Nat.add_mod_idemp_l,Nat.add_1_r in F by lia.
 exact (conj F L).
Qed.
Lemma lower_room n Q :
 let ka:=level n in 20<=ka -> first_date ka<=Q -> 2*Q<=ka+2 ->
 fitsK ka (pairBase ka false (18+4*Q)+10).
Proof.
 intros ka K L H. destruct (date_gates n Q K H L) as (I & _ & A & _).
 apply (window_both ka false _ _ (3+2*Q) 5 I A).
 apply correct_date in L. pose proof (pK_big ka ltac:(lia)).
 unfold window,largeExp,margin,smallIndex. lia.
Qed.
