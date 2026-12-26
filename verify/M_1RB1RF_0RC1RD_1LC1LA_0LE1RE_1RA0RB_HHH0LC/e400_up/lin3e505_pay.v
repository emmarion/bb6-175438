From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_land lin3e504_hist lin3e504_update lin3e504_class lin3e223_place lin3e38_k2 lin3e257_exit lin3e257_gate lin3e257_measured lin3e259_trail.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
Definition exitPay ka Q m := outR (lowD ka 3) (due ka Q) m.
Theorem mark_out ka Q j : (6<=ka)%nat ->
 mark ka (S Q) j=exitPay ka Q j.
Proof.
 intro K. unfold mark,trailAt,exitPay. f_equal.
 change ((due ka (S Q)-kap2K ka)/lam2=due ka Q).
 apply exact_quotient;[unfold lam2;lia|]. rewrite due_step by exact K. lia.
Qed.
Lemma last_out ka Q m : (6<=ka)%nat -> (m<=Q)%nat ->
 last (newL (upperP ka) (due ka Q) (writes ka Q m)) 0=exitPay ka Q m.
Proof.
 intros K M. rewrite rewrite_row by assumption.
 unfold writes. rewrite seq_S,map_app. cbn [map]. rewrite last_last. exact (mark_out ka Q m K).
Qed.
Definition canLand ka Q m :=
 forall j, (j<=m)%nat -> full_land (upperP ka) (Z.to_N (exitPay ka Q j)).
