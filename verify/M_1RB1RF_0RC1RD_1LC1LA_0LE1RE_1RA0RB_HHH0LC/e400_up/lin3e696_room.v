From L3 Require lin3e221_loop lin3e221_next lin3e224_margin lin3e35_kap lin3e525_relay lin3e547_bounds lin3e547_unit lin3e548_count lin3e548_cut lin3e669_origin lin3e83_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e83_law lin3e35_kap lin3e224_margin lin3e221_next lin3e525_relay lin3e548_count lin3e548_cut lin3e547_unit lin3e547_bounds lin3e669_origin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K lin3e137_cnt.cntA.
Definition lastRoom k := (P0K k-(257+2*k))/36.
Lemma room_exact n Q :
 let k:=level n in 7<=k -> (roomAt n Q <-> Q<=lastRoom k).
Proof.
 intros k K. pose proof (stack_size n) as X. fold k in X.
 pose proof (psize k ltac:(lia)) as H.
 unfold roomAt,margin,smallIndex,lastRoom. fold k.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)).
 unfold pK in *. split;[intros [_ M];lia|intro B;split;lia].
Qed.
Theorem room_past k C :
 7<=k -> lin3e548_cut.firstOver k C -> C+2<=lastRoom k.
Proof.
 intros K F. pose proof (bottom_age k C K F) as B.
 pose proof (psize k ltac:(lia)) as H.
 assert (D:(slow (C-1)+2*Z.of_nat k+162<pK k)%Z).
 { apply Z.lt_nge. intro A. exact (late_date k (C-1) ltac:(lia) ltac:(lia) A (proj1 F (C-1) ltac:(lia))). }
 unfold slow,pK in *. unfold lastRoom.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)). lia.
Qed.
