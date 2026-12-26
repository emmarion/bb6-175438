From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e297_threshold lin3e536_flow lin3e42_fast lin3e525_tick lin3e558_action lin3e572_start.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma new_single P p v :
 RegA P -> narrowSeed (Pnx P) v -> actionAt (Pnx P) v false p [] false p (singleton (Pnx P) v).
Proof.
 intros R [B _]. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply onward. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
