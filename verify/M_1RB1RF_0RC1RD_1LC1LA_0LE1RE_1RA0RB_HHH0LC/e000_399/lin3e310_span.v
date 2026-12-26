From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e259_block lin3e308_window lin3e228_loop lin3e259_index lin3e308_last lin3e257_measured lin3e263_age lin3e290_peak lin3e309_link lin3e310_root lin3e305_chunks lin3e137_cnt lin3e310_window lin3e221_loop lin3e310_early.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem root_window ka A Q a v h b j :
 3<=ka -> 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 (0<=currentR ka A Q)%Z -> 2<=j -> mark_room (markerAt A (Q+a)) j ->
 fits_at (lowD ka v) (established A h b) Q (currentR ka A Q) (S a) ->
 window ka (indexAt A Q) (waitingAt A Q) (a+j).
Proof.
 intros K L E H J R F.
 pose proof (proj1 (root_date ka A Q a v h b K L E) F) as G.
 pose proof (forward_exp _ _ _ a L E) as B.
 pose proof (current_positive _ _ _ a K L E H) as C.
 assert (P:0<markerAt A (Q+a)).
 { unfold mark_room in R. destruct (markerAt A (Q+a));[change (22+36*Z.of_nat j<=0)%Z in R|];lia. }
 pose proof (price_window _ _ _ _ L B J R (root_price _ _ _ K B C P G)) as W.
 rewrite window_clock in W by exact L. rewrite window_clock by exact L.
 rewrite Nat.add_assoc. split;[exact E|]. split;[lia|exact (proj2 (proj2 W))].
Qed.
Theorem root_block n irr A Q q v h b :
 2<=A -> largeExp (level n) (indexAt A Q) (waitingAt A Q) ->
 (0<=currentR (level n) A Q)%Z -> 0<q ->
 (49<=markerAt A (Q+(q-1)) \/ 5<=level n) ->
 fits_at (lowD (level n) v) (established A h b) Q (currentR (level n) A Q) q ->
 window (level n) (indexAt A Q) (waitingAt A Q) (q-1+2) /\
 2*pairsAt A (Q+q)<=cntA (S n) irr.
Proof.
 intros L E H P R F.
 assert (W:window (level n) (indexAt A Q) (waitingAt A Q) (q-1+2)).
 { destruct q as [|a];[lia|]. replace (S a-1) with a in * by lia.
   destruct (le_dec 49 (markerAt A (Q+a))) as [M|M].
   - exact (root_window (level n) A Q a v h b 2 ltac:(unfold level;lia) L E H (le_n _) (two_room _ M) F).
   - exact (early_room (level n) A Q a ltac:(lia) L E ltac:(lia)). }
 split;[exact W|]. exact (window_chunks n irr A Q (q-1+2) q W ltac:(lia)).
Qed.
