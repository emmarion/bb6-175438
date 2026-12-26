From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e92_crossz lin3e83_law lin3e547_unit lin3e547_bounds lin3e550_early lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_path lin3e626_clock lin3e635_stream lin3e637_depth.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque pK firstPrice clockAt horizon.
Definition need D b m := clockAt D (parent_age 3 (horizon b m)).
Lemma need_exact D b m : length D=3 ->
 need D b m+131=256*(4^b*(m+3)).
Proof.
 intro L. unfold need. pose proof (caller_clock D (parent_age 3 (horizon b m))) as H.
 rewrite L in H. change (4^3) with 64 in H. unfold parent_age in *.
 rewrite <-(horizon_exact b m). lia.
Qed.
Lemma scale_level k : 1<=k -> (3*pK k=23*4^Z.of_nat k-11)%Z.
Proof.
 intro K. pose proof (uK_l k K) as Y. unfold uK in Y. rewrite pK_l. lia.
Qed.
Lemma admt_age k x j :
 7<=k -> firstPrice k x ->
 (447*Z.of_nat j+6*Z.of_nat k+1919<=23*4^Z.of_nat k)%Z -> j<=x.
Proof.
 intros K X A. apply Nat.lt_le_incl. apply (proj1 (X j)).
 apply safe_second;[lia|]. pose proof (scale_level k ltac:(lia)). lia.
Qed.
Lemma refuse_age k x j :
 7<=k -> firstPrice k x ->
 (64*(23*4^Z.of_nat k-11)<=3*(2367*(4*Z.of_nat j+11)-63+64*(2*Z.of_nat k+162)))%Z -> x<j.
Proof.
 intros K X A. apply Nat.nle_gt. intro L.
 pose proof (regular_limit k x (callDate j) K X ltac:(unfold callDate;lia)) as B.
 refine (late_date k (callDate j) ltac:(lia) ltac:(unfold callDate;lia) _ B).
 pose proof (scale_level k ltac:(lia)). unfold slow.
 pose proof (Z.div_mod (2367*Z.of_nat (callDate j)) 64 ltac:(lia)).
 pose proof (Z.mod_pos_bound (2367*Z.of_nat (callDate j)) 64 ltac:(lia)).
 unfold callDate in *. lia.
Qed.
