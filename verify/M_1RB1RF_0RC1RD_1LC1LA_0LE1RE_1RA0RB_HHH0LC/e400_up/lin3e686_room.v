From L3 Require lin3e212_short.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e41_tow lin3e270_range lin3e521_scale lin3e579_speed lin3e581_range lin3e584_row lin3e584_plan lin3e585_origin lin3e592_limit lin3e598_path lin3e681_scale lin3e684_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K altitude amount.
Lemma reserve_space k z : 7<=k -> z<=k ->
 spacing (dP (profile k z)) (altitude k z) /\
 altitude k z+6<=PEof (dP (profile k z)).
Proof.
 intros K Z0. assert (A:k+3<=P0K k).
 { clear Z0. induction K as [|k K IH].
   - pose proof (scale_large 7 (le_n _)). lia.
   - rewrite lin3e212_short.next_scale by lia. lia. }
 assert (R:forall i,i<=k -> altitude k i+6<=PEof (dP (profile k i))).
 { intros i J. rewrite price_at. unfold PEof. pose proof (altitude_line k i). lia. }
 split;[|exact (R z Z0)].
 induction z as [|z IH];[exact (entry_spacing k K)|].
 rewrite (proj1 (profile_next k z)).
 exact (proj2 (proj2 (spacing_step _ _ (IH ltac:(lia)))) (R z ltac:(lia))).
Qed.
Lemma small_speed k z : 1<=z<=k -> k<60 ->
 S (dh (profile k z))<=speed (rowIndex z)*3 /\
 S (childH k (rowIndex z))<=digits (rowIndex z).
Proof.
 intros Z0 K. change (S (span k (rowIndex z))<=speed (rowIndex z)*3 /\ S (childH k (rowIndex z))<=digits (rowIndex z)).
 unfold digits,childH,span.
 destruct z as [|z];[lia|]. change (rowIndex (S z)) with (S (rowIndex z)).
 pose proof (speed_room z). pose proof (speed_room (S z)).
 unfold rowIndex in *. lia.
Qed.
