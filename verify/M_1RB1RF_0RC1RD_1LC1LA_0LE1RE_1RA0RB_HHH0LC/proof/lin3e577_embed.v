From L3 Require Import e110_to_h08_path e246_to_i25_sizes e272_to_e501_sheet e343_to_e695_law e437_to_e566_core e573_to_e579_late e577_block_to_depth.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e572_depth.
Import lin3e537_cross lin3e570_row lin3e570_tune lin3e566_core lin3e576_mixed lin3e577_block lin3e572_depth lin3e577_depth.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma permit_allows d x g : permits d x g -> allows d x g.
Proof.
 intros (f & V & P & L & K & C & I & M & B & Y & U & W).
 exists f. split;[exact V|]. split;[exact P|]. split;[exact L|].
 split;[exact K|]. split;[exact C|]. split;[exact I|]. split;[exact M|].
 split;[exact B|]. split;[exact Y|]. split;[exact U|].
 unfold lin3e273_merge.gate. rewrite W. reflexivity.
Qed.
Theorem include_link i x y : rowLink i x y -> wideLink i x y.
Proof.
 intros (P & L & K & R & S0 & H & A & (B & D & Y) & F & J).
 split;[exact P|]. split;[exact L|]. split;[exact K|]. split;[exact R|].
 split;[exact S0|]. split;[exact H|]. split;[exact A|].
 split;[exact (conj B (conj (permit_allows _ _ _ D) Y))|].
 split;[|exact J]. intros l U. destruct (F l U) as [W T].
 exact (conj W (permit_allows _ _ _ T)).
Qed.
Import lin3e573_order lin3e573_scan.
Local Open Scope nat_scope.
Definition wideThrough d r m :=
 loneAdmission d r /\ combinedGate d r /\ (forall l,l<=m -> widePaid d r l).
Lemma wide_funded d r m :
 wideThrough d r m -> forall u,u<=maxAge m -> rowFund d r u.
Proof.
 intros (A & (F & _) & B) u H.
 destruct (Nat.eq_dec u 0) as [->|L];[exact (proj2 (lone_funded d r) A)|].
 destruct (le_dec u 4) as [U|U];[apply F;lia|].
 set (l:=(u-5)/4).
 pose proof (Nat.div_mod (u-5) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (u-5) 4 ltac:(lia)). unfold maxAge in H.
 apply (proj1 (B l ltac:(unfold l;lia))). unfold localDate,l. lia.
Qed.
