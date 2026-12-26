From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_train lin3e230_cost lin3e366_train lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e257_gate lin3e525_tick lin3e560_gap lin3e564_receipt lin3e571_last lin3e529_rows lin3e233_mark lin3e281_clear lin3e280_gap lin3e582_child lin3e582_path lin3e536_limit lin3e297_weight lin3e292_price lin3e529_amount lin3e203_ret lin3e38_lvl lin3e276_stop lin3e552_max lin3e529_join lin3e279_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma path_weight d r rs G g gf :
 let P:=dP d in let x:=outR d r (length rs) in
 RegA P -> readyRow d r rs G g gf -> short_input P x g gf ->
 Z.of_nat (stopMass P x g gf)<=8*p4 (S (Pnx P)).
Proof.
 intros P x R ((B & _ & E) & _ & (A & _) & T) [_ H].
 pose proof (last_bounded _ _ _ B) as U. change (lastPaid (dP d) r rs<=dM d) in U. rewrite E in U.
 pose proof (max_width _ (proj1 B)) as D.
 assert (Y:4*x<=4^Z.of_nat P) by (unfold P,x;clear - U D;lia).
 set (L:=Z.to_N (thirdGap P gf)).
 assert (W:2*Z.of_N L<p4 (S (Pnx P))) by (unfold L,P;rewrite Z2N.id by exact T;exact H).
 pose proof (weight_limit P x g L R Y A W) as F.
 unfold lin3e292_price.weight in F. unfold stopMass,difference. fold L.
 rewrite Z.sub_sub_distr. exact F.
Qed.
Lemma path_ceiling d r row e :
 let P:=dP d in let q:=S (Pnx P) in let z:=sizeD q (e-2) in
 let pr:=quote [d] [row] r e in
 RegA P -> shortPath d [] row [] r -> scales3 q (e-2) -> snd pr<=power z ->
 fst pr<=80*p4 z.
Proof.
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros P q z pr R [C [_ H]] Scale Bill.
 exact (token_ceiling q (e-2) (stopValue P (outR d r (length rs)) g gf)
  _ Scale (path_weight _ _ _ _ _ _ R C H) Bill).
Qed.
Theorem path_cap k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let pr:=quote (d::ds) (row::ss) r e in
 (3<=k)%nat -> dP d=PL k i -> shortPath d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 snd pr<=power z -> fst pr<=80*p4 z.
Proof.
 revert i d row ss r. induction ds as [|f fs IH];intros i d row ss r z pr K E T L M.
 - destruct ss as [|t ts].
   + exact (path_ceiling d r row e (eq_ind_r RegA (regA_PL k i K) E) T L M).
   + destruct row as [[[rs G] [g|]] [gf|]];try contradiction. exact (False_rect _ (proj2 T)).
 - destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
   destruct ss as [|t ts];[exact (False_rect _ (proj2 T))|].
   destruct T as (_ & D & A).
   assert (U:dP f=PL k (S i)) by (rewrite D,E;reflexivity).
   exact (IH (S i) f t ts _ K U A L M).
Qed.
Theorem path_price k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let v:=Z.to_nat (fst (quote (d::ds) (row::ss) r e)) in
 (3<=k)%nat -> dP d=PL k i -> shortPath d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 fundedResult (d::ds) (row::ss) r e ->
 p4 (S z)<=Z.of_nat v<=80*p4 z.
Proof.
 intros z v K E T L [B [_ M]]. pose proof (path_cap _ _ _ _ _ _ _ _ K E T L M) as H.
 fold z in B,H. pose proof (four_pos (S z)). unfold v. rewrite Z2Nat.id by lia. auto.
Qed.
Local Open Scope nat_scope.
Lemma path_last p d ds row ss r v :
 shortPath d ds row ss r -> strongPrice p (Z.to_nat v) ->
 lastPrice p (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N v)) []).
Proof.
 revert d row ss r. induction ds as [|f ds IH];intros d row ss r T B;
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction;
 destruct ss as [|s ss];try solve [exact (False_rect _ (proj2 T))].
 - exists (@nil lev),(lvOf (dP d) (empty_row d r (rs,G,Some g,Some gf) (Z.to_N v))).
   split;[reflexivity|apply read_cleared;exact B].
 - destruct (IH f s ss _ (proj2 (proj2 T)) B) as (t & w & E & Y).
   cbn [zoneT cleared]. exists (lvOf (dP d)
     (empty_row d r (rs,G,Some g,Some gf) (coin d r (rs,G,Some g,Some gf)))::t),w.
   split;[cbn [app];f_equal;exact E|exact Y].
Qed.
