(* The shift of the root: the first pair places the token and three pairs lift it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require level_death line_descent list_read machine_rules pair_first pair_placed pair_three register_state root_date_index row_gaps size_level
 sweep_tape pair_turn.
From L3 Require Import row_ascent child_enter merge_token row_visit token_balance.
Import ListNotations.
Import pair_turn size_level level_death merge_token token_balance pair_placed sweep_tape row_gaps row_visit pair_place pair_three root_date_index
 list_read line_descent machine_rules pair_first register_state.
Local Open Scope nat_scope.
(* The destination date Q fixes all four pairs. The last merge
   supplies the band for the child, at every date from the opening on. *)
Theorem shift_return_word o m Q X :
 let ka:=S m+2 in let b:=indexO o Q in let u:=countO o Q in
 let j:=indexO o (S Q) in let e:=countO o (S Q) in let out:=X in
 2*pairsO o Q<cntA m o /\ gates ka b u /\ fullGates ka j e ->
 exists dst, ready (ls (leftFrom ka j (Lres m)) (btoks (stripe ka (b+6) e))) ([S0]^^(N.to_nat (carried ka b u-2)) *> out) -[tm]->+ dst /\
  freeAtO o m X Q dst.
Proof.
 intros ka b u j0 e0 out. destruct (next_date o Q) as (Ni & Nt). unfold j0,e0. rewrite Ni,Nt. clear j0 e0. fold b u. set (j:=b+8). set (e:=S (S u)). intros (Few & A0 & Full).
 assert (K:3<=ka) by (unfold ka;lia).
 assert (O:origin o<=1) by (destruct o;cbn [origin];lia).
 pose proof (date_line o Q) as L0. fold b u in L0.
 assert (Fit:forall a,a<=b+16 -> list_read.fits ka a).
 { intros a I0. apply (list_fits o). unfold b,indexO,pairsO in *. lia. }
 pose proof (carry_token ka b u ltac:(lia) A0) as A. destruct (turn_contacts ka j e K Full) as (_ & D & _ & Last). pose proof (turn_opened ka j e K Full) as B.
 set (l:=leftFrom ka (b+16) (Lres m)).
 set (L:=residual ka (j+2) 2 (residual ka (j+4) 2 (residual ka (j+6) 2 l))).
 replace j with (b+6+2) in B by (unfold j;lia).
 destruct (lower_room ka (b+6+2) e (carried ka b u-2) (upperP ka) K (proj1 B) ltac:(unfold upperP,Pnx;lia) A) as (Fund & F).
 destruct (place_under ka (b+6) e (carried ka b u-2) L out K (Fit (b+6+4) ltac:(lia)) ltac:(unfold e;lia) B Fund) as (_ & _ & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (sizes_upper ka);unfold sizeM,PEof;lia).
 destruct (three_pairs ka j (S e) _ l out (upperP ka) K (Fit (j+8) ltac:(unfold j;lia)) ltac:(unfold j,e;lia) Last Z F)
   as (_ & _ & c & Run & C).
 exists c. split.
 - replace (leftFrom ka j) with (leftFrom ka (b+6+2)) by (f_equal;unfold j;lia).
   do 4 (rewrite left_pair by (exact K || (apply Fit;unfold j;lia))).
   replace (b+6+2) with j by (unfold j;lia).
   replace (j+2+2) with (j+4) by lia. replace (j+4+2) with (j+6) by lia. replace (j+6+2) with (b+16) by (unfold j;lia).
   exact (progress_trans _ _ _ _ Move Run).
 - split;[lia|]. rewrite Ni,Nt. split;[exact (conj A0 Full)|]. unfold freeLeftO,atDateO. rewrite <-(index_line o Q),(proj2 (next_date o (S Q))),Ni,Nt. fold ka b u.
   rewrite <-(balance_at ka b u K A0 (paid_full _ _ _ D)). exact C.
Qed.
Lemma shift_pair o Q : firstIndex o (pairsO o Q)=indexO o (S (S Q)).
Proof. pose proof (index_line o Q) as E. unfold relayIndex,indexO in *. lia. Qed.
(* The first placement is independent of how many of the next
   crossings succeed. *)
Theorem shift_placeO o m Q out :
 let ka:=S m+2 in let k:=pairsO o Q in let b:=indexO o (S Q) in let u:=countO o (S Q) in
 let j:=indexO o (S (S Q)) in let d:=countO o (S (S Q)) in
 2*fourMore k<=cntA m o ->
 gates ka b u -> enables ka j d ->
 let w:=hold (PK ka) (carried ka b u-2) (remT ka j (2+d)) in
 (2*p4 (upperP ka)<=Z.of_N w)%Z /\ exists mid,
 row_visit.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (carried ka b u-2)) *> out) -[tm]->+ mid /\
 placed_slot m o (S k) (S d) w (Lres m) out mid.
Proof.
 intros ka k b u j d Count A En w.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (shift_pair o Q) as E. fold k b j in E.
 pose proof (carry_token ka b u ltac:(lia) A) as U.
 assert (J:b+6+2=j) by (unfold b,j,indexO;lia). pose proof En as Test. rewrite <-J in Test. pose proof (date_line o (S Q)) as Line. assert (D:d=S (S u)) by exact (proj2 (next_date o (S Q))). fold b u in Line.
 destruct (lower_room ka (b+6+2) d (carried ka b u-2) (upperP ka) K (proj1 Test) ltac:(unfold upperP,Pnx;lia) U) as (Fund & Bound).
 destruct (pair_three.place_under ka (b+6) d (carried ka b u-2) (leftFrom ka (j+2) (Lres m)) out K (list_fits o m (b+6+4) ltac:(unfold firstIndex,fourMore in *;lia)) ltac:(lia) Test Fund) as (_ & _ & Run). rewrite J in Bound,Run. fold w in Bound,Run.
 split;[exact Bound|]. eexists. split.
 - unfold freeLeftO. fold ka k. rewrite E,(left_pair ka j _ K (list_fits o m (S j) ltac:(unfold firstIndex,fourMore in *;lia))).
   exact Run.
 - unfold placed_slot,slot. rewrite index_next,Nat.add_sub,E. exact (conj (proj2 En) eq_refl).
Qed.
Definition budgetO (o:bool) m Q :=
 let ka:=S m+2 in
 2*pairsO o (S Q)<cntA m o /\
 fullGates ka (indexO o (S (S Q))) (countO o (S (S Q))).
