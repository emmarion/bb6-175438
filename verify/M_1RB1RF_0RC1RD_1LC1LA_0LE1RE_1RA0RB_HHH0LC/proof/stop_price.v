(* A half turn of the root makes three contacts, and the first refused one is decided by the price. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require list_read margin_range pair_first pair_last_scale pair_three register_state size_level token_formula token_tests token_window
 trail_broad trail_end trail_turn pair_turn trail_words.
From L3 Require Import merge_token row_visit token_balance.

Module stop_price.
Import token_formula merge_token pair_turn pair_place pair_first trail_turn pair_three size_level row_visit list_read.
Local Open Scope Z_scope.
(* A turn is two equal halves, and each half makes three contacts: cross,
   cross, merge. The half is made when its merge is full, paid or not.
   Otherwise the register stops at the first contact that is refused: one
   of the crossings, or the merge, whose child is then shorter. So a stop is
   one of three contacts in one of two halves, and the amount z at the opening
   of its half decides which: three intervals of z that follow each other. *)
Inductive contact := Opening | Second | Shorter.
Definition refusedAt a z x := match x with
 | Opening=> a<=5*z
 | Second=> 5*z<a<=5*(1021*z)
 | Shorter=> 5*(1021*z)<a /\ 11*a<=75*(1021*z)
 end.
(* The stop of a turn with the first amount y. The first half has z=y. The second has z=256*1021y, and the first is then made. *)
Definition turnStop a y (four:bool) x := if four then 75*(1021*y)<11*a /\ refusedAt a (256*(1021*y)) x else refusedAt a y x.
Lemma half_cases a z : 75*(1021*z)<11*a \/ exists x,refusedAt a z x.
Proof.
 destruct (Z_lt_le_dec (5*z) a);[|right;exists Opening;assumption].
 destruct (Z_lt_le_dec (5*(1021*z)) a);[|right;exists Second;split;assumption].
 destruct (Z_lt_le_dec (75*(1021*z)) (11*a));[left;assumption|right;exists Shorter;split;assumption].
Qed.
(* Every first amount belongs to a full turn or to a stop. *)
Theorem turn_cases a y : 75*(1021*(256*(1021*y)))<11*a \/ exists four x,turnStop a y four x.
Proof.
 destruct (half_cases a y) as [A|(x & R)];[|right;exists false,x;exact R].
 destruct (half_cases a (256*(1021*y))) as [B|(x & R)];[left;exact B|right;exists true,x;exact (conj A R)].
Qed.
(* The index is valid at every date of the root (root_date_index.date_line). An invalid one has the amount 0. *)
Definition stopAt k i t four x := expOK i (2+t) /\ turnStop (2^pK k) (amount k i t) four x.
Local Open Scope nat_scope.
(* A turn that stops behind its opening was opened. *)
Lemma stop_opens k i t four x : 3<=k -> stopAt k i t four x -> four=true \/ x<>Opening -> enables k i t.
Proof.
 intros K (E & R) Behind. apply (crossing_amount k i t K E). pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)).
 destruct four;[destruct R;lia|]. destruct Behind as [Behind|Behind];[discriminate Behind|]. destruct x;[contradiction|cbn [turnStop refusedAt] in R;lia..].
Qed.
(* A turn that stops in its second half has made the first one. *)
Lemma first_made k i t x : stopAt k i t true x -> mergeFull k (i+2) (S t).
Proof. intros (E & A & _). split;[unfold expOK in *;lia|]. rewrite (amount_next k i t). exact A. Qed.
(* The opening of a half, by its index and age. The second crossing and the merge of the half stand one pair behind it. *)
Definition halfIndex (four:bool) i := if four then i+4 else i.
Definition halfAge (four:bool) t := if four then S t else t.
(* A half that was opened and then refused, at its second crossing or at its merge: the amount of that contact is at least 11/75 of a full one. *)
Theorem stop_amount k j d four x : 3<=k -> stopAt k j d four x -> x<>Opening -> let i:=halfIndex four j in let t:=halfAge four d in
 enables k i t /\ expOK (i+2) (2+S t) /\ (11*2^pK k<=75*amount k (i+2) (S t))%Z.
Proof.
 intros K (E & R) X i t. assert (H:expOK i (2+t) /\ refusedAt (2^pK k) (amount k i t) x).
 { unfold i,t. destruct four;[|exact (conj E R)]. split;[unfold expOK,halfIndex,halfAge in *;lia|]. cbn [halfIndex halfAge]. replace (j+4) with (j+2+2) by lia.
   rewrite (amount_two k (j+2) (S d)),(amount_next k j d) by (unfold expOK in *;lia). exact (proj2 R). }
 destruct H as (E0 & H). pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). rewrite (amount_next k i t).
 split;[apply (crossing_amount k i t K E0)|split;[unfold expOK in *;lia|]];(destruct x;[contradiction|cbn [refusedAt] in H;lia..]).
Qed.
(* A register at the slot of the pair h stands in front of a trail: what is left of the list hides behind it. *)
Theorem slot_trailO o m h t g l Rr c :
 let ka:=S m+2 in let a:=firstIndex o h in let i:=a-2 in
 1<=t -> 2*h+4<=cntA m o -> expOK i (t+1) ->
 slot m o h t g l Rr c ->
 TrS ka a t g Rr (leftFrom ka a l) c.
Proof.
 intros ka a i T N V (Floor & ->). fold ka. rewrite (Nat.add_comm 1 t) in Floor. split;[exact T|]. split;[exact V|]. split;[exact Floor|].
 unfold walkS. replace (N.to_nat (g+2)) with (S (S (N.to_nat g))) by lia.
 exact (trail_back ka ltac:(unfold ka;lia) i t g _ _ (list_fits o m (S i) ltac:(unfold i,a,firstIndex;lia)) ltac:(unfold expOK in V;lia) (fun _=>Floor)).
Qed.
End stop_price.

Module stop_pairs.
Import pair_turn token_formula trail_end size_level token_window token_tests pair_last_scale margin_range register_state.
Local Open Scope Z_scope.
(* The last pair of a pinch costs between 4/15 and all of 2^pK. So it uses
   the token up, and the gap that it leaves is broad. *)
Theorem last_crossing m :
 let ka:=(S m+2)%nat in let i:=(listEnd ka-1)%nat in
 Nat.even m=false -> tokJ ka i 2<=14 /\ forall gz,3*Z.of_nat gz=14-tokJ ka i 2 -> ranged (PK ka) (N.of_nat gz).
Proof.
 intros ka i Ew. assert (K:(3<=ka)%nat) by (unfold ka;lia). pose proof (last_exp ka K) as E. fold i in E.
 pose proof (final_scale ka K) as F. fold i in F.
 replace (Nat.even ka) with true in F by (unfold ka;rewrite list_read.even_level,Ew;reflexivity). cbv iota in F.
 assert (B:64<=p4 ka) by exact (compare_p4 3 ka K).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:Yq ka i 2=2^expZ i 2*(1479*(87+30*p4 ka))).
 { unfold Yq,cqK. change (1021^Z.of_nat (2-2)) with 1.
   change (4*Z.of_nat i-6-8*Z.of_nat (2-2)) with (expZ i 2). ring. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (T:tokJ ka i 2<=14) by (apply (full_Y ka K i 2 ltac:(lia));rewrite Y,F;lia).
 split;[exact T|]. intros gz G.
 replace (N.of_nat gz) with (Z.to_N ((14-tokJ ka i 2)/3)) by (rewrite <-G,Z.mul_comm,Z.div_mul by discriminate;lia).
 exact (proj1 (trail_broad.full_broad ka i 2 K ltac:(unfold expZ,expOK in *;lia) ltac:(rewrite Y,F;lia) T)).
Qed.
Local Open Scope nat_scope.
Lemma pair_cap m :
 let k:=S m+2 in let i:=listEnd k-3 in
 Nat.even m=false -> expOK i 5 /\ (capK k<=tokJ k i 5)%Z.
Proof.
 intros k i E. pose proof (last_mark m 2 ltac:(lia)) as T. cbv zeta in T. rewrite E in T.
 exact (conj (proj1 T) (proj2 (proj2 T))).
Qed.
End stop_pairs.
