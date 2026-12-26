(* lin3xw3_top (stage lin3xw3): THE TOP DATES FROM TWO STATEMENTS ABOUT SINGLE ROWS' PRICES (no deadline in them).
   A row's deck (rD k j, rR k j) does not depend on any date; its date is  rU k j = limitAt (rD k j) (rR k j) (rM k j)  with the deadline
   rM k (S j) = thirdLength (rU k j).  So the dates are  min(natural date, deadline)  row by row, and the deadline arithmetic alone gives:
     NatLow k : row 0's deadline is at least Lk (k-5), and each row j stays under its ceiling before date Lk (k-5-j)
                (Lk 0 = 49, Lk 1 = 207, Lk 2 = 838, Lk (d+1) = 4 Lk d + 9 from d = 2 on: 3361, 13453, ...);
     NatUp k  : the row at depth 3 (j = k-8) is over its ceiling at some date <= 3364;
   ->  every row j is at least Lk (k-5-j)  (low_all),  and  rU k (k-8) in [3361,3364],  rU k (k-7) = 838 = rM,  rU k (k-6) = 207 = rM,
       rU k (k-5) = 49 = rM : lin3xv6_cover.topDates k  (top_of, every k >= 8).
   MODEL (work/lin3xw3/lu.py, numseq): NatLow and NatUp hold at every level 9..300 (k = 8, a child level, fails NatUp: 3369). *)
From L3 Require lin3xu0_row lin3e565_tail lin3e653_find lin3e647_price lin3e570_row lin3e41_tow lin3xv6_cover.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation dM := lin3e41_tow.dM.

Fixpoint Lthree (e:nat) : nat := match e with 0 => 838 | S f => 4*Lthree f+9 end.
Definition Lk (d:nat) : nat := match d with 0 => 49 | 1 => 207 | S (S e) => Lthree e end.
Definition NatLow (k:nat) : Prop :=
 Lk (k-5)<=rM k 0 /\ forall j,j+5<=k -> forall h,h<Lk (k-5-j) -> (rowPrice (rD k j) (rR k j) h<=dM (rD k j))%Z.
Definition NatUp (k:nat) : Prop :=
 exists h,h<=3364 /\ (dM (rD k (k-8))<rowPrice (rD k (k-8)) (rR k (k-8)) h)%Z.

Lemma third_L d : thirdLength (Lk (S d))=Lk d.
Proof.
 unfold thirdLength. destruct d as [|[|e]];[reflexivity|reflexivity|].
 change (Lk (S (S (S e)))) with (4*Lk (S (S e))+9). replace (4*Lk (S (S e))+9-9) with (Lk (S (S e))*4) by lia.
 apply Nat.div_mul. discriminate.
Qed.
Lemma third_mono u v : u<=v -> thirdLength u<=thirdLength v.
Proof. intro H. unfold thirdLength. apply Nat.div_le_mono;lia. Qed.

(* limitAt: at least L when no date before L is over the ceiling; at most any date over the ceiling *)
Lemma limit_ge d r m L : L<=m -> (forall h,h<L -> (rowPrice d r h<=dM d)%Z) -> L<=limitAt d r m.
Proof.
 intros M H. destruct (lin3e653_find.limit_spec d r m) as (U & E & B). set (u:=limitAt d r m) in *. clearbody u.
 destruct (le_lt_dec L u) as [G|G];[exact G|exfalso]. destruct E as [E|E];[lia|]. specialize (H u G). lia.
Qed.
Lemma limit_most d r m h : (dM d<rowPrice d r h)%Z -> limitAt d r m<=h.
Proof.
 intro H. destruct (lin3e653_find.limit_spec d r m) as (U & E & B). set (u:=limitAt d r m) in *. clearbody u.
 destruct (le_lt_dec u h) as [G|G];[exact G|exfalso]. specialize (B h G). lia.
Qed.
Lemma date_le k j : 7<=k -> rU k j<=rM k j.
Proof. intro K. exact (proj1 (lin3xu0_row.date_stop k j K)). Qed.

Theorem low_all k : 7<=k -> NatLow k -> forall i,i+5<=k -> Lk (k-5-i)<=rU k i.
Proof.
 intros K (R0 & Lw). intro i. induction i as [|i IH];intro I.
 - rewrite (lin3xu0_row.date_is k 0 K). rewrite Nat.sub_0_r. apply limit_ge;[exact R0|].
   intros h H. apply (Lw 0 I h). rewrite Nat.sub_0_r. exact H.
 - specialize (IH ltac:(lia)). rewrite (lin3xu0_row.date_is k (S i) K). apply limit_ge;[|exact (Lw (S i) I)].
   change (rM k (S i)) with (thirdLength (rU k i)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
   rewrite <-third_L. exact (third_mono _ _ IH).
Qed.

Theorem up_eight k : 7<=k -> NatUp k -> rU k (k-8)<=3364.
Proof.
 intros K (h & H & P). rewrite (lin3xu0_row.date_is k (k-8) K). pose proof (limit_most _ _ (rM k (k-8)) _ P). lia.
Qed.

Theorem top_values k : 8<=k -> NatLow k -> NatUp k ->
 rU k (k-8)<=3364 /\ rU k (k-7)=838 /\ rM k (k-7)=838 /\ rU k (k-6)=207 /\ rM k (k-6)=207 /\ rU k (k-5)=49 /\ rM k (k-5)=49.
Proof.
 intros K L U. assert (K7:7<=k) by lia. pose proof (low_all k K7 L) as Lo. pose proof (up_eight k K7 U) as U8.
 pose proof (Lo (k-8) ltac:(lia)) as L8. replace (k-5-(k-8)) with 3 in L8 by lia. change (Lk 3) with 3361 in L8.
 pose proof (Lo (k-7) ltac:(lia)) as L7. replace (k-5-(k-7)) with 2 in L7 by lia. change (Lk 2) with 838 in L7.
 pose proof (Lo (k-6) ltac:(lia)) as L6. replace (k-5-(k-6)) with 1 in L6 by lia. change (Lk 1) with 207 in L6.
 pose proof (Lo (k-5) ltac:(lia)) as L5. replace (k-5-(k-5)) with 0 in L5 by lia. change (Lk 0) with 49 in L5.
 assert (M7:rM k (k-7)=838).
 { replace (k-7) with (S (k-8)) by lia. change (rM k (S (k-8))) with (thirdLength (rU k (k-8))).
   pose proof (third_mono _ _ L8) as A. pose proof (third_mono _ _ U8) as B.
   assert (thirdLength 3361=838) by reflexivity. assert (thirdLength 3364=838) by reflexivity. lia. }
 pose proof (date_le k (k-7) K7) as D7. assert (E7:rU k (k-7)=838) by lia.
 assert (M6:rM k (k-6)=207).
 { replace (k-6) with (S (k-7)) by lia. change (rM k (S (k-7))) with (thirdLength (rU k (k-7))). rewrite E7. reflexivity. }
 pose proof (date_le k (k-6) K7) as D6. assert (E6:rU k (k-6)=207) by lia.
 assert (M5:rM k (k-5)=49).
 { replace (k-5) with (S (k-6)) by lia. change (rM k (S (k-6))) with (thirdLength (rU k (k-6))). rewrite E6. reflexivity. }
 pose proof (date_le k (k-5) K7) as D5. assert (E5:rU k (k-5)=49) by lia.
 repeat split;assumption.
Qed.

(* Q38's third fact *)
Theorem top_of k : 8<=k -> NatLow k -> NatUp k -> lin3xv6_cover.topDates k.
Proof.
 intros K L U. destruct (top_values k K L U) as (_ & E7 & M7 & E6 & M6 & E5 & M5). unfold lin3xv6_cover.topDates.
 rewrite E7,E6,E5,M5. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[left;rewrite M7;reflexivity|reflexivity]]]].
Qed.

(* the floor Lk grows with the depth; an untied row is at least 3361 (the top three rows are tied) *)
Lemma Lthree_mono e f : e<=f -> Lthree e<=Lthree f.
Proof. intro H. induction H as [|f H IH];[apply le_n|]. cbn [Lthree]. lia. Qed.
Lemma Lk_three d : 3<=d -> 3361<=Lk d.
Proof. intro D. destruct d as [|[|[|e]]];try lia. change (Lk (S (S (S e)))) with (Lthree (S e)). pose proof (Lthree_mono 1 (S e) ltac:(lia)). cbn [Lthree] in *. lia. Qed.
Theorem untied_big k j : 8<=k -> NatLow k -> NatUp k -> j+5<=k -> rU k j<rM k j -> 3361<=rU k j.
Proof.
 intros K L U J T. destruct (top_values k K L U) as (_ & E7 & M7 & E6 & M6 & E5 & M5).
 destruct (le_lt_dec j (k-8)) as [G|G].
 - pose proof (low_all k ltac:(lia) L j J) as A. pose proof (Lk_three (k-5-j) ltac:(lia)). lia.
 - exfalso. assert (H:j=k-7 \/ j=k-6 \/ j=k-5) by lia. destruct H as [H|[H|H]];subst j;lia.
Qed.
