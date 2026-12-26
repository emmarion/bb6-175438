(* lin3xw9_top (stage lin3xw9): TopSafe k FOR EVERY k >= 8, NatUp k FOR EVERY k >= 9, HENCE topDates k FOR EVERY k >= 9.
   top_safe : the three top prices from lin3xw9_base.safe_top0/1/2 through lin3xu0_row.row_safe; row 0's deadline from lin3xw9_root.deadline
              (row 0 is under its ceiling at Lk (k-5) - 1 by the down_safe chain, prices_low).
   nat_up   : row k-8 is over its toll, hence over its ceiling, at date 3364 (lin3xw9_base.high_top3, lin3w11_rows.row_paid, lin3xu0_row.over_toll).
   At k = 8 NatUp fails (the depth-3 row crosses at 3369, model) and NatUp 8 is not claimed; the cover never uses k = 8
   (its levels are k = z+7 with z >= 1 and k mod 4 = 2 or 3, so k >= 10).
   prices_low repeats the chain inside lin3xw7_top.natlow_of_top (which needs the deadline as an input). *)
From L3 Require lin3xu0_row lin3xw7_link lin3xw7_top lin3xw3_top lin3xw9_base lin3xw9_root lin3xv6_cover lin3w11_rows lin3e570_row lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation dM := lin3e41_tow.dM.
Local Notation Lk := lin3xw3_top.Lk.

Lemma top0 k : 8<=k -> (rowPrice (rD k (k-5)) (rR k (k-5)) 48<=dM (rD k (k-5)))%Z.
Proof. intro K. pose proof (lin3xw9_base.safe_top0 (k-5)) as S. replace (k-5+5) with k in S by lia. exact (lin3xu0_row.row_safe k (k-5) 48 ltac:(lia) ltac:(lia) S 48 (le_n _)). Qed.
Lemma top1 k : 8<=k -> (rowPrice (rD k (k-6)) (rR k (k-6)) 206<=dM (rD k (k-6)))%Z.
Proof. intro K. pose proof (lin3xw9_base.safe_top1 (k-6)) as S. replace (k-6+6) with k in S by lia. exact (lin3xu0_row.row_safe k (k-6) 206 ltac:(lia) ltac:(lia) S 206 (le_n _)). Qed.
Lemma top2 k : 8<=k -> (rowPrice (rD k (k-7)) (rR k (k-7)) 837<=dM (rD k (k-7)))%Z.
Proof. intro K. pose proof (lin3xw9_base.safe_top2 (k-7)) as S. replace (k-7+7) with k in S by lia. exact (lin3xu0_row.row_safe k (k-7) 837 ltac:(lia) ltac:(lia) S 837 (le_n _)). Qed.

Lemma prices_low k : 8<=k -> forall i,i<=k-5 -> (rowPrice (rD k (k-5-i)) (rR k (k-5-i)) (Lk i-1)<=dM (rD k (k-5-i)))%Z.
Proof.
 intros K i. induction i as [|i IH];intro I.
 - rewrite Nat.sub_0_r. exact (top0 k K).
 - destruct i as [|[|e]].
   + replace (k-5-1) with (k-6) by lia. exact (top1 k K).
   + replace (k-5-2) with (k-7) by lia. exact (top2 k K).
   + specialize (IH ltac:(lia)). replace (k-5-S (S e)) with (S (k-5-S (S (S e)))) in IH by lia.
     pose proof (lin3xw7_link.down_safe k (k-5-S (S (S e))) _ ltac:(lia) ltac:(lia) IH) as D.
     pose proof (lin3xw7_top.Lk_pos (S (S e))) as P.
     replace (4*(Lk (S (S e))-1+3)) with (Lk (S (S (S e)))-1) in D by (change (Lk (S (S (S e)))) with (4*Lk (S (S e))+9);lia). exact D.
Qed.

Theorem top_safe k : 8<=k -> lin3xw7_top.TopSafe k.
Proof.
 intro K. split;[|split;[exact (top0 k K)|split;[exact (top1 k K)|exact (top2 k K)]]].
 apply lin3xw9_root.deadline;[exact K|]. pose proof (prices_low k K (k-5) (le_n _)) as P. replace (k-5-(k-5)) with 0 in P by lia. exact P.
Qed.

Theorem nat_up k : 9<=k -> lin3xw3_top.NatUp k.
Proof.
 intro K. exists 3364. split;[lia|]. pose proof (lin3xw9_base.high_top3 (k-9)) as H. replace (k-9+9) with k in H by lia. replace (S (k-9)) with (k-8) in H by lia.
 pose proof (lin3w11_rows.row_paid k (k-8) (rD k (k-8)) (rR k (k-8)) 3364 ltac:(lia) (lin3xu0_row.row_is k (k-8) ltac:(lia) ltac:(lia)) H) as P.
 exact (lin3xu0_row.over_toll k (k-8) _ ltac:(lia) ltac:(lia) P).
Qed.

Theorem natlow k : 8<=k -> lin3xw3_top.NatLow k.
Proof. intro K. exact (lin3xw7_top.natlow_of_top k K (top_safe k K)). Qed.

Theorem top_dates k : 9<=k -> lin3xv6_cover.topDates k.
Proof. intro K. exact (lin3xw3_top.top_of k ltac:(lia) (natlow k ltac:(lia)) (nat_up k K)). Qed.
