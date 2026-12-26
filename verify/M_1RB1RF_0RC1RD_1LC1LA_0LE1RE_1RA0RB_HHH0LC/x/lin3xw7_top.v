(* lin3xw7_top (stage lin3xw7): NatLow (lin3xw3_top) FROM THREE PRICES AT THE TOP ROWS.
   TopSafe k: row 0's deadline >= Lk (k-5), and the top rows are under their ceilings at the last date before their floor:
   row k-5 at 48, row k-6 at 206, row k-7 at 837.  Then every deeper row j is under its ceiling before Lk (k-5-j) (lin3xw7_link.down_safe:
   Lk (d+1) - 1 = 4 (Lk d - 1 + 3) from d = 2 on).  So NatLow is three single-price facts, plus the root's deadline. *)
From L3 Require lin3xu0_row lin3xw3_top lin3xw7_link lin3e570_row lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation dM := lin3e41_tow.dM.
Local Notation Lk := lin3xw3_top.Lk.

Definition TopSafe (k:nat) : Prop :=
 Lk (k-5)<=rM k 0 /\ (rowPrice (rD k (k-5)) (rR k (k-5)) 48<=dM (rD k (k-5)))%Z /\
 (rowPrice (rD k (k-6)) (rR k (k-6)) 206<=dM (rD k (k-6)))%Z /\ (rowPrice (rD k (k-7)) (rR k (k-7)) 837<=dM (rD k (k-7)))%Z.

Lemma Lk_pos d : 49<=Lk d.
Proof.
 destruct d as [|[|e]];cbn;try lia. change (49<=lin3xw3_top.Lthree e). induction e as [|e IH];cbn [lin3xw3_top.Lthree];lia.
Qed.

Theorem natlow_of_top k : 8<=k -> TopSafe k -> lin3xw3_top.NatLow k.
Proof.
 intros K (R0 & S0 & S1 & S2). split;[exact R0|].
 assert (G:forall i,i<=k-5 -> (rowPrice (rD k (k-5-i)) (rR k (k-5-i)) (Lk i-1)<=dM (rD k (k-5-i)))%Z).
 { intro i. induction i as [|i IH];intro I.
   - rewrite Nat.sub_0_r. exact S0.
   - destruct i as [|[|e]].
     + replace (k-5-1) with (k-6) by lia. exact S1.
     + replace (k-5-2) with (k-7) by lia. exact S2.
     + specialize (IH ltac:(lia)). replace (k-5-S (S e)) with (S (k-5-S (S (S e)))) in IH by lia.
       pose proof (lin3xw7_link.down_safe k (k-5-S (S (S e))) _ ltac:(lia) ltac:(lia) IH) as D.
       pose proof (Lk_pos (S (S e))) as P.
       replace (4*(Lk (S (S e))-1+3)) with (Lk (S (S (S e)))-1) in D by (change (Lk (S (S (S e)))) with (4*Lk (S (S e))+9);lia). exact D. }
 intros j J h H. pose proof (G (k-5-j) ltac:(lia)) as Gj. replace (k-5-(k-5-j)) with j in Gj by lia.
 refine (Z.le_trans _ _ _ (lin3xw7_link.price_mono k j h (Lk (k-5-j)-1) ltac:(lia) ltac:(lia) ltac:(lia)) Gj).
Qed.
