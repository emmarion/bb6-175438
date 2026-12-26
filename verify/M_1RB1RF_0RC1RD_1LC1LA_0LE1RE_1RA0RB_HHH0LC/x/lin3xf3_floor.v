From L3 Require lin3ex6u_base lin3w48_c_y01h_level lin3y01h_cap.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3y01h_cap.
(* lin3xf3_floor (by hand).  sizes_floor : below level 166 the old size test (index 1400) gives the new one (index 8 ka+400) and the root's floor, from the chain, size and tie tests alone
   (the argument of lin3exe_keep.rows_keep, which asks the whole row test of the ordinary branch; 125's branch has its own row test). *)
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Module O := lin3w48_c_y01h_level.
Module U := lin3ex6u_base.
Lemma all_of {A} (f:A->bool) l : (forall x,List.In x l -> f x=true) -> allZ f l=true.
Proof.
 induction l as [|y l IH];intro H;[reflexivity|]. cbn [allZ]. rewrite (H y (or_introl eq_refl)). apply IH. intros x X. exact (H x (or_intror X)).
Qed.
Section Rows.
Variables (ka M c:nat) (m hx qx:Z) (D:list Z).
Hypothesis K : (ka<=166)%nat.
Hypothesis Q0 : 0<=qx.
Hypothesis Ch : O.chainT M c m hx qx D=true.
Hypothesis Si : O.sizesT M c hx D=true.
Hypothesis Ti : O.tiesT M c D=true.
Lemma tz_h j : O.tz D j=9+4*O.hzOf D j+O.qzOf D j /\ 0<=O.qzOf D j<=3.
Proof. split;[reflexivity|exact (O.quo_range _)]. Qed.
Lemma c_M : (c<M)%nat.
Proof. pose proof Ch as H. unfold O.chainT in H. repeat rewrite lazy_and in H. apply Nat.ltb_lt. tauto. Qed.
Lemma last_cut : 1400<=O.hzOf D c -> 1728<=O.hzOf D c.
Proof.
 intro L. pose proof c_M as CM. pose proof Ti as H. unfold O.tiesT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & E).
 apply Z.eqb_eq in B. apply Z.ltb_lt in E.
 assert (Tie:forall j,(c<=j<M)%nat -> O.hzOf D j<=12+4*O.hzOf D (S j)).
 { intros j J. pose proof (O.all_seq _ _ _ A j ltac:(clear - J;lia)) as W. apply Z.eqb_eq in W. destruct (tz_h (S j)) as (V & P). rewrite V in W. clear - W P. lia. }
 destruct (Nat.le_gt_cases 4 (M-c)) as [F|F].
 - assert (P:4^4<=4^Z.of_nat (M-c)) by (apply Z.pow_le_mono_r;[reflexivity|clear - F;lia]). change (4^4) with 256 in P. clear - P E. lia.
 - exfalso. assert (Y:(M=S c \/ M=S (S c) \/ M=S (S (S c)))%nat) by (clear - F CM;lia).
   destruct Y as [Y|[Y|Y]];rewrite Y in *.
   + pose proof (Tie c ltac:(clear;lia)). lia.
   + pose proof (Tie c ltac:(clear;lia)). pose proof (Tie (S c) ltac:(clear;lia)). lia.
   + pose proof (Tie c ltac:(clear;lia)). pose proof (Tie (S c) ltac:(clear;lia)). pose proof (Tie (S (S c)) ltac:(clear;lia)). lia.
Qed.
Theorem sizes_floor : U.sizesT ka M c hx D=true /\ 1000+4*Z.of_nat ka<=m.
Proof.
 pose proof Ch as Ch0. unfold O.chainT in Ch0. repeat rewrite lazy_and in Ch0. destruct Ch0 as ((((A1 & A2) & _) & A4) & _). apply Z.ltb_lt in A1,A2.
 pose proof Si as Si0. unfold O.sizesT in Si0. repeat rewrite lazy_and in Si0. destruct Si0 as ((B1 & B2) & B3). apply Z.leb_le in B1.
 assert (Cu:forall j,(j<=c)%nat -> 1400<=O.hzOf D j).
 { intros j J. pose proof (O.all_seq _ _ _ B2 j ltac:(clear - J;lia)) as W. apply Z.leb_le in W. exact W. }
 assert (Cv:forall j,(j<=c)%nat -> 1728<=O.hzOf D j).
 { intros j J. destruct (Nat.eq_dec j c) as [->|Ne];[exact (last_cut (Cu c (le_n _)))|].
   pose proof (O.all_seq _ _ _ A4 j ltac:(clear - J Ne;lia)) as W. apply Z.ltb_lt in W. pose proof (Cu (S j) ltac:(clear - J Ne;lia)) as V.
   destruct (tz_h (S j)) as (V1 & V2). rewrite V1 in W. clear - W V V2. lia. }
 destruct (tz_h 0) as (V1 & V2). rewrite V1 in A2. pose proof (Cu 0%nat (Nat.le_0_l _)) as V3.
 split;[|clear - A1 B1 Q0 K;lia].
 unfold U.sizesT. repeat rewrite lazy_and. split;[split|exact B3].
 - apply Z.leb_le. clear - A2 V2 V3 K. lia.
 - apply all_of. intros j J. apply in_seq in J. apply Z.leb_le. pose proof (Cv j ltac:(clear - J;lia)) as W. change (U.hzOf D j) with (O.hzOf D j). clear - W K. lia.
Qed.
End Rows.
