From L3 Require lin3e221_loop lin3ex6u_base lin3ex6u_level lin3exe_level lin3exe_occ lin3exe_one lin3exe_zero lin3w48_c_x40_level lin3w48_c_y01g_num lin3w48_c_y01h_level lin3w48_linefast lin3x21_open lin3x34_open lin3x43_level lin3x75_level lin3x91_level lin3xb4_level.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
Module O := lin3w48_c_y01h_level.
Module U := lin3ex6u_base.
From L3 Require Import lin3y01h_cap.
Local Open Scope nat_scope.
Lemma all_of {A} (f:A->bool) l : (forall x,List.In x l -> f x=true) -> allZ f l=true.
Proof.
 induction l as [|y l IH];intro H;[reflexivity|]. cbn [allZ]. rewrite (H y (or_introl eq_refl)). apply IH. intros x X. exact (H x (or_intror X)).
Qed.
Definition newR (x:O.rootKind) : U.rootKind := match x with O.Ordinary => U.Ordinary | O.Lean => U.Lean | O.Empty => U.Empty end.
Definition newS (x:O.stopKind) : U.stopKind := match x with O.CrossOne => U.CrossOne | O.CrossTwo => U.CrossTwo | O.CrossFour => U.CrossFour | O.MergeShort => U.MergeShort
 | O.MergeFull => U.MergeFull | O.MergeLift => U.MergeLift | O.CrossThree => U.CrossThree | O.OtherPass => U.OtherPass end.
Definition conv (r:O.LineLevel) : U.LineLevel := U.Build_LineLevel (newR (O.lR r)) (newS (O.lS r)) (O.lM r) (O.lT r) (O.lQ r) (O.lU r) (O.lCut r).
Lemma open_small : forallb (fun i=>lin3x21_open.openTest (4*i+9)) (seq 0 17)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem open_all ka : 9<=ka<=166 -> ka mod 4=1 -> lin3x21_open.openTest ka=true.
Proof.
 intros K H. destruct (Nat.le_gt_cases ka 74) as [L|L];[|exact (lin3x34_open.open_lines ka (conj L (proj2 K)) H)].
 pose proof (Nat.div_mod_eq ka 4) as E. rewrite H in E.
 pose proof (proj1 (forallb_forall _ _) open_small (ka/4-2) ltac:(apply in_seq;clear - E K L;lia)) as T. cbv beta in T.
 replace (4*(ka/4-2)+9) with ka in T by (clear - E K;lia). exact T.
Qed.
Section Rows.
Local Open Scope Z_scope.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z) (C Q:Z).
Hypothesis K : (ka<=166)%nat.
Hypothesis Q0 : 0<=qx.
Hypothesis T : O.rowsT ka M c X m hx qx D C Q=true.
Lemma old_parts : O.numsT ka M c X m hx qx D=true /\ O.chainT M c m hx qx D=true /\ O.sizesT M c hx D=true /\ O.tiesT M c D=true /\ O.growT M X m hx qx D C Q=true /\ O.frontT M c qx D=true.
Proof. pose proof T as H. unfold O.rowsT in H. repeat rewrite lazy_and in H. tauto. Qed.
Lemma tz_h j : O.tz D j=9+4*O.hzOf D j+O.qzOf D j /\ 0<=O.qzOf D j<=3.
Proof. split;[reflexivity|exact (O.quo_range _)]. Qed.
Lemma c_M : (c<M)%nat.
Proof. pose proof (proj1 (proj2 old_parts)) as H. unfold O.chainT in H. repeat rewrite lazy_and in H. apply Nat.ltb_lt. tauto. Qed.
Lemma last_cut : 1400<=O.hzOf D c -> 1728<=O.hzOf D c.
Proof.
 intro L. pose proof c_M as CM. pose proof (proj1 (proj2 (proj2 (proj2 old_parts)))) as H. unfold O.tiesT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & E).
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
Theorem rows_keep : U.rowsT ka M c X m hx qx D C Q=true /\ 1000+4*Z.of_nat ka<=m.
Proof.
 destruct old_parts as (Nu & Ch & Si & Ti & Gr & Fr).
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
 assert (Sn:U.sizesT ka M c hx D=true).
 { unfold U.sizesT. repeat rewrite lazy_and. split;[split|exact B3].
   - apply Z.leb_le. clear - A2 V2 V3 K. lia.
   - apply all_of. intros j J. apply in_seq in J. apply Z.leb_le. pose proof (Cv j ltac:(clear - J;lia)) as W. change (U.hzOf D j) with (O.hzOf D j). clear - W K. lia. }
 unfold U.rowsT. repeat rewrite lazy_and. repeat split;[exact Ch|exact Sn|exact Ti|exact Gr|exact Fr|exact Nu].
Qed.
End Rows.
Section Line.
Variables (N:nat) (r:O.LineLevel).
Local Notation ka := (lin3e221_loop.level N).
Lemma table_keep : ka<=166 -> O.tableT N r=true -> U.tableT N (conv r)=true /\ (1000+4*Z.of_nat ka<=O.lM r)%Z.
Proof.
 intros K H. unfold O.tableT in H. destruct (rows_keep _ _ _ _ _ _ _ _ _ _ K (proj1 (O.quo_range _)) H) as (A & B). split;[|exact B].
 destruct r as [R S M t Q u l]. destruct R,S;exact A.
Qed.
Lemma class_keep : O.classT N r=true -> (1000+4*Z.of_nat ka<=O.lM r)%Z -> U.classT N (conv r)=true.
Proof.
 intros H L. unfold O.classT in H. repeat rewrite lazy_and in H. destruct H as (((A & B) & E) & _). pose proof A as A1. pose proof B as B1. pose proof E as E1.
 apply Nat.leb_le in A1,B1. apply Nat.eqb_eq in E1. unfold U.classT. repeat rewrite lazy_and.
 split;[split;[split;[split;[exact A|]|]|exact E]|apply Z.leb_le;exact L].
 - apply open_all;[|exact E1]. split;[unfold lin3e221_loop.level;clear - A1;lia|exact B1].
 - apply Z.leb_le. clear - B1. lia.
Qed.
Lemma class_cap : O.classT N r=true -> ka<=166.
Proof. intro H. unfold O.classT in H. repeat rewrite lazy_and in H. apply Nat.leb_le. tauto. Qed.
Lemma step_keep : O.stepT r=true -> U.stepT (conv r)=true. Proof. destruct r as [R S M t Q u l]. destruct R,S;exact (fun H=>H). Qed.
Lemma stop_keep : O.stopT N r=true -> U.stopT N (conv r)=true. Proof. destruct r as [R S M t Q u l]. destruct S;exact (fun H=>H). Qed.
Lemma size_keep : lin3w48_c_y01g_num.sizeT (O.slotE (O.lS r)) N (N-3) (O.lQ r) (O.endZ r) (O.startZ r)=true ->
 lin3w48_c_y01g_num.sizeT (U.slotE (U.lS (conv r))) N (N-3) (U.lQ (conv r)) (U.endZ (conv r)) (U.startZ (conv r))=true.
Proof. destruct r as [R S M t Q u l]. destruct R,S;exact (fun H=>H). Qed.
Lemma root_sharp : lin3x91_level.rootT N r=true -> lin3ex6u_level.rootT N (conv r)=true.
Proof. destruct r as [R S M t Q u l]. destruct R;exact (fun H=>H). Qed.
Lemma roots_sharp : lin3x91_level.rootsT N r=true -> lin3ex6u_level.rootsT N (conv r)=true.
Proof. destruct r as [R S M t Q u l]. destruct R,S;exact (fun H=>H). Qed.
Lemma roots_old : O.rootsT N r=true -> lin3ex6u_level.rootsT N (conv r)=true.
Proof. intro H. exact (roots_sharp (lin3x91_level.roots_keep N r H)). Qed.
Lemma base_keep : lin3x91_level.baseT N r=true -> lin3ex6u_level.baseT N (conv r)=true.
Proof.
 intro H. unfold lin3x91_level.baseT in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 destruct (table_keep (class_cap B) G) as (G1 & L). unfold lin3ex6u_level.baseT. repeat rewrite lazy_and.
 exact (conj (conj (conj (conj (step_keep A) (class_keep B L)) (size_keep E)) (roots_sharp F)) G1).
Qed.
Theorem line_keep : lin3x91_level.lineT N r=true -> lin3ex6u_level.lineT N (conv r)=true.
Proof.
 intro H. unfold lin3x91_level.lineT in H. rewrite lazy_and in H. destruct H as (A & B). unfold lin3ex6u_level.lineT. rewrite lazy_and. exact (conj (stop_keep A) (base_keep B)).
Qed.
Theorem line_keep0 : O.lineT N r=true -> lin3ex6u_level.lineT N (conv r)=true.
Proof. intro H. exact (line_keep (lin3x91_level.keep N r H)). Qed.
Lemma stepL_keep : lin3x43_level.stepL r=true -> lin3exe_level.stepL (conv r)=true.
Proof. destruct r as [R S M t Q u l]. destruct R,S;exact (fun H=>H). Qed.
Theorem lift_keep : lin3x43_level.liftLine N r=true -> lin3exe_level.liftLine N (conv r)=true.
Proof.
 intro H. unfold lin3x43_level.liftLine,lin3x43_level.liftBase in H. repeat rewrite lazy_and in H. destruct H as (S0 & ((((A & B) & E) & F) & G)).
 destruct (table_keep (class_cap B) G) as (G1 & L). unfold lin3exe_level.liftLine,lin3exe_level.liftBase. repeat rewrite lazy_and.
 exact (conj (stop_keep S0) (conj (conj (conj (conj (stepL_keep A) (class_keep B L)) (size_keep E)) (roots_old F)) G1)).
Qed.
Theorem one_keep : lin3x75_level.lineOneT N r=true -> lin3exe_one.lineOneT N (conv r)=true.
Proof.
 intro H. unfold lin3x75_level.lineOneT in H. rewrite lazy_and in H. destruct H as (A & B). unfold lin3exe_one.lineOneT. rewrite lazy_and. split.
 - revert A. destruct r as [R S M t Q u l]. destruct S;exact (fun H=>H).
 - rewrite lin3exe_one.base_eq. apply base_keep. rewrite lin3w48_linefast.base_eq in B. unfold O.baseT in B. unfold lin3x91_level.baseT.
   repeat rewrite lazy_and in B. repeat rewrite lazy_and. destruct B as ((B1 & F) & G). exact (conj (conj B1 (lin3x91_level.roots_keep N r F)) G).
Qed.
Lemma rootsZ_keep : lin3xb4_level.rootsZ N r=true -> lin3exe_zero.rootsZ N (conv r)=true.
Proof. destruct r as [R S M t Q u l]. destruct R,S;exact (fun H=>H). Qed.
Theorem zero_keep : lin3xb4_level.liftZero N r=true -> lin3exe_zero.liftZero N (conv r)=true.
Proof.
 intro H. unfold lin3xb4_level.liftZero,lin3xb4_level.zeroBase in H. repeat rewrite lazy_and in H. destruct H as (S0 & ((((A & B) & E) & F) & G)).
 destruct (table_keep (class_cap B) G) as (G1 & L). unfold lin3exe_zero.liftZero,lin3exe_zero.zeroBase. repeat rewrite lazy_and.
 exact (conj (stop_keep S0) (conj (conj (conj (conj (stepL_keep A) (class_keep B L)) (size_keep E)) (rootsZ_keep F)) G1)).
Qed.
End Line.
Definition convO (r:lin3w48_c_x40_level.OccLevel) : lin3exe_occ.OccLevel :=
 lin3exe_occ.Build_OccLevel (lin3w48_c_x40_level.oM r) (lin3w48_c_x40_level.oQ r) (lin3w48_c_x40_level.oU r) (lin3w48_c_x40_level.oCut r).
Theorem occ_keep N r : lin3w48_c_x40_level.levelT N r=true -> lin3exe_occ.levelT N (convO r)=true.
Proof.
 intro H. unfold lin3w48_c_x40_level.levelT in H. repeat rewrite lazy_and in H. destruct H as ((((A & B) & E) & F) & G).
 unfold lin3w48_c_x40_level.classO in B. repeat rewrite lazy_and in B. destruct B as (((B1 & B2) & B3) & _). pose proof B1 as C1. pose proof B2 as C2. pose proof B3 as C3.
 apply Nat.leb_le in C1,C2. apply Nat.eqb_eq in C3.
 unfold lin3w48_c_x40_level.tableO in G. destruct (rows_keep _ _ _ _ _ _ _ _ _ _ C2 (proj1 (O.quo_range _)) G) as (G1 & L).
 unfold lin3exe_occ.levelT. repeat rewrite lazy_and. split;[split;[split;[split;[exact A|]|exact E]|exact F]|exact G1].
 unfold lin3exe_occ.classO. repeat rewrite lazy_and. split;[split;[split;[split;[exact B1|]|]|exact B3]|apply Z.leb_le;exact L].
 - apply open_all;[|exact C3]. split;[unfold lin3e221_loop.level;clear - C1;lia|exact C2].
 - apply Z.leb_le. clear - C2. lia.
Qed.
