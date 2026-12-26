From BusyCoq Require BB62 TM.
From L3 Require lin3xd8_line lin3w48_c_y01h_level lin3ex6u_base lin3ex6u_level lin3x91_level lin3x43_level lin3x75_level lin3xb4_level lin3xb7_level lin3xd0_level lin3xd3_level lin3w48_c_x40_level lin3w48_c_y01g_num.
From L3 Require lin3exe_level lin3exe_one lin3exe_zero lin3exe_occ lin3exe_all lin3exe_keep lin3exeb_level lin3exeb_short lin3exeb_all lin3exeb_keep lin3xe1_wire lin3xe5_level lin3xf2_level lin3xg4_level lin3xg2_branch lin3xg2_level lin3xg2_dates lin3xg2_wide lin3xg3_level lin3xg3_wide lin3xh4_wide lin3xf3_level lin3xf3_olevel lin3xf3_qlevel lin3xf3_keep lin3xf4_level.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3y01h_cap lin3exe_keep.
Local Open Scope nat_scope.
(* lin3xh0_line: ONE checker for every line level with a rechecked branch.  N = INDEX = level - 4 (the premise is lineEntry (N-1) (N-4)); every branch forms the level value itself.
   Two record types, so the table is a SUM:
     Line r : lin3ex6u_base.LineLevel;   Occ r : lin3exe_occ.OccLevel (level 85's shape: CrossFour over an occupied root, C = 4m+13)
   Branches on Line: lineSW (lineS with 197's switch stop; lineWide with lineT, lineX, lineY, lineM, lineDates, lineR inside), liftAll (liftLine inside), liftZero, lineOneT, shortLineT, crossLine, lowLine, lowOne, lineLow (lineU = lineLow or lineY), shortLine (lin3xh4: the short merge to 412, 201).
   NO branch is capped at 166: the old capped checkers are reached through lin3exe_keep.conv / convO by the keep theorems.
   The linear-time twins are evaluated; only a case split into the branches' own theorems. *)
Inductive anyLine := Line (r:lin3ex6u_base.LineLevel) | Occ (r:lin3exe_occ.OccLevel).
Definition lineAny (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if lin3exeb_level.liftAllF N r then true else if lin3exe_zero.liftZeroF N r then true else if lin3exe_one.lineOneT N r then true else if lin3exeb_short.shortLineF N r then true
 else if lin3xf3_level.crossLineF N r then true else if lin3xf3_olevel.lowLineF N r then true else if lin3xf3_qlevel.lowOneF N r then true else if lin3xf4_level.lineLowF N r then true
 else if lin3xh4_wide.shortLineF N r then true else if lin3xg3_level.lineSF N r then true else lin3xg2_wide.lineWideF N r.
Definition allL2 (N:nat) (t:anyLine) : bool := match t with Line r => lineAny N r | Occ r => lin3exe_occ.levelF N r end.
Theorem all_levelL2 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allL2 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. destruct t as [r|r];cbn [allL2] in H.
 2:{ rewrite lin3exe_occ.occ_eq in H. exact (lin3exe_occ.occupied_level N r src dst0 Start Run En H). }
 unfold lineAny in H.
 destruct (lin3exeb_level.liftAllF N r) eqn:E1;[rewrite lin3exeb_level.lift_all_eq in E1;exact (lin3exeb_level.lift_all_level N r src dst0 Start Run En E1)|].
 destruct (lin3exe_zero.liftZeroF N r) eqn:E2;[rewrite lin3exe_zero.zero_eq in E2;exact (lin3exe_zero.zero_level N r src dst0 Start Run En E2)|].
 destruct (lin3exe_one.lineOneT N r) eqn:E3;[exact (lin3exe_one.line_level_one N r src dst0 Start Run En E3)|].
 destruct (lin3exeb_short.shortLineF N r) eqn:E4;[rewrite lin3exeb_short.short_eq in E4;exact (lin3exeb_short.short_level N r src dst0 E4 Start Run En)|].
 destruct (lin3xf3_level.crossLineF N r) eqn:E5;[rewrite lin3xf3_level.cross_eq in E5;exact (lin3xf3_level.cross_level N r src dst0 Start Run En E5)|].
 destruct (lin3xf3_olevel.lowLineF N r) eqn:E6;[rewrite lin3xf3_olevel.low_eq in E6;exact (lin3xf3_olevel.low_level N r src dst0 Start Run En E6)|].
 destruct (lin3xf3_qlevel.lowOneF N r) eqn:E7;[rewrite lin3xf3_qlevel.one_eq in E7;exact (lin3xf3_qlevel.one_level N r src dst0 Start Run En E7)|].
 destruct (lin3xf4_level.lineLowF N r) eqn:E8.
 { rewrite lin3xf4_level.low_eq in E8. refine (lin3xf4_level.lineU_level N r src dst0 Start Run En _). unfold lin3xf4_level.lineU. rewrite E8. reflexivity. }
 destruct (lin3xh4_wide.shortLineF N r) eqn:E9;[rewrite lin3xh4_wide.shortLine_eq in E9;exact (lin3xh4_wide.shortLine_level N r src dst0 Start Run En E9)|].
 refine (lin3xg3_wide.lineSW_level N r src dst0 Start Run En _). unfold lin3xg3_wide.lineSW. rewrite <-lin3xg3_level.lineS_eq,<-lin3xg2_wide.lineWide_eq. exact H.
Qed.
(* KEEP: whatever a branch checker accepted is accepted *)
Ltac into H := unfold lineAny;repeat (first [rewrite H;reflexivity|exact H|match goal with |- (if ?b then true else _)=true => destruct b;[reflexivity|] end]).
Theorem keep_wide N r : lin3xg2_wide.lineWide N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3xg2_wide.lineWide_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_lineS N r : lin3xg3_level.lineS N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3xg3_level.lineS_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_lineSW N r : lin3xg3_wide.lineSW N r=true -> allL2 N (Line r)=true.
Proof. intro H. unfold lin3xg3_wide.lineSW in H. destruct (lin3xg3_level.lineS N r) eqn:E;[exact (keep_lineS N r E)|exact (keep_wide N r H)]. Qed.
Theorem keep_shortLine N r : lin3xh4_wide.shortLine N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3xh4_wide.shortLine_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_lineShort N r : lin3xh4_wide.lineShort N r=true -> allL2 N (Line r)=true.
Proof. intro H. unfold lin3xh4_wide.lineShort,lin3xh4_wide.shortOver in H. destruct (lin3xh4_wide.shortLine N r) eqn:E;[exact (keep_shortLine N r E)|exact (keep_lineSW N r H)]. Qed.
Lemma dates_sel N r : lin3xg2_dates.lineDates N r=true -> lin3xg2_wide.mergeSel r=false.
Proof.
 intro H. destruct (lin3xg2_wide.mergeSel r) eqn:Se;[exfalso|reflexivity]. destruct r as [R S M t Q u l]. unfold lin3xg2_wide.mergeSel in Se. cbn [lin3ex6u_base.lR lin3ex6u_base.lT] in Se.
 destruct R;try discriminate Se. destruct t as [|[|t]];try discriminate Se.
 unfold lin3xg2_dates.lineDates,lin3xg2_level.lineG,lin3xg2_level.fourPassG,lin3xg2_level.lineTG,lin3xg2_level.baseG in H.
 destruct S;cbn [lin3ex6u_base.lR lin3ex6u_base.lS] in H;rewrite !lazy_and in H;
  unfold lin3xe1_wire.asPass,lin3xe5_level.rootT32 in H;cbn [lin3ex6u_base.lR lin3ex6u_base.lT] in H;destruct H as (_ & ((_ & (_ & F)) & _));discriminate F.
Qed.
Theorem keep_dates N r : lin3xg2_dates.lineDates N r=true -> allL2 N (Line r)=true.
Proof. intro H. apply keep_wide. unfold lin3xg2_wide.lineWide,lin3xg2_branch.extG. rewrite (dates_sel N r H). exact H. Qed.
Theorem keep_lineR N r : lin3xg4_level.lineR N r=true -> allL2 N (Line r)=true.
Proof. intro H. exact (keep_wide N r (lin3xg2_wide.lineWide_keep N r H)). Qed.
Theorem keep_lineM N r : lin3xf2_level.lineM N r=true -> allL2 N (Line r)=true.
Proof. intro H. exact (keep_lineR N r (lin3xg4_level.lineR_keep N r H)). Qed.
Theorem keep_lineY N r : lin3xe5_level.lineY N r=true -> allL2 N (Line r)=true.
Proof. intro H. exact (keep_lineM N r (lin3xf2_level.lineM_keep N r H)). Qed.
Theorem keep_lineX N r : lin3xe1_wire.lineX N r=true -> allL2 N (Line r)=true.
Proof. intro H. exact (keep_lineY N r (lin3xe5_level.lineY_keep N r H)). Qed.
Theorem keep_lineT N r : lin3ex6u_level.lineT N r=true -> allL2 N (Line r)=true.
Proof. intro H. exact (keep_lineX N r (lin3xe1_wire.lineX_keep N r H)). Qed.
Theorem keep_liftAll N r : lin3exeb_level.liftAll N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3exeb_level.lift_all_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_liftLine N r : lin3exe_level.liftLine N r=true -> allL2 N (Line r)=true.
Proof. intro H. exact (keep_liftAll N r (lin3exeb_level.lift_all_wider N r H)). Qed.
Theorem keep_zero N r : lin3exe_zero.liftZero N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3exe_zero.zero_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_one N r : lin3exe_one.lineOneT N r=true -> allL2 N (Line r)=true.
Proof. intro H. cbn [allL2]. into H. Qed.
Theorem keep_short N r : lin3exeb_short.shortLineT N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3exeb_short.short_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_cross N r : lin3xf3_level.crossLine N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3xf3_level.cross_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_lowLine N r : lin3xf3_olevel.lowLine N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3xf3_olevel.low_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_lowOne N r : lin3xf3_qlevel.lowOne N r=true -> allL2 N (Line r)=true.
Proof. intro H. rewrite <-lin3xf3_qlevel.one_eq in H. cbn [allL2]. into H. Qed.
Theorem keep_lineU N r : lin3xf4_level.lineU N r=true -> allL2 N (Line r)=true.
Proof.
 intro H. unfold lin3xf4_level.lineU in H. destruct (lin3xf4_level.lineLow N r) eqn:E;[|exact (keep_lineY N r H)].
 rewrite <-lin3xf4_level.low_eq in E. cbn [allL2]. into E.
Qed.
Theorem keep_lineW N r : lin3exeb_all.lineW N r=true -> allL2 N (Line r)=true.
Proof.
 intro H. unfold lin3exeb_all.lineW,lin3exe_all.lineV in H. repeat rewrite Bool.orb_true_iff in H.
 destruct H as [[[[H|H]|H]|H]|H];[exact (keep_lineT N r H)|exact (keep_liftLine N r H)|exact (keep_one N r H)|exact (keep_zero N r H)|exact (keep_liftAll N r H)].
Qed.
Theorem keep_occ N r : lin3exe_occ.levelT N r=true -> allL2 N (Occ r)=true.
Proof. intro H. rewrite <-lin3exe_occ.occ_eq in H. exact H. Qed.
(* the old, capped checkers, through the record conversions of lin3exe_keep *)
Theorem keep_occ_old N r : lin3w48_c_x40_level.levelT N r=true -> allL2 N (Occ (convO r))=true.
Proof. intro H. exact (keep_occ N _ (occ_keep N r H)). Qed.
Theorem keep_liftAll_old N r : lin3xd3_level.liftAll N r=true -> allL2 N (Line (conv r))=true.
Proof.
 intro H. apply keep_liftAll. unfold lin3xd3_level.liftAll,lin3x43_level.liftBase in H. repeat rewrite lazy_and in H. destruct H as (S0 & ((((A & B) & E) & F) & G)).
 destruct (table_keep _ _ (class_cap _ _ B) G) as (G1 & L). unfold lin3exeb_level.liftAll,lin3exe_level.liftBase. repeat rewrite lazy_and.
 exact (conj S0 (conj (conj (conj (conj (stepL_keep _ A) (class_keep _ _ B L)) (size_keep _ _ E)) (roots_old _ _ F)) G1)).
Qed.
Theorem keep_allL N r : lin3xd8_line.allL N r=true -> allL2 N (Line (conv r))=true.
Proof.
 intro H. unfold lin3xd8_line.allL in H.
 destruct (lin3x91_level.lineF N r) eqn:E1;[rewrite lin3x91_level.line_eq in E1;exact (keep_lineT _ _ (line_keep _ _ E1))|].
 destruct (lin3ex6u_level.lineF N (lin3xd8_line.toU r)) eqn:E2;[rewrite lin3ex6u_level.line_eq in E2;exact (keep_lineT _ _ E2)|].
 destruct (lin3x43_level.liftF N r) eqn:E3;[rewrite lin3x43_level.lift_eq in E3;exact (keep_liftLine _ _ (lift_keep _ _ E3))|].
 destruct (lin3xb4_level.liftZeroF N r) eqn:E4;[rewrite lin3xb4_level.zero_eq in E4;exact (keep_zero _ _ (zero_keep _ _ E4))|].
 destruct (lin3x75_level.lineOneT N r) eqn:E5;[exact (keep_one _ _ (one_keep _ _ E5))|].
 destruct (lin3xb7_level.crossLineF N r) eqn:E6;[rewrite lin3xb7_level.cross_eq in E6;exact (keep_cross _ _ (lin3xf3_keep.cross_keep _ _ E6))|].
 rewrite lin3xd0_level.short_eq in H. exact (keep_short _ _ (lin3exeb_keep.short_keep _ _ H)).
Qed.
