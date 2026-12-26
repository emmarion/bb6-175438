(* lin3yb7_w_yb1_line6 (stage lin3yb1), written by work/lin3yb1/gen_line6.py: THE LINE LEVEL WITHOUT ROOT_three_tall, GAP_carry_tall AND ROOT_occ_one, on lin3yb7_w_yb1_ckind6 and lin3xy3_cover.occ_one_law.  k = level N = 1 mod 4, k >= 9.
   rootGap6    : ROOT_extra, ROOT_three_high.    ownGap5, rowsGapL5 : lin3yb7_w_xy1_line4.ownGap4, rowsGapL4 without GAP_carry_tall.
   rootStep A  : the roots in A step behind any exit of the line, or ownGap5.  low_step (low3), missing_step, occ_step; plain_step: from a rootLaw at rootS k; law_step: from lin3yb1_mroot.lawful; step_or: two parts make one.
   line_levelG : TO JOIN COVERS: root parts A with rootGap6 in A or B give stepAt, or lineGap3, or B, or rowsGapL5.
   line_level6 : A empty: stepAt k, or lineGap3 k, or rootGap6 k, or rowsGapL5 k.   gap6_in : its list lies in the list of line_level5.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3e227_upper lin3e573_order lin3e570_row lin3e659_bound lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3h68_root lin3f27_link lin3f27_fold lin3x03_mid lin3x10_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xw5_facts lin3xw5_cover lin3xw5_use lin3xx2_rest lin3xx2_cover lin3ya1_rung lin3ya1_cond lin3ex1_levels lin3yb1_own lin3yb1_root lin3yb1_line lin3yb1_line2 lin3yb7_w_yb1_line3 lin3yb7_w_xy1_line4 lin3yb7_w_yb1_grow5 lin3yb1_mlaw lin3yb1_mroot lin3xy3_cover lin3yb7_w_yb1_ckind6 lin3yb7_w_yb1_line5 lin3yb1_cover lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb7_w_yb1_ckind lin3yb1_date lin3yb1_step2 lin3yb1_low lin3yb1_grow3 lin3ex6u_y01h_orbit lin3h05_origin lin3h17_e546_gate lin3h78_wide.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e35_kap lin3e20_zone lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Opaque lin3h68_root.rootDateL lastTurnL.
From L3 Require Import lin3yb1_cover.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Definition rootGap6 (k:nat) : Prop := lin3yb1_root.ROOT_extra k \/ lin3yb1_line2.ROOT_three_high k.
Definition ownGap5 (k:nat) : Prop := let m:=rootM k in
 GAP_miss k m \/ GAP_edge k m \/ GAP_spent_high k m \/ (GAP_carry_top k m \/ GAP_carry_mid k m \/ GAP_carry_tied k m) \/ GAP_spent_mid k m \/ GAP_two_tie k m \/ ROWGAP_date k m.
Theorem own5_in k : ownGap5 k -> lin3yb7_w_xy1_line4.ownGap4 k.
Proof. unfold ownGap5,lin3yb7_w_xy1_line4.ownGap4. cbv zeta. tauto. Qed.
Definition own5_dec k : {ownGap5 k}+{~ownGap5 k}.
Proof.
 unfold ownGap5,GAP_miss,GAP_edge,GAP_spent_high,lin3yb7_w_yb1_line3.GAP_carry_top,lin3yb7_w_yb1_line3.GAP_carry_mid,lin3yb7_w_yb1_line3.GAP_carry_tied,GAP_spent_mid,GAP_two_tie,ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,
  lin3yb7_w_yb1_ckind.carry_top,lin3yb7_w_yb1_ckind.carry_mid,lin3yb7_w_yb1_ckind.carry_tied,lin3yb1_kind.row_miss,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry,lin3yb1_kind.row_high2,lin3yb1_kind.row_mid2. cbv zeta. dec.
Defined.
Lemma own_off5 k : 9<=k -> ~ownGap5 k -> let m:=rootM k in lin3yb1_date.topDatesL k m /\ lin3yb1_date.lU k m 0<m /\ (forall i,i+5<=k -> ~lin3yb7_w_yb1_ckind6.rowGapC k m i) /\
 exists c,c<k-6 /\ lin3ex6u_y01h_orbit.rowSizes k (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m) c (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) /\ lin3ex6u_y01h_orbit.rowTies (k-6) c (lin3yb1_date.hf k m) (lin3yb1_date.sf k m).
Proof.
 intros K9 NG m. unfold ownGap5 in NG. cbv zeta in NG. fold m in NG.
 assert (Dd:{lin3yb1_date.topDatesL k m}+{~lin3yb1_date.topDatesL k m}) by (unfold lin3yb1_date.topDatesL;dec).
 destruct Dd as [Tp|Tp];[|exfalso;apply NG;do 6 right;right;exact Tp].
 split;[exact Tp|]. split;[destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [H|H];[exact H|exfalso;apply NG;do 5 right;left;unfold GAP_two_tie;lia]|].
 split.
 - intros i I [G|[G|[G|[G|[G|[G|G]]]]]];apply NG;
   [left|right;left|do 2 right;left|do 4 right;left|do 3 right;left;left|do 3 right;left;right;left|do 3 right;left;right;right];exists i;split;assumption.
 - apply (lin3yb1_date.cut_index k m K9 Tp). intro L. apply NG. do 6 right;left. exact L.
Qed.
Definition rowsGapL5 (k:nat) : Prop := (LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4)) /\ ownGap5 k.
(* A ROOT PART: the roots of the set A step behind any exit of the line, or a row gap is named *)
Definition rootStep (A:nat->Prop) : Prop := forall N z QE fr qe,9<=level N -> level N mod 4=1 -> N=S (S (S (S z))) -> 1<=z -> level N=S z+7 -> lastTurnL (level N)<=QE<=S (lastTurnL (level N)) ->
 (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP (level N)))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS (level N)) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS (level N)) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS (level N)) (S QE))) ->
 A (level N) -> stepFrom N \/ ownGap5 (level N).
Section Rows.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
(* rows up to five visits later than the exit, for step_ofX *)
Theorem rows5 QE : Q<=QE<=6+Q -> rowsGiven N (rootM k) (rootS k) QE \/ ownGap5 k.
Proof.
 intro Hq. destruct (own5_dec k) as [G|NG];[right;exact G|left]. destruct (own_off5 k K9 NG) as (Tp & NT & Ro & c & CM & Sz & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 exact (lin3yb7_w_yb1_ckind6.rows_offC N (rootM k) c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) (fun q H=>lin3yb1_own.own_limit N _ Kz K9 K41 q ltac:(lia)) Tp NT CM Sz Ti Ro
  (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) (rootS k) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS k) QE Kz K9 Tp Sr Hq)).
Qed.
Theorem bumped5 QE : Q<=QE<=6+Q -> rootC k=4*rootM k+15 -> (rootX k<=15*X k)%Z -> rowsBumpedG N (rootM k) (rootS k) QE \/ ownGap5 k.
Proof.
 intros Hq EC X15. destruct (own5_dec k) as [G|NG];[right;exact G|left]. destruct (own_off5 k K9 NG) as (Tp & NT & Ro & c & CM & Sz & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 exact (lin3yb7_w_yb1_ckind6.bumped_offC N (rootM k) c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) (fun q H=>lin3yb1_own.own_limit N _ Kz K9 K41 q ltac:(lia)) Tp NT CM Sz Ti Ro
  (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) (rootS k) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS k) QE Kz K9 Tp Sr Hq) EC X15).
Qed.
End Rows.
(* the low root of remainder 3: no case of row two is left *)
Theorem low_step : rootStep low3.
Proof.
 intros N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win (T3 & Np & L3). set (k:=level N) in *. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold k in Er,Bg,Ec.
 assert (EC:rootC k=4*rootM k+15) by lia. assert (X15:(rootX k<=15*X k)%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));lia).
 destruct (bumped5 N K9 K41 QE ltac:(fold k;lia) EC X15) as [R|G];[left|right;exact G]. fold k in R.
 assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;lia).
 rewrite Es in R,Win. assert (Cv:lin3x03_mid.cutDate (rootM k) 3=rootC k) by (unfold lin3x03_mid.cutDate;lia).
 subst k. exact (lin3yb1_line2.step_low N z (rootM (level N)) QE QE fr qe EN Z1 K9 K41 (lin3yb1_own.own_open N K9) (lin3yb1_own.own_depth N _ Kz K9) ltac:(lia) ltac:(lia) Zq (lin3yb1_low.low_own N (rootM (level N)) K7 EC ltac:(lia) L3)
    (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) Ex Nf R Win).
Qed.
(* a root law with a foot up to P + 3 deeper than the marks (lin3yb1_mroot.lawful), started at C + 1 *)
Theorem law_step (A:nat->Prop) : (forall N z,level N=z+7 -> 9<=level N -> level N mod 4=1 -> A (level N) -> rootS (level N)=S (rootC (level N)) /\ lin3yb1_mroot.lawful N) -> rootStep A.
Proof.
 intros Lw N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win H. destruct (Lw N _ Kz K9 K41 H) as (Es & Br & f & RL). set (k:=level N) in *.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_band N _ Kz K9) as (_ & _ & _ & B4 & B5 & _). fold k in Er,Bg,B4,B5.
 assert (Q2:S QE<=2*upperP k). { assert (Pu:upperP k=8*P0K k+16) by (unfold upperP,Pnx,PK;clear;lia). rewrite Pu. revert B4 B5 Hq. generalize (4^(5+S z)) (P0K k) (lastTurnL k). clear. intros. lia. }
 destruct (rows5 N K9 K41 (5+QE) ltac:(fold k;lia)) as [R|G];[left|right;exact G]. fold k in R. rewrite Es in R,Win.
 subst k. exact (lin3yb1_mlaw.step_ofX N z (rootM (level N)) (S (rootC (level N))) QE _ Br f fr qe EN Z1 K9 K41 (lin3yb1_own.own_open N K9) ltac:(lia) ltac:(lia) Q2 Zq RL Ex Nf R Win).
Qed.
Theorem missing_step : rootStep lin3yb7_w_yb1_line5.missing.
Proof.
 apply law_step. intros N z Kz K9 K41 Ms. split;[exact (lin3yb7_w_yb1_line5.miss_start _ Ms)|]. destruct Ms as [Ms|Ms];[exact (lin3yb1_mroot.miss_odd N _ Kz K9 K41 Ms)|exact (lin3yb1_mroot.miss_even N _ Kz K9 K41 Ms)].
Qed.
(* an ordinary root law at the root's own start *)
Theorem plain_step (A:nat->Prop) : (forall N z,level N=z+7 -> 9<=level N -> level N mod 4=1 -> A (level N) -> exists h Br f,lin3ya7_step.rootLaw N (rootM (level N)) (rootS (level N)) h Br (f,3)) -> rootStep A.
Proof.
 intros Lw N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win H. destruct (Lw N _ Kz K9 K41 H) as (h & Br & f & RL).
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg.
 destruct (rows5 N K9 K41 QE ltac:(lia)) as [R|G];[left|right;exact G].
 exact (lin3yb1_line.step_of N z (rootM (level N)) (rootS (level N)) QE QE h Br f fr qe EN Z1 K9 K41 (lin3yb1_own.own_open N K9) ltac:(lia) ltac:(lia) Zq RL Ex Nf R Win).
Qed.
(* the law of stage lin3xy3 *)
Theorem occ_step : rootStep lin3yb1_root.ROOT_occ_one.
Proof. apply plain_step. intros N z Kz K9 K41 H. exact (lin3xy3_cover.occ_one_law N z Kz K9 K41 H). Qed.
(* THE LEVEL FROM ANY COVER: B names what the root parts A leave of rootGap6 *)
Section Join.
Variables A B : nat->Prop.
Hypothesis Cov : forall k,9<=k -> k mod 4=1 -> rootGap6 k -> A k \/ B k.
Hypothesis St : rootStep A.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem behind6 z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 stepFrom N \/ B k \/ ownGap5 k.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win.
 assert (Use:forall D,rootStep D -> D k -> stepFrom N \/ B k \/ ownGap5 k) by (intros D SD H;destruct (SD N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win H) as [S|G];[left;exact S|right;right;exact G]).
 assert (Ld:{low3 k}+{~low3 k}).
 { unfold lin3yb1_line2.low3. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]]. }
 destruct Ld as [L|NL];[exact (Use _ low_step L)|].
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 destruct (lin3yb1_root.root_cover N _ Kz K9 K41 QE ltac:(lia) Zq) as [(h & Br & f & RL)|G].
 - destruct (rows5 N K9 K41 QE ltac:(lia)) as [R|G];[left|right;right;exact G].
   exact (lin3yb1_line.step_of N z (rootM k) (rootS k) QE QE h Br f fr qe EN Z1 K9 K41 (lin3yb1_own.own_open N K9) ltac:(lia) ltac:(lia) Zq RL Ex Nf R Win).
 - apply (lin3yb7_w_xy1_line4.gap_two N K9 K41 NL) in G. apply lin3yb7_w_yb1_line5.gap2_split in G. destruct G as [G|G];[|exact (Use _ missing_step G)].
   assert (G6:rootGap6 k \/ lin3yb1_root.ROOT_occ_one k) by (unfold rootGap6;destruct G as [G|[G|[G|(G & _)]]];[tauto|tauto|tauto|contradiction]). destruct G6 as [G6|G1];[|exact (Use _ occ_step G1)].
   destruct (Cov k K9 K41 G6) as [H|H];[exact (Use _ St H)|right;left;exact H].
Qed.
Theorem four_ends6 : LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N \/ B k \/ ownGap5 k.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. assert (Lt:rootS k<Q) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (behind6 z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _). intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - refine (behind6 z (S Q) _ _ EN Z1 Kz ltac:(lia) V (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) _). intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - refine (behind6 z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
 - destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & _). refine (behind6 z Q _ _ EN Z1 Kz ltac:(lia) Zq Ex ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Lemma ends_at6 k : 9<=k -> k mod 4=1 -> LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4) -> stepFrom (k-4) \/ B k \/ rowsGapL5 k.
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E. pose proof (four_ends6 (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) H) as F. rewrite E in F. unfold rowsGapL5. tauto.
Qed.
Theorem line_restsG k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>B j \/ rowsGapL5 j) k.
Proof. intros K9 K41. pose proof (ends_at6 k K9 K41) as F. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
(* THE LINE LEVEL *)
Theorem line_levelG k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ B k \/ rowsGapL5 k.
Proof.
 intros K9 K41. pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_restsG k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ B k \/ rowsGapL5 k).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_at6 k K9 K41 ltac:(tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
End Join.
Theorem none_step : rootStep (fun _=>False).
Proof. intros N z QE fr qe _ _ _ _ _ _ _ _ _ _ []. Qed.
Theorem line_rests6 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>rootGap6 j \/ rowsGapL5 j) k.
Proof. exact (line_restsG (fun _=>False) rootGap6 (fun j _ _ G=>or_intror G) none_step k). Qed.
Theorem line_level6 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ rootGap6 k \/ rowsGapL5 k.
Proof. exact (line_levelG (fun _=>False) rootGap6 (fun j _ _ G=>or_intror G) none_step k). Qed.
(* THE LIST LIES IN THE LIST OF line_level5 *)
Theorem gap6_in k : lineGap3 k \/ rootGap6 k \/ rowsGapL5 k -> lineGap3 k \/ lin3yb7_w_yb1_line5.rootGap5 k \/ lin3yb7_w_xy1_line4.rowsGapL4 k.
Proof. intros [G|[G|(E & G)]];[tauto|right;left;unfold rootGap6 in G;unfold lin3yb7_w_yb1_line5.rootGap5;tauto|right;right;split;[exact E|exact (own5_in k G)]]. Qed.
(* two root parts make one *)
Theorem step_or A B : rootStep A -> rootStep B -> rootStep (fun k=>A k \/ B k).
Proof. intros SA SB N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win [H|H];[exact (SA N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win H)|exact (SB N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win H)]. Qed.
