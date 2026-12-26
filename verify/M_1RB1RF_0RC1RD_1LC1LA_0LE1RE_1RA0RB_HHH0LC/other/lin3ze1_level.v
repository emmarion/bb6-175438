(* lin3ze1_level (stage lin3ze1, by work/lin3ze1/gen.py; replaces lin3xz1_level): THE PINCH / FOLD LEVEL, NO GAP OF THE ROWS AND NO GAP OF THE STOP.
     row_state10 : k >= 9 at a pinch or fold: EVERY row j + 5 <= k has a state of lin3ze1_cover;  a one-short carrying row by lin3xz9_law.carry_one whether or not the row above is tied (that row is read from F1 by lin3ze1_read);
     reg_stop    : a stop at every such root;  text of lin3ya1_end.stop_all, proved again here so that lin3ya1_end can use this file without an import cycle;  lin3ya1_final is still loaded, through lin3xx5_cover;
     level_of    : lin3xz1_level.level_of over lin3ze1_cover;
     reg_step10  : lin3ex1_levels.stepAt k for every k >= 9 with k mod 4 = 2 or 3.      reg_or_gap10 : the same with the empty list ROWGAP10, in the shape of the earlier stages.
     Level a variable, no cap, no width.  Not a statement that the machine never halts: child and line are other levels. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ze1_cover lin3xx5_cover lin3yb3_cover lin3ya8_z_xv1_cover lin3xz1_rows lin3xz1_cover lin3xz9_gate lin3xz9_law lin3xz3_rowcov lin3xy4_cover lin3ya1_gaps lin3ya6_level6 lin3e83_law lin3xz1_walk lin3xz1_saved lin3xz1_miss lin3xz1_far lin3xz1_plain lin3xz1_spent lin3xz1_strip lin3xz1_band lin3xz3_adic lin3xz3_band lin3xz4_num lin3xw4_res lin3xw4_visit lin3xv4_visit lin3e772_rich lin3e767_fund lin3e767_walk lin3e566_stream lin3e645_wide lin3xu8_good lin3e774_third lin3e40_w4 lin3h101_row lin3e722_gap lin3e288_reserve lin3xy4_law lin3e305_room lin3i12_fee.
From L3 Require lin3xz2_num lin3xz2_row lin3xz2_tie lin3xy4_cut lin3xy4_pass lin3xy4_raise lin3xy4_state lin3xy4_rows lin3xy4_gate lin3xy4_grow lin3xy4_cell lin3h78_wide lin3w11_rows lin3xx7_cover lin3xi2_spent lin3xi2_seed lin3xi2_visit lin3e786_test lin3i49_final lin3f34_rows lin3xy1_near lin3xx7_law lin3xx7_pass lin3xy4_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_cover lin3xz1_state lin3ze1_cover.
From L3 Require Import lin3ya1_cond lin3ya1_parts lin3ya1_all lin3ex1_levels.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation again := lin3ya6_three.again.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation rowDate := lin3xw4_row.rowDate.
Local Notation Untied k j := (rU k j<rM k j).
Local Notation kk n0 := (level (S n0)).
Lemma level_five k : 9<=k -> level (S (k-5))=k. Proof. intro K. unfold level. lia. Qed.
Theorem lift_old n0 j st : let k:=level (S n0) in 7<=k -> j+5<=k -> lin3xy4_cover.GoodY k j st -> exists st',GoodT k j st'.
Proof.
 intros k K J (U13 & G). destruct st as [s|c Bd nx].
 - exists (Old s). exact (conj U13 G).
 - destruct G as (A & Tl & W). destruct c.
   + specialize (W eq_refl). exists (Any true (lin3xy4_rows.wideBody n0 j) (fun _ _=>FE)). split;[exact U13|]. split;[exact (old_any _ _ _ _ _ (lin3xy4_rows.any_wide n0 j K J W))|]. split;[exact Tl|]. intros _. exact (proj1 (proj2 W)).
   + exists (Any false Bd (fun _=>nx)). split;[exact U13|]. split;[exact (old_any _ _ _ _ _ A)|]. split;[exact Tl|discriminate].
Qed.
Theorem row_state10 k j : 9<=k -> k mod 4=2 \/ k mod 4=3 -> j+5<=k -> exists st,GoodT k j st.
Proof.
 intros K9 M J. pose proof (level_five k K9) as E. assert (Kz:level (S (k-5))=(k-7)+7) by (rewrite E;clear -K9;lia). assert (Z1:1<=k-7) by (clear -K9;lia).
 pose proof (lin3xz3_rowcov.row_state8 (k-5) j) as Q. pose proof (lift_old (k-5) j) as Lf. pose proof (c24 (k-5) (k-7) Kz) as C2. rewrite E in Q,Lf,C2. cbv zeta in Q,Lf.
 assert (K:7<=k) by lia. pose proof (lin3xy4_law.floor_of k j K J) as U49. assert (F:13<=rU k j) by (clear -U49;lia).
 assert (Eg:1<=j -> S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> exists st,GoodT k j st).
 { intros J1 Jm Tl. destruct (lin3xz1_rows.edge_any k j K J J1 Jm Tl) as [(Bd & nx & A)|(_ & Cap & M4 & A)];[exists (Any false Bd nx);split;[exact F|];split;[exact A|];split;[exact Tl|discriminate]|].
   destruct A as [A|(A1 & A2)].
   - assert (W:lin3xz9_gate.edgeWide k j) by (split;[exact M4|];split;[exact Jm|];split;[clear -F U49;lia|exact A]).
     pose proof (lin3xz9_law.carry_one (k-5) j) as Cs. rewrite E in Cs.
     exists (Any true (lin3xz9_law.carryBody k j) lin3xz9_law.carryNx). split;[exact F|]. split;[exact (Cs K J W)|]. split;[exact Tl|]. intros _. exact M4.
   - pose proof (lin3xz9_law.cell_one1 (k-5) j) as Cs. rewrite E in Cs. exists (Any false (lin3xz9_law.cellBody k j) (fun _ _=>FV)). split;[exact F|]. split;[exact (Cs K J (conj M4 (conj Jm (conj A1 A2))))|]. split;[exact Tl|discriminate]. }
 destruct (Q ltac:(lia) J C2 (fun i Ei=>Nat.le_trans 13 49 _ ltac:(clear;lia) (lin3xy4_law.floor_of k i K ltac:(clear -Ei J;lia)))) as [(st & G)|[(A & J1 & Jm)|(J1 & Jm & Cap)]].
 - exact (Lf st K J G).
 - exact (Eg J1 Jm (proj2 (proj1 (missL_form k j A)))).
 - exact (Eg J1 Jm (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K ltac:(lia)))).
Qed.
Theorem level_of n0 z (Gap:nat->nat->Prop) : kk n0=z+7 -> 1<=z -> kk n0 mod 4=2 \/ kk n0 mod 4=3 -> (64<=lin3e83_law.pK (kk n0))%Z -> stopC n0 z ->
 (forall j,j+5<=kk n0 -> (forall i,j=S i -> 13<=rU (kk n0) i) -> (exists st,GoodT (kk n0) j st) \/ Gap (kk n0) j) ->
 regStep n0 z \/ exists j,j+5<=kk n0 /\ Gap (kk n0) j.
Proof.
 intros Kz Z1 Rg P64 (mm & St) Row. destruct (lin3ya6_level6.root_classes11 n0 z Kz P64) as [D|(M & Hx & R0)].
 - destruct (lin3ze1_cover.rows_cover n0 z Kz Z1 Rg Gap Row) as [(B & En & Rw)|G];[left|right;exact G].
   destruct (D mm St) as (R & Wk & La). exact (lin3ya6_lean.product_BL n0 z mm R B Kz St Wk La En (Rw _)).
 - pose proof (Z.pow_nonneg 4 (Z.of_nat (lin3e223_place.upperP (kk n0))) ltac:(lia)) as X0.
   destruct (lin3ze1_cover.rows_cover_again n0 z Kz Z1 Rg Gap Row M ltac:(lia)) as [(B & B1 & En & Rw)|G];[left|right;exact G].
   destruct (R0 mm St) as (R & Ef & Wk & La). rewrite <-Ef in Rw. exact (lin3ya6_lean.product_againL n0 z mm R B B1 Kz St Wk La En Rw).
Qed.
Theorem reg_stop n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> stopC n0 z.
Proof.
 intros Kz Z1 M. pose proof (lin3ya1_gaps.scale64 (level (S n0)) ltac:(clear - Kz;lia)) as P64.
 assert (St:lin3ya8_z_xv1_cover.StopAt (S n0) z) by (destruct (lin3xx5_cover.stop_cover10 n0 z Kz Z1 P64 M) as [H|G];[exact H|exact (lin3yb3_cover.gap_two n0 z Kz Z1 P64 M G)]).
 destruct St as [H|(_ & _ & H)];eexists;exact H.
Qed.
Theorem reg_step10 k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k.
Proof.
 intros K M. pose proof (level_five k K) as E.
 assert (Kz:level (S (k-5))=(k-7)+7) by (rewrite E;clear -K;lia). assert (Z1:1<=k-7) by (clear -K;lia).
 assert (M':level (S (k-5)) mod 4=2 \/ level (S (k-5)) mod 4=3) by (rewrite E;exact M).
 destruct (level_of (k-5) (k-7) (fun _ _=>False) Kz Z1 M' (lin3ya1_gaps.scale64 (level (S (k-5))) ltac:(clear -Kz;lia)) (reg_stop (k-5) (k-7) Kz Z1 M') ltac:(rewrite E;intros j J _;left;exact (row_state10 k j K M J))) as [S|(j & _ & [])].
 exact (reg_stepAt k K M S).
Qed.
Definition ROWGAP10 (_:nat) : Prop := False.
Theorem reg_or_gap10 k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k \/ ROWGAP10 k.
Proof. intros K M. left. exact (reg_step10 k K M). Qed.
