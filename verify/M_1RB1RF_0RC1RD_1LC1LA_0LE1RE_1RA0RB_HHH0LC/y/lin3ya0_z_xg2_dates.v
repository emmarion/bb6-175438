(* lin3ya0_z_xg2_dates: lin3xg2_dates, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3f27_link lin3xs6_z_f27_link lin3x12_guard lin3xs6_z_x12_guard lin3x20_guard lin3xg2_free lin3xs6_z_xg2_free lin3x32_frame lin3xs6_z_x32_frame lin3v05_end lin3i22_rear lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_fast lin3ya0_z_w48_fast lin3ex6u_fast lin3ya0_z_ex6u_fast lin3xg2_kind lin3xs6_z_xg2_kind lin3xg2_rows.
From L3 Require Import lin3xe5_num lin3ya0_z_xe5_num lin3xf2_free lin3xs6_z_xf2_free lin3xf2_num lin3ya0_z_xf2_num lin3xg2_num lin3ya0_z_xg2_num lin3xg2_level lin3ya0_z_xg2_level lin3xg2_root lin3ya0_z_xg2_root.
From L3 Require lin3xe5_level lin3ya0_z_xe5_level lin3xf2_level.
From L3 Require Import lin3xg2_table lin3ya0_z_xg2_table.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg2_dates.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition numsD : bool :=
 lin3ya0_z_w48_c_y01g_fast.tightLZ ka 0 (8+4*hx+qx) (5+2*hx) X &&& lin3ya0_z_w48_c_y01g_fast.tightLZ ka 1 (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 cutT1 ka X 0 (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Definition numsDF : bool :=
 let tb:=lin3ya0_z_w48_fast.table ka X (S (S M)) in let g:=lin3ya0_z_w48_fast.getE ka X tb in
 lin3ya0_z_ex6u_fast.tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& lin3ya0_z_ex6u_fast.tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>lin3ya0_z_ex6u_fast.cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 cutF1 X (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>if kindZ hx D j then cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Lemma nums_eqD : numsDF=numsD.
Proof.
 unfold numsDF,numsD. cbv zeta. rewrite !lin3ya0_z_w48_fast.get_eq,!lin3ya0_z_ex6u_fast.tight_l,cut_l1.
 rewrite (all_l1 (fun j=>lin3ya0_z_ex6u_fast.cornE (S j) (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)
  (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)) by (intro j;rewrite !lin3ya0_z_w48_fast.get_eq;apply lin3ya0_z_ex6u_fast.corn_l).
 rewrite (all_l1 (fun j=>if kindZ hx D j then cutF1 X (lin3ya0_z_w48_fast.getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (tz D j) (mz hx D j-1)%Z else true) (fun j=>if kindZ hx D j then cutT1 ka X (S j) (tz D j) (mz hx D j-1)%Z else true)) by (intro j;rewrite lin3ya0_z_w48_fast.get_eq,cut_l1;reflexivity).
 reflexivity.
Qed.
Definition rowsD (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsD.
Definition rowsDF (C Q:Z) : bool := chainW M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontM M hx qx D &&& numsDF.
End Tests.
Theorem tableD_sound : tableSound (onRow rowsD).
Proof.
 intros N r m CR QE K V Lf Lim Room Cap Late EC EQ T. unfold onRow,rowsD,numsD in T. rewrite !lazy_and in T.
 destruct T as (((((Ch & Sz) & Ti) & Gr) & Fr) & ((((T2 & T3) & Co) & C2) & Cu)).
 assert (B:baseL N r=true) by (unfold baseL,baseRows;rewrite !lazy_and;pose proof Ch;tauto).
 pose proof (three_tab N r m K V Lf Lim B T3) as R3.
 apply (dates_tab N r m CR QE K V Lf Lim Room Late EC EQ B R3);[|exact Fr]. intros j J E. pose proof (all_seq _ _ _ Cu j ltac:(clear - J;lia)) as F. cbv beta in F. rewrite E in F. exact F.
Qed.
Definition lineDates := lineG (onRow rowsD) lin3ya0_z_xe5_level.rootT32.
Definition lineDatesF := lineG (onRow rowsDF) lin3ya0_z_xe5_level.rootT32.
Theorem lineDates_eq N r : lineDatesF N r=lineDates N r.
Proof. apply lineG_ext. intros N' r'. unfold onRow,rowsDF,rowsD. rewrite nums_eqD. reflexivity. Qed.
Theorem lineDates_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> lineDates N r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof. exact (lineG_level _ _ tableD_sound root32_sound N r src dst0). Qed.
End WidthS.
