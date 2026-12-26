(* lin3xz2_tie, by hand (stage lin3xz2): THE READING OF A TIED ROW THAT PAYS, DEADLINE RAISED BY ONE (date m, deadline S m).  The row is an argument.
   tied_gone  : any row (d,r), date m, any slot v, marker 0 gone at m (lin3exv_edge.spentMark), entry fronts FE and F1, frame walkB: the added turn (lin3xs6_z_xf5_scan.gone_zero) meets the slot at once.
                lin3xy0_link.tall_gone and lin3ya8_z_xu0_walk.gone_row need a date before m.  No level, no row index.
   saved_case : row j >= 2 of level k, marker 0 saved at m: lin3ya8_z_xt0_tall.tall_link_lean with deadline S m; any entry front.
   tie_reads  : lin3xz2_row.TieReads.   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy0_link lin3xs6_z_xf5_scan lin3x92_scan lin3x92_cap lin3xs6_z_i44_link lin3e725_tag lin3f56_lean lin3e716_turn lin3h97_row lin3exv_edge lin3e594_prefix lin3e729_slots.
From L3 Require lin3ya2_lean lin3xy0_row lin3xz2_row lin3ya6_lcover lin3ya8_z_xt0_tall lin3ya8_z_xu0_walk lin3xu0_row lin3e663_drift lin3i17_zone lin3w12_rowg lin3i12_fee lin3e40_w4 lin3f59_rows lin3xv6_link lin3w48_c_w12_level.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e766_roll lin3e93_sweep lin3f27_link lin3f27_fold lin3xs6_z_f10_guard lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3xv4_link lin3ya8_z_xv4_link.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e727_six lin3xs6_z_e727_six lin3e716_rear lin3e93_sweep lin3f27_link lin3xs6_z_f10_guard lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan.
Import ListNotations.
Local Open Scope nat_scope.
Section G.
Local Notation AP := lin3e9_unit.AP.
Unset Lia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker lin3e671_law.rootDate.
Local Transparent rearAfter savedCount.
Theorem tied_gone d r m v mg fr lo hi : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r m -> lin3f56_lean.clearOK d r m -> lin3e716_turn.digitOK d r m ->
 lin3e725_tag.pricesFit d r m (m/2) -> 1<m/2 -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r m (S m)+4<=limit P ->
 walkB mg P (fr,3) (botG (FE,3) v) lo hi (rowGrow d r m (S m)) 1 (rowRuns d r m (S m) v).
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Pf C1 T0 (Ov & C64 & _ & _) Bg Nf Lo Hi q s Q H.
 assert (M1:(1<=mg)%Z) by (unfold rOK in R0;lia). assert (M2:0<m) by (destruct m;[cbn in C1;lia|lia]). assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
 pose proof Ok as (_ & Lu & _ & Mid & Lean).
 unfold rowGrow,rowRuns,afterPasses in *. replace (S m-m) with 1 in * by lia. cbn [savedCount] in Hi|-*. rewrite Nat.add_0_r,W0 in *.
 set (P:=dP d) in *. set (c:=m/2) in *. set (fb:=match fr with F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s) by (unfold fb,stateG in *;cbn [fst snd] in H;destruct fr;[exact H|exact H|congruence]).
 destruct (lin3xs6_z_xf5_scan.gone_zero d r m mg fb m c q 3 s M1 ltac:(fold P;lia) Lu Mid Lean (le_n _) W0 C1 Pf Dg ltac:(unfold Pnx in Lo;lia) ltac:(fold P;lia) Ov
   ltac:(intro Tl;refine (lin3x92_scan.zero_fee d r m m (q+P+1) Pl Cl ltac:(lia) ltac:(lia) ltac:(fold P;lia) W0 Tl _);rewrite p4_eq;unfold P in *;lia) M0) as (o1 & l1 & e1 & Run1 & A & D1).
 fold P in A.
 destruct (lin3xs6_z_i44_link.bottom_linkG mg P (FE,3) v (q+P+3+c) e1 R0 R1 ltac:(lia) Bg ltac:(lia) ltac:(lia) A) as (o & l & e & q' & Run & M & W1 & W2 & D).
 do 3 eexists. exists q'. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|]. split;[exact M|]. split;[lia|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [trailRuns rearAfter savedCount]. rewrite Nat.add_0_r. fold c. rewrite D1,D. reflexivity.
Qed.
End G.

Section Saved.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis J2 : 2<=j.
Local Notation d := (lin3xu0_row.rD k j).
Local Notation r := (lin3xu0_row.rR k j).
Local Notation u := (lin3xu0_row.rU k j).
Hypothesis Te : u=lin3xu0_row.rM k j.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r (lin3xu0_row.rM k j))%Z.
Theorem saved_case mg fr : 13<=u -> (valueAt d r (lin3xu0_row.rM k j) 0<=lin3e9_unit.AP (dP d))%Z -> rOK mg -> rOK (mg+1) ->
 lin3ya8_z_xt0_tall.linkAt mg (d,r,u,S (lin3xu0_row.rM k j),lin3e729_caller.returnFields d r u) (fr,3) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf (Z.of_nat u)),3).
Proof.
 intros U13 Sv R0 R1. destruct (lin3xz2_row.tie_ready k j K J J2 Te Tl ltac:(lia)) as (V & Li & Rp & _ & _ & Mk).
 destruct (lin3xv6_link.slot_here k j ltac:(lia)) as (Sl & Es).
 refine (lin3ya8_z_xt0_tall.tall_link_lean k (S j) mg d r u (S (lin3xu0_row.rM k j)) fr _ _ K ltac:(lia) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) (conj eq_refl (proj2 (lin3xu0_row.row_basic k j K J))) Rp Mk
   (lin3ya2_lean.row_lean k j u K J ltac:(lia) (le_n _)) ltac:(lia) ltac:(rewrite Te;exact Tl) _ Sl Es R0 R1).
 replace (S (lin3xu0_row.rM k j)-1) with (lin3xu0_row.rM k j) by lia. exact Sv.
Qed.
Theorem gone_case lo hi : 13<=u -> lin3exv_edge.spentMark d r (lin3xu0_row.rM k j) ->
 Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r u (S (lin3xu0_row.rM k j))+4<=limit (dP d) ->
 walkB (10+Z.of_nat j)%Z (dP d) (FE,3) (lin3w12_rowg.frontOf (lin3w48_c_w12_level.slotOf (Z.of_nat u)),3) lo hi (rowGrow d r u (S (lin3xu0_row.rM k j))) 1 (rowRuns d r u (S (lin3xu0_row.rM k j)) (lin3e729_caller.returnFields d r u)).
Proof.
 intros U13 Sp Lo Hi. assert (Pu:(tollL (dP d)<=rowPrice d r u)%Z) by (rewrite Te;exact Tl).
 destruct (lin3xz2_row.tie_ready k j K J J2 Te Tl ltac:(lia)) as (V & Li & Rp & _ & _ & Mk).
 destruct (lin3xv6_link.slot_here k j ltac:(lia)) as (Sl & Es). destruct (lin3xv6_link.rok j) as (R0 & R1).
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_reg k j K J) as Rg.
 destruct (lin3ya2_lean.row_lean k j u K J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC). pose proof (proj1 (proj1 Rg)) as Big. pose proof (lin3xy0_row.toll_ap k j K J) as Ta.
 destruct (lin3w12_rowg.slot_any d r _ _ u Rg (proj1 (proj2 Pl)) ltac:(rewrite (lin3xu0_row.row_lam k j K J);apply lin3e40_w4.lamT_ge) Sl Es (fun a0 A=>lin3i12_fee.basic_early _ _ _ _ _ a0 B A)) as (Bk & Bf).
 assert (Pf:lin3e725_tag.pricesFit d r u (u/2)) by exact (lin3i17_zone.cut_gaps d r u _ _ B ltac:(lia)).
 destruct (lin3e663_drift.reached_bar d r u (u/2) (le_n _) (Z.lt_le_trans _ _ _ Ta Pu)) as (Fo & _).
 pose proof (lin3e716_turn.digits_from d r (S j) u V Li Mk Fo u (le_n _)) as Dg.
 assert (H2:1<u/2) by (apply (Nat.div_le_lower_bound u 2 2);lia).
 assert (Ok:lin3h97_row.rowOK d r u) by (split;[clear -Big;lia|exact (conj (lin3xu0_row.row_lined k j K J) (conj HA (conj HB HC)))]).
 rewrite <-Bf. rewrite <-Te in Sp,Hi|-*.
 exact (tied_gone d r u _ _ FE lo hi R0 R1 Big Pl Ok Cl Dg Pf H2 (lin3xy0_row.toll_pos k j K J) Sp Bk ltac:(discriminate) Lo Hi).
Qed.
End Saved.
Theorem tie_reads : lin3xz2_row.TieReads.
Proof.
 intros k j K J J2 Te U13 Pu Rs. assert (Tl:(tollL (dP (lin3xu0_row.rD k j))<=rowPrice (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (lin3xu0_row.rM k j))%Z) by (rewrite <-Te;exact Pu).
 assert (Ek:lin3ya6_lcover.kindE k j=lin3xv4_state.Reg lin3xu0_state.Tie) by exact (lin3ya6_lcover.tie_reg k j Te).
 destruct Rs as [Sv|Sp].
 - destruct (lin3xv6_link.rok j) as (R0 & R1). exact (lin3ya6_lcover.rw_link k j true FE _ Ek (saved_case k j K J J2 Te Tl _ FE U13 Sv R0 R1)).
 - intros lo hi Lo Hi. rewrite Ek in Hi|-*. cbn [lin3xv4_state.erowG lin3xv4_state.erowB lin3xv4_state.enextS lin3xu0_state.nextS] in Hi|-*.
   unfold lin3xu0_state.rowV,lin3xu0_state.lim in Hi|-*. cbv zeta in Hi|-*. cbn [lin3f27_fold.rowsRuns lin3f27_fold.rowsGrow] in Hi|-*. rewrite Nat.add_0_r in Hi|-*.
   exact (gone_case k j K J J2 Te Tl lo hi U13 Sp Lo Hi).
Qed.
