(* lin3ya0_z_xh0_line: lin3xh0_line, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xd8_line lin3w48_c_y01h_level lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3ex6u_level lin3ya0_z_ex6u_level lin3x91_level lin3x43_level lin3x75_level lin3xb4_level lin3xb7_level lin3xd0_level lin3xd3_level lin3w48_c_x40_level lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3exe_level lin3ya0_z_exe_level lin3exe_one lin3ya0_z_exe_one lin3exe_zero lin3ya0_z_exe_zero lin3exe_occ lin3ya0_z_exe_occ lin3exe_keep lin3exeb_level lin3ya0_z_exeb_level lin3exeb_short lin3ya0_z_exeb_short lin3exeb_all lin3exeb_keep lin3xe1_wire lin3xe5_level lin3ya0_z_xe5_level lin3xf2_level lin3xg4_level lin3ya0_z_xg4_level lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_level lin3ya0_z_xg2_level lin3xg2_dates lin3ya0_z_xg2_dates lin3xg2_wide lin3ya0_z_xg2_wide lin3xg3_level lin3ya0_z_xg3_level lin3xg3_wide lin3ya0_z_xg3_wide lin3xh4_wide lin3ya0_z_xh4_wide lin3xf3_level lin3ya0_z_xf3_level lin3xf3_olevel lin3ya0_z_xf3_olevel lin3xf3_qlevel lin3ya0_z_xf3_qlevel lin3xf3_keep lin3xf4_level lin3ya0_z_xf4_level.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3y01h_cap lin3exe_keep.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xh0_line.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition lineAny (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if lin3ya0_z_exeb_level.liftAllF N r then true else if lin3ya0_z_exe_zero.liftZeroF N r then true else if lin3ya0_z_exe_one.lineOneT N r then true else if lin3ya0_z_exeb_short.shortLineF N r then true
 else if lin3ya0_z_xf3_level.crossLineF N r then true else if lin3ya0_z_xf3_olevel.lowLineF N r then true else if lin3ya0_z_xf3_qlevel.lowOneF N r then true else if lin3ya0_z_xf4_level.lineLowF N r then true
 else if lin3ya0_z_xh4_wide.shortLineF N r then true else if lin3ya0_z_xg3_level.lineSF N r then true else lin3ya0_z_xg2_wide.lineWideF N r.
Definition allL2 (N:nat) (t:anyLine) : bool := match t with Line r => lineAny N r | Occ r => lin3ya0_z_exe_occ.levelF N r end.
Theorem all_levelL2 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allL2 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. destruct t as [r|r];cbn [allL2] in H.
 2:{ rewrite lin3ya0_z_exe_occ.occ_eq in H. exact (lin3ya0_z_exe_occ.occupied_level N r src dst0 Start Run En H). }
 unfold lineAny in H.
 destruct (lin3ya0_z_exeb_level.liftAllF N r) eqn:E1;[rewrite lin3ya0_z_exeb_level.lift_all_eq in E1;exact (lin3ya0_z_exeb_level.lift_all_level N r src dst0 Start Run En E1)|].
 destruct (lin3ya0_z_exe_zero.liftZeroF N r) eqn:E2;[rewrite lin3ya0_z_exe_zero.zero_eq in E2;exact (lin3ya0_z_exe_zero.zero_level N r src dst0 Start Run En E2)|].
 destruct (lin3ya0_z_exe_one.lineOneT N r) eqn:E3;[exact (lin3ya0_z_exe_one.line_level_one N r src dst0 Start Run En E3)|].
 destruct (lin3ya0_z_exeb_short.shortLineF N r) eqn:E4;[rewrite lin3ya0_z_exeb_short.short_eq in E4;exact (lin3ya0_z_exeb_short.short_level N r src dst0 E4 Start Run En)|].
 destruct (lin3ya0_z_xf3_level.crossLineF N r) eqn:E5;[rewrite lin3ya0_z_xf3_level.cross_eq in E5;exact (lin3ya0_z_xf3_level.cross_level N r src dst0 Start Run En E5)|].
 destruct (lin3ya0_z_xf3_olevel.lowLineF N r) eqn:E6;[rewrite lin3ya0_z_xf3_olevel.low_eq in E6;exact (lin3ya0_z_xf3_olevel.low_level N r src dst0 Start Run En E6)|].
 destruct (lin3ya0_z_xf3_qlevel.lowOneF N r) eqn:E7;[rewrite lin3ya0_z_xf3_qlevel.one_eq in E7;exact (lin3ya0_z_xf3_qlevel.one_level N r src dst0 Start Run En E7)|].
 destruct (lin3ya0_z_xf4_level.lineLowF N r) eqn:E8.
 { rewrite lin3ya0_z_xf4_level.low_eq in E8. refine (lin3ya0_z_xf4_level.lineU_level N r src dst0 Start Run En _). unfold lin3ya0_z_xf4_level.lineU. rewrite E8. reflexivity. }
 destruct (lin3ya0_z_xh4_wide.shortLineF N r) eqn:E9;[rewrite lin3ya0_z_xh4_wide.shortLine_eq in E9;exact (lin3ya0_z_xh4_wide.shortLine_level N r src dst0 Start Run En E9)|].
 refine (lin3ya0_z_xg3_wide.lineSW_level N r src dst0 Start Run En _). unfold lin3ya0_z_xg3_wide.lineSW. rewrite <-lin3ya0_z_xg3_level.lineS_eq,<-lin3ya0_z_xg2_wide.lineWide_eq. exact H.
Qed.
End WidthS.
