(* lin3ya0_z_xm2_line: lin3xm2_line, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3xe1_wire lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg3_level lin3ya0_z_xg3_level lin3xg3_wide lin3ya0_z_xg3_wide lin3xh4_wide lin3ya0_z_xh4_wide lin3xi3_level lin3ya0_z_xi3_level lin3xj2_wide lin3ya0_z_xj2_wide lin3xk4_wide lin3ya0_z_xk4_wide lin3xk6_level lin3ya0_z_xk6_level lin3exe_occ lin3ya0_z_exe_occ lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3xh0_line lin3ya0_z_xh0_line.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xm2_line.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition collOver (old:nat->lin3ex6u_base.LineLevel->bool) (N:nat) (r:lin3ex6u_base.LineLevel) : bool := if lin3ya0_z_xi3_level.collS N r then true else old N r.
Theorem collOver_level old : lin3ya0_z_xg2_branch.levelSound old -> lin3ya0_z_xg2_branch.levelSound (collOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold collOver in H. destruct (lin3ya0_z_xi3_level.collS N r) eqn:E;[exact (lin3ya0_z_xi3_level.line_collS N r src dst0 Start Run En E)|exact (Old N r src dst0 Start Run En H)].
Qed.
Theorem lineAny_level : lin3ya0_z_xg2_branch.levelSound lineAny.
Proof. intros N r src dst0 Start Run En H. exact (all_levelL2 N (Line r) src dst0 Start Run En H). Qed.
Definition lineAll : nat->lin3ex6u_base.LineLevel->bool := lin3ya0_z_xk6_level.rowOver (lin3ya0_z_xk4_wide.priceOver (lin3ya0_z_xj2_wide.leanOver (collOver lineAny))).
Theorem lineAll_level : lin3ya0_z_xg2_branch.levelSound lineAll.
Proof. exact (lin3ya0_z_xk6_level.rowOver_level _ (lin3ya0_z_xk4_wide.priceOver_level _ (lin3ya0_z_xj2_wide.leanOver_level _ (collOver_level _ lineAny_level)))). Qed.
Definition allL3 (N:nat) (t:anyLine) : bool := match t with Line r => lineAll N r | Occ _ => allL2 N t end.
Theorem all_levelL3 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allL3 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof. intros Start Run En H. destruct t as [r|r];[exact (lineAll_level N r src dst0 Start Run En H)|exact (all_levelL2 N (Occ r) src dst0 Start Run En H)]. Qed.
End WidthS.
