(* lin3ya0_z_xm9_wide: lin3xm9_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x07_short lin3xs6_z_x07_short lin3x32_one lin3xs6_z_x32_one lin3x32_frame lin3xs6_z_x32_frame lin3v05_end lin3i22_rear lin3xe5_level lin3ya0_z_xe5_level lin3xg2_root lin3ya0_z_xg2_root lin3xk4_wide lin3ya0_z_xk4_wide lin3xh0_line lin3ya0_z_xh0_line lin3xm2_line lin3ya0_z_xm2_line lin3xm9_pass lin3ya0_z_xm9_pass.
From L3 Require Import lin3xg2_level lin3ya0_z_xg2_level lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_dates lin3ya0_z_xg2_dates.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xm9_wide.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section Any.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Tab : tableSound tab.
Hypothesis Root : rootSound root.
Definition twoLeanG (N:nat) (r:LineLevel) : bool := match lS r with
 | CrossTwo => lin3ya0_z_xm9_pass.twoLeanT (level N) (lQ r) &&& baseG tab root N r | _ => false end.
Theorem twoLeanG_level : levelSound twoLeanG.
Proof.
 intros N r src dst0 Start Run En H. unfold twoLeanG in H. destruct (lS r) eqn:ES;try discriminate H.
 apply lazy_and in H. destruct H as (B & T). destruct (facts_n tab root N r T) as (Tu & K9 & K41).
 destruct (lin3ya0_z_xm9_pass.pass_two_num N (lQ r) K9 Tu K41 B) as (fr & Pa).
 refine (line_pass tab root Tab Root N r src dst0 Start Run En fr _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate) Pa _).
 rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
Qed.
End Any.
Definition twoLine : nat -> LineLevel -> bool := twoLeanG (onRow lin3ya0_z_xk4_wide.rowsK) lin3ya0_z_xe5_level.rootT32.
Definition twoLineF : nat -> LineLevel -> bool := twoLeanG (onRow lin3ya0_z_xk4_wide.rowsKF) lin3ya0_z_xe5_level.rootT32.
Theorem twoLine_eq N r : twoLineF N r=twoLine N r.
Proof. unfold twoLineF,twoLine,twoLeanG,baseG. rewrite lin3ya0_z_xk4_wide.onRow_K. reflexivity. Qed.
Theorem twoLine_level : levelSound twoLine.
Proof. exact (twoLeanG_level _ _ lin3ya0_z_xk4_wide.tableK_sound lin3ya0_z_xg2_root.root32_sound). Qed.
Definition twoOver (old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if twoLine N r then true else old N r.
Theorem twoOver_level old : levelSound old -> levelSound (twoOver old).
Proof.
 intros Old N r src dst0 Start Run En H. unfold twoOver in H. destruct (twoLine N r) eqn:E;[exact (twoLine_level N r src dst0 Start Run En E)|].
 exact (Old N r src dst0 Start Run En H).
Qed.
Theorem twoOver_keep old N r : old N r=true -> twoOver old N r=true.
Proof. intro H. unfold twoOver. destruct (twoLine N r);[reflexivity|exact H]. Qed.
Theorem twoOver_new old N r : twoLine N r=true -> twoOver old N r=true.
Proof. intro H. unfold twoOver. rewrite H. reflexivity. Qed.
Definition allL4 (N:nat) (t:lin3xh0_line.anyLine) : bool := match t with
 | lin3xh0_line.Line r => twoOver lin3ya0_z_xm2_line.lineAll N r | lin3xh0_line.Occ _ => lin3ya0_z_xm2_line.allL3 N t end.
Theorem all_levelL4 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allL4 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. destruct t as [r|r];[exact (twoOver_level _ lin3ya0_z_xm2_line.lineAll_level N r src dst0 Start Run En H)|].
 exact (lin3ya0_z_xm2_line.all_levelL3 N (lin3xh0_line.Occ r) src dst0 Start Run En H).
Qed.
Theorem keep_allL3 N t : lin3ya0_z_xm2_line.allL3 N t=true -> allL4 N t=true.
Proof. destruct t as [r|r];[exact (twoOver_keep _ N r)|exact (fun H=>H)]. Qed.
Theorem keep_two N r : twoLine N r=true -> allL4 N (lin3xh0_line.Line r)=true.
Proof. exact (twoOver_new _ N r). Qed.
End WidthS.
