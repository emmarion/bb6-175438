(* lin3ya0_z_xh0_reg: lin3xh0_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xd8_reg lin3ya0_z_xd8_reg lin3ex4_wide lin3ya0_z_ex4_wide lin3xd7_reg lin3ya0_z_xd7_reg lin3x92_level lin3ya0_z_x92_level lin3ex4_pass lin3xs6_z_ex4_pass lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3xe2_reg lin3ya0_z_xe2_reg lin3xe6_reg lin3ya0_z_xe6_reg lin3xe9_reg lin3ya0_z_xe9_reg lin3xe9_kid lin3ya0_z_xe9_kid lin3xf5_kid lin3ya0_z_xf5_kid lin3xf5_reg lin3ya0_z_xf5_reg lin3xe4_kid lin3ya0_z_xe4_kid lin3xe3_line lin3ya0_z_xe3_line lin3xd9_reg lin3ya0_z_xd9_reg lin3xe0_reg lin3ya0_z_xe0_reg lin3xf1_reg lin3ya0_z_xf1_reg lin3xg0_reg lin3ya0_z_xg0_reg lin3xh1_reg lin3ya0_z_xh1_reg lin3xi9_reg lin3ya0_z_xi9_reg lin3y04_level lin3xs6_z_y04_level lin3y04_kid lin3xs6_z_y04_kid lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xh0_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition newR (n0 z:nat) (r:lin3y03_level.RegLevel) : bool :=
 if lin3ya0_z_xe6_reg.wideLowT n0 z r then true else if lin3ya0_z_xd9_reg.prodM n0 z r then true else if lin3ya0_z_xe0_reg.prodL n0 z r then true
 else if lin3ya0_z_xf1_reg.pass2T n0 z r then true else if lin3ya0_z_xg0_reg.swT n0 z r then true else if lin3ya0_z_xi9_reg.shT n0 z r then true else if lin3ya0_z_xh1_reg.highT n0 z r then true else if lin3ya0_z_xf5_reg.overAll n0 z r then true else lin3ya0_z_xe9_reg.zeroR n0 z r.
Definition newK (n0 z:nat) (r:lin3y03_level.RegLevel) : bool := if lin3ya0_z_xe4_kid.kidM n0 z r then true else lin3ya0_z_xf5_reg.overAll n0 z r.
Definition oldKid (n0 z:nat) (r:lin3y04_level.RegLevel) : bool := lin3xs6_z_y04_kid.kidT n0 z (Z.to_nat (lin3y04_level.gC r mod 4)) r.
Definition allR2 (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if newK n0 z r then true else lin3ya0_z_xd8_reg.allR n0 z r | Old r => oldKid n0 z r | Uni _ => false end
 else match t with Reg r => if newR n0 z r then true else lin3ya0_z_xd8_reg.allR n0 z r | Old r => lin3xs6_z_y04_level.regT n0 z r | Uni r => lin3ya0_z_xe2_reg.uniLevelT n0 z r end.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem all_levelR2 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR2 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allR2 in H. pose proof (proj2 (Nat.eqb_neq _ _) M) as E0. rewrite E0 in H. destruct t as [r|r|r].
 - destruct (newR n0 z r) eqn:N;[|exact (lin3ya0_z_xd8_reg.all_levelR n0 z r src Start Nx H M)]. clear H. unfold newR in N.
   destruct (lin3ya0_z_xe6_reg.wideLowT n0 z r) eqn:E1;[exact (lin3ya0_z_xe6_reg.wide_low_level n0 z r src Start Nx E1)|].
   destruct (lin3ya0_z_xd9_reg.prodM n0 z r) eqn:E2;[exact (lin3ya0_z_xd9_reg.merged_level n0 z r src Start Nx E2)|].
   destruct (lin3ya0_z_xe0_reg.prodL n0 z r) eqn:E3;[exact (lin3ya0_z_xe0_reg.late_level n0 z r src Start Nx E3)|].
   destruct (lin3ya0_z_xf1_reg.pass2T n0 z r) eqn:E4;[exact (lin3ya0_z_xf1_reg.pass2_level n0 z r src Start Nx E4)|].
   destruct (lin3ya0_z_xg0_reg.swT n0 z r) eqn:E6;[exact (lin3ya0_z_xg0_reg.sw_level n0 z r src Start Nx E6)|].
   destruct (lin3ya0_z_xi9_reg.shT n0 z r) eqn:E8;[exact (lin3ya0_z_xi9_reg.short_level n0 z r src Start Nx E8)|].
   destruct (lin3ya0_z_xh1_reg.highT n0 z r) eqn:E7;[exact (lin3ya0_z_xh1_reg.high_level n0 z r src Start Nx E7)|].
   destruct (lin3ya0_z_xf5_reg.overAll n0 z r) eqn:E5;[|exact (lin3ya0_z_xe9_reg.zero_level n0 z r src Start Nx N)].
   destruct (lin3ya0_z_xf5_reg.over_level n0 z r src Start Nx E5) as (dst & Run & X). unfold lin3ya0_z_xe9_kid.exitOf in X. rewrite E0 in X. exact (ex_intro _ dst (conj Run X)).
 - exact (lin3xs6_z_y04_level.reg_level n0 z r src Start Nx H).
 - exact (lin3ya0_z_xe2_reg.uni_level n0 z r src Start Nx H).
Qed.
Theorem all_lineR2 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR2 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allR2 in H. pose proof (proj2 (Nat.eqb_eq _ _) M) as E0. rewrite E0 in H. destruct t as [r|r|r].
 - destruct (newK n0 z r) eqn:N;[|exact (lin3ya0_z_xd8_reg.all_lineR n0 z r src Start Nx H M)]. clear H. unfold newK in N.
   destruct (lin3ya0_z_xe4_kid.kidM n0 z r) eqn:E1;[exact (lin3ya0_z_xe3_line.lean2_line n0 z r src Start Nx E1)|].
   destruct (lin3ya0_z_xf5_reg.over_level n0 z r src Start Nx N) as (dst & Run & X). unfold lin3ya0_z_xe9_kid.exitOf in X. rewrite E0 in X. exact (ex_intro _ dst (conj Run X)).
 - exact (lin3xs6_z_y04_kid.kid_line n0 z _ r src Start Nx H).
 - discriminate H.
Qed.
Ltac into H := unfold newR,newK;repeat (first [rewrite H;reflexivity|match goal with |- (if ?b then true else _)=true => destruct b;[reflexivity|] end|exact H]).
End WidthS.
