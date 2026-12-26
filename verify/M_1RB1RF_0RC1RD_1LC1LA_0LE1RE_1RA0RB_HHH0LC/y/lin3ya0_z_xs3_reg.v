(* lin3ya0_z_xs3_reg: lin3xs3_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame lin3xd8_reg lin3ya0_z_xd8_reg lin3xm8_reg lin3ya0_z_xm8_reg lin3xo1_reg lin3ya0_z_xo1_reg lin3xp0_reg lin3ya0_z_xp0_reg lin3xp1_reg lin3ya0_z_xp1_reg lin3xp7_reg lin3ya0_z_xp7_reg lin3xq3_reg lin3ya0_z_xq3_reg lin3xq9_reg lin3ya0_z_xq9_reg lin3xr3_reg lin3ya0_z_xr3_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xs3_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition allR9 : nat->nat->anyLevel->bool := lin3ya0_z_xq3_reg.zeroOver (lin3ya0_z_xq9_reg.foldOver lin3ya0_z_xr3_reg.allR7).
Theorem all_levelR9 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR9 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (lin3ya0_z_xq3_reg.zero_over_level _ (lin3ya0_z_xq9_reg.fold_over_level _ lin3ya0_z_xr3_reg.all_levelR7) n0 z t src). Qed.
Theorem all_lineR9 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR9 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof. exact (lin3ya0_z_xq3_reg.zero_over_line _ (lin3ya0_z_xq9_reg.fold_over_line _ lin3ya0_z_xr3_reg.all_lineR7) n0 z t src). Qed.
Theorem keep_allR7 n0 z t : lin3ya0_z_xr3_reg.allR7 n0 z t=true -> allR9 n0 z t=true.
Proof. intro H. exact (lin3ya0_z_xq3_reg.zero_over_keep _ n0 z t (lin3ya0_z_xq9_reg.fold_over_keep _ n0 z t H)). Qed.
Theorem keep_kidZ n0 z r : lin3ya0_z_xq3_reg.kidZ n0 z r=true -> allR9 n0 z (Reg r)=true.
Proof. exact (lin3ya0_z_xq3_reg.zero_over_new _ n0 z r). Qed.
Theorem keep_foldWideR n0 z r : lin3ya0_z_xq9_reg.foldWideR n0 z r=true -> allR9 n0 z (Reg r)=true.
Proof. intro H. exact (lin3ya0_z_xq3_reg.zero_over_keep _ n0 z _ (lin3ya0_z_xq9_reg.fold_over_new _ n0 z r H)). Qed.
Lemma keep_zeroOver old : (forall n0 z t,old n0 z t=true -> allR9 n0 z t=true) -> forall n0 z t,lin3ya0_z_xq3_reg.zeroOver old n0 z t=true -> allR9 n0 z t=true.
Proof.
 intros Old n0 z t H. unfold lin3ya0_z_xq3_reg.zeroOver in H. destruct t as [r|r|r];try exact (Old _ _ _ H).
 destruct (lin3ya0_z_xq3_reg.kidZ n0 z r) eqn:E;[exact (keep_kidZ n0 z r E)|exact (Old _ _ _ H)].
Qed.
End WidthS.
