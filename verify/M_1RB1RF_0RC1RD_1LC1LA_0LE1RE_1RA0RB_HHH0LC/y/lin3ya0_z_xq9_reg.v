(* lin3ya0_z_xq9_reg: lin3xq9_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xp0_stop lin3xs6_z_xp0_stop lin3xq9_stop lin3ya0_z_xq9_stop lin3xp0_reg lin3ya0_z_xp0_reg lin3w02_s16gen lin3w15_turn lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3ya0_z_xg0_reg lin3xm8_reg lin3ya0_z_xm8_reg lin3xo1_reg lin3ya0_z_xo1_reg lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg lin3xp0_reg lin3ya0_z_xp0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xq9_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition foldWideR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 modT k 3 &&& sizeT k z r &&& threeWideT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3ya0_z_xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem fold_wide_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> foldWideR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold foldWideR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (three_wide_ok _ _ K St) as (VQ & Tw).
 unfold modT in Mk. apply Nat.eqb_eq in Mk.
 exact (lin3ya0_z_xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lin3ya0_z_xq9_stop.fold_strip_stop n0 z Sz' A5 Mk Tw)).
Qed.
Definition foldOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if foldWideR n0 z r then true else old n0 z t | _ => old n0 z t end.
Theorem fold_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (foldOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold foldOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (foldWideR n0 z r) eqn:E;[exact (fold_wide_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Lemma fold_route n0 z r : foldWideR n0 z r=true -> level (S n0) mod 4=3.
Proof. intro H. unfold foldWideR in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Theorem fold_over_line old : lin3ya0_z_xm8_reg.kidSound old -> lin3ya0_z_xm8_reg.kidSound (foldOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold foldOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (foldWideR n0 z r) eqn:E;[pose proof (fold_route n0 z r E) as E2;rewrite M in E2;discriminate E2|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem fold_over_keep old n0 z t : old n0 z t=true -> foldOver old n0 z t=true.
Proof. intro H. unfold foldOver. destruct t as [r|r|r];try exact H. destruct (foldWideR n0 z r);[reflexivity|exact H]. Qed.
Theorem fold_over_new old n0 z r : foldWideR n0 z r=true -> foldOver old n0 z (Reg r)=true.
Proof. intro H. unfold foldOver. rewrite H. reflexivity. Qed.
End WidthS.
