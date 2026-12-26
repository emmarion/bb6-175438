From BusyCoq Require BB62 TM.
From L3 Require lin3xp0_stop lin3xq9_stop lin3xp0_reg lin3w02_s16gen lin3w15_turn lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3xm8_reg lin3xo1_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg lin3xp0_reg.
Local Open Scope nat_scope.
(* lin3xq9_reg: THE FOLD'S CROSSTHREE WITH A LEAN HEAD OVER THE WHOLE LEAN RANGE 15/4 < R <= 5 as a checker branch.  n0 = level - 5, z = level - 7; the level value is formed inside.
   Stop: the test lin3xp0_reg.threeWideT (route-free): 15*256*1021 y < 4 X and X <= 5*256*1021 y (R = X/(256*1021 y); no upper limit at 60/13).  The stop label gS r is IGNORED.
   Roots and rows as lin3xg0_reg.rowR takes them.  No level cap of its own.  allRF = this branch over lin3xp0_reg.allR6. *)
Definition foldWideR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 modT k 3 &&& sizeT k z r &&& threeWideT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem fold_wide_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> foldWideR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold foldWideR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (three_wide_ok _ _ K St) as (VQ & Tw).
 unfold modT in Mk. apply Nat.eqb_eq in Mk.
 exact (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lin3xq9_stop.fold_strip_stop n0 z Sz' A5 Mk Tw)).
Qed.
(* over ANY old checker of the merged table type *)
Definition foldOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if foldWideR n0 z r then true else old n0 z t | _ => old n0 z t end.
Theorem fold_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (foldOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold foldOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (foldWideR n0 z r) eqn:E;[exact (fold_wide_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Lemma fold_route n0 z r : foldWideR n0 z r=true -> level (S n0) mod 4=3.
Proof. intro H. unfold foldWideR in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Theorem fold_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (foldOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold foldOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (foldWideR n0 z r) eqn:E;[pose proof (fold_route n0 z r E) as E2;rewrite M in E2;discriminate E2|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem fold_over_keep old n0 z t : old n0 z t=true -> foldOver old n0 z t=true.
Proof. intro H. unfold foldOver. destruct t as [r|r|r];try exact H. destruct (foldWideR n0 z r);[reflexivity|exact H]. Qed.
Theorem fold_over_new old n0 z r : foldWideR n0 z r=true -> foldOver old n0 z (Reg r)=true.
Proof. intro H. unfold foldOver. rewrite H. reflexivity. Qed.
(* over the widest checker, lin3xp0_reg.allR6 *)
Definition allRF : nat->nat->anyLevel->bool := foldOver lin3xp0_reg.allR6.
Theorem all_levelRF : lin3xm8_reg.regSound allRF.
Proof. exact (fold_over_level _ lin3xp0_reg.all_levelR6). Qed.
Theorem all_lineRF : lin3xm8_reg.kidSound allRF.
Proof. exact (fold_over_line _ lin3xp0_reg.all_lineR6). Qed.
Theorem keep_allR6 n0 z t : lin3xp0_reg.allR6 n0 z t=true -> allRF n0 z t=true.
Proof. exact (fold_over_keep _ n0 z t). Qed.
Theorem keep_foldWideR n0 z r : foldWideR n0 z r=true -> allRF n0 z (Reg r)=true.
Proof. exact (fold_over_new _ n0 z r). Qed.
