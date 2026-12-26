(* lin3ya0_z_xm8_reg: lin3xm8_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xm8_stop lin3xs6_z_xm8_stop lin3w02_s16gen lin3w13_rootg lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3ya0_z_xg0_reg lin3xm2_reg lin3ya0_z_xm2_reg lin3i22_rear lin3v05_end lin3x32_frame lin3xs6_z_x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3xh0_reg lin3ya0_z_xh0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xm8_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition twoLeanT (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& ltT k Q 5 1 &&& geT k Q (60*1021) 13.
Theorem two_lean_ok k Q : 7<=k -> twoLeanT k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ lin3xm8_stop.twoLeanP k.
Proof.
 intros K H. unfold twoLeanT in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 pose proof (meas_pos k Q) as P. pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 apply (lt_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 set (q:=Z.to_nat Q) in *.
 assert (S0:lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo).
 { unfold lin3e787_stop.chooseStop. cbv zeta. rewrite (proj2 (Z.leb_gt _ _)) by (clear - A;lia). rewrite (proj2 (Z.leb_le _ _)) by (clear - B P;lia). reflexivity. }
 assert (E:lin3e699_guard.lastTurn k=q).
 { rewrite Sq in *. apply (lin3w02_s16gen.stop_turn k (Z.to_nat (Q-1)) K);rewrite S0;discriminate. }
 split;[rewrite E;exact V|]. unfold lin3xm8_stop.twoLeanP. cbv zeta. rewrite E. exact (conj S0 B).
Qed.
Definition twoLeanR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 modT k 2 &&& sizeT k z r &&& twoLeanT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3ya0_z_xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem two_lean_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> twoLeanR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold twoLeanR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (two_lean_ok _ _ K St) as (VQ & Tw).
 destruct (root_ok _ _ _ K Ro) as (_ & P & _). unfold modT in Mk. apply Nat.eqb_eq in Mk.
 exact (lin3ya0_z_xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lin3xs6_z_xm8_stop.two_lean_stop n0 z Sz' A5 P Mk Tw)).
Qed.
Definition twoLeanOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if twoLeanR n0 z r then true else old n0 z t | _ => old n0 z t end.
Definition kidSound (old:nat->nat->anyLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entry n0 z src -> old n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Theorem two_over_level old : regSound old -> regSound (twoLeanOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold twoLeanOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (twoLeanR n0 z r) eqn:E;[exact (two_lean_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Lemma two_route n0 z r : twoLeanR n0 z r=true -> level (S n0) mod 4=2.
Proof. intro H. unfold twoLeanR in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Theorem two_over_line old : kidSound old -> kidSound (twoLeanOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold twoLeanOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (twoLeanR n0 z r) eqn:E;[pose proof (two_route n0 z r E) as E2;rewrite M in E2;discriminate E2|exact (Old _ _ _ src Start Nx H M)].
Qed.
End WidthS.
