(* lin3ya0_z_xi9_reg: lin3xi9_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_branch lin3ya0_z_ex1_branch lin3xg0_reg lin3ya0_z_xg0_reg lin3xd8_reg lin3ya0_z_xd8_reg lin3xd7_reg lin3ya0_z_xd7_reg lin3ex4_wide lin3ya0_z_ex4_wide lin3ex4_reg lin3ya0_z_ex4_reg lin3x48_switch lin3v04_band lin3v08_fold lin3xs6_z_v08_fold lin3e699_guard lin3i22_rear lin3v05_end lin3xi9_pass lin3xs6_z_xi9_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3ya0_z_w48_fast lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xi9_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition shortS (k:nat) (Q:Z) : bool := if (1<=?Q)%Z &&& leT k Q (2401*1021) 472 &&& gtT k Q (2399*1021) 421 then true else stopT k Short Q.
Lemma short_ok k Q : 7<=k -> shortS k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ lin3xi9_pass.shortTwo k (lin3e699_guard.lastTurn k).
Proof.
 intros K H. unfold shortS in H. destruct ((1<=?Q)%Z &&& leT k Q (2401*1021) 472 &&& gtT k Q (2399*1021) 421) eqn:E.
 - apply both in E. destruct E as (E & B). apply both in E. destruct E as (Q1 & A). apply Z.leb_le in Q1.
   destruct (lin3ya0_z_ex1_branch.switch_ok k Q K Q1 A B) as (V & S). exact (conj V (or_introl S)).
 - destruct (stop_ok k Short Q K H) as (V & S). exact (conj V (or_intror S)).
Qed.
Definition shT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 (if modT k 2 then true else modT k 3) &&& sizeT k z r &&& shortS k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3ya0_z_xg0_reg.rowR k z r.
Theorem short_stop_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> lin3xi9_pass.shortTwo k (lin3e699_guard.lastTurn k) ->
 exists M fr qe h,lin3xs6_z_ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 [M|M] B;do 4 eexists;[exact (lin3xs6_z_xi9_pass.pinch_short_pass n0 z Kz Z1 M B)|exact (lin3xs6_z_xi9_pass.fold_short_pass n0 z Kz Z1 M B)].
Qed.
Theorem short_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> shT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold shT in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (short_ok _ _ K St) as (VQ & B).
 assert (Mr:level (S n0) mod 4=2 \/ level (S n0) mod 4=3).
 { unfold modT in Mk. destruct (Nat.eqb (level (S n0) mod 4) 2) eqn:E;[left;exact (proj1 (Nat.eqb_eq _ _) E)|right;exact (proj1 (Nat.eqb_eq _ _) Mk)]. }
 exact (lin3ya0_z_xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (short_stop_pass n0 z Sz' A5 Mr B)).
Qed.
End WidthS.
