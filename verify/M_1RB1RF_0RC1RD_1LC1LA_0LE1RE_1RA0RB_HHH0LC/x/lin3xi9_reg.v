From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_branch lin3xg0_reg lin3xd8_reg lin3xd7_reg lin3ex4_wide lin3ex4_reg lin3x48_switch lin3v04_band lin3v08_fold lin3e699_guard lin3i22_rear lin3v05_end lin3xi9_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
(* lin3xi9_reg (S4): THE SHORT WORD AT PAIR TWO as a branch of the regular checker.  n0 = level - 5, z = level - 7 (the premise is nextAt n0 z); the level value is formed inside.
   Stop: 104's two band tests (421 < c <= 472) or the old Short test (360 < c <= 412).  No parity test: both parities are proved.  The stop label gS r is IGNORED.
   Pinch and fold; roots and rows as lin3xg0_reg.rowR takes them. *)
Definition shortS (k:nat) (Q:Z) : bool := if (1<=?Q)%Z &&& leT k Q (2401*1021) 472 &&& gtT k Q (2399*1021) 421 then true else stopT k Short Q.
Lemma short_ok k Q : 7<=k -> shortS k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ lin3xi9_pass.shortTwo k (lin3e699_guard.lastTurn k).
Proof.
 intros K H. unfold shortS in H. destruct ((1<=?Q)%Z &&& leT k Q (2401*1021) 472 &&& gtT k Q (2399*1021) 421) eqn:E.
 - apply both in E. destruct E as (E & B). apply both in E. destruct E as (Q1 & A). apply Z.leb_le in Q1.
   destruct (lin3ex1_branch.switch_ok k Q K Q1 A B) as (V & S). exact (conj V (or_introl S)).
 - destruct (stop_ok k Short Q K H) as (V & S). exact (conj V (or_intror S)).
Qed.
Definition shT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 (if modT k 2 then true else modT k 3) &&& sizeT k z r &&& shortS k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Theorem short_stop_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> lin3xi9_pass.shortTwo k (lin3e699_guard.lastTurn k) ->
 exists M fr qe h,lin3ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 [M|M] B;do 4 eexists;[exact (lin3xi9_pass.pinch_short_pass n0 z Kz Z1 M B)|exact (lin3xi9_pass.fold_short_pass n0 z Kz Z1 M B)].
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
 exact (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (short_stop_pass n0 z Sz' A5 Mr B)).
Qed.
(* the rechecked regular checker (lin3xd8_reg.allR, with lin3xg0's four-gap branch) widened by the branch *)
Definition allS (n0 z:nat) (r:RegLevel) : bool := if shT n0 z r then true else if lin3xg0_reg.swT n0 z r then true else lin3xd8_reg.allR n0 z r.
Theorem all_levelS n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allS n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allS in H. destruct (shT n0 z r) eqn:E1;[exact (short_level n0 z r src Start Nx E1)|].
 destruct (lin3xg0_reg.swT n0 z r) eqn:E2;[exact (lin3xg0_reg.sw_level n0 z r src Start Nx E2)|exact (lin3xd8_reg.all_levelR n0 z r src Start Nx H M)].
Qed.
(* KEEP *)
Theorem keep_allR n0 z r : lin3xd8_reg.allR n0 z r=true -> allS n0 z r=true.
Proof. intro H. unfold allS. rewrite H. destruct (shT n0 z r),(lin3xg0_reg.swT n0 z r);reflexivity. Qed.
Theorem keep_sw n0 z r : lin3xg0_reg.swT n0 z r=true -> allS n0 z r=true.
Proof. intro H. unfold allS. rewrite H. destruct (shT n0 z r);reflexivity. Qed.
Theorem keep_regSw n0 z r : level (S n0) mod 4<>0 -> lin3xg0_reg.regSw n0 z r=true -> allS n0 z r=true.
Proof.
 intros M H. unfold lin3xg0_reg.regSw in H. destruct (lin3xg0_reg.swT n0 z r) eqn:A;[exact (keep_sw n0 z r A)|]. apply keep_allR.
 destruct (lin3xd7_reg.lowLevelT n0 z r) eqn:B;[|exact (lin3xd8_reg.all_keepR n0 z r H)].
 unfold lin3xd8_reg.allR. rewrite (proj2 (Nat.eqb_neq _ _) M),B. reflexivity.
Qed.
Theorem keep_short n0 z r : shT n0 z r=true -> allS n0 z r=true.
Proof. intro H. unfold allS. rewrite H. reflexivity. Qed.
