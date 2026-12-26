From BusyCoq Require BB62 TM.
From L3 Require lin3xm8_stop lin3w02_s16gen lin3w13_rootg lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3xm2_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
From L3 Require lin3xm8_reg lin3xu6_stop lin3xu6_kid lin3xs4_kid lin3xu6_exit.
(* lin3xu6_branch: THE THIN BRANCH leanCrossR for pinch and fold: CrossTwo and CrossFour up to R = 60/13 (no lower limit: the slack / full heads are inside); any root and rows lin3xg0_reg.rowR takes.  The stop label is ignored.
   leanCrossOver old: over any sound checker, with keep.  The child: the stop parts from the same number test (kid_cross_part, kid_cross_partO).  MENTIONS THE OLD BASE (number tests, rowR). *)
Definition leanCrossT (k:nat) (Q:Z) : bool := if lin3xm8_reg.twoLeanT k Q then true else stopT k FourLean Q.
Theorem lean_cross_ok k Q : 7<=k -> leanCrossT k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ (lin3xm8_stop.twoLeanP k \/ lin3xu6_stop.fourLeanP k).
Proof.
 intros K H. unfold leanCrossT in H. destruct (lin3xm8_reg.twoLeanT k Q) eqn:E.
 - destruct (lin3xm8_reg.two_lean_ok k Q K E) as (V & P). exact (conj V (or_introl P)).
 - destruct (stop_ok k FourLean Q K H) as (V & P). exact (conj V (or_intror P)).
Qed.
Definition leanCrossR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 (if modT k 2 then true else modT k 3) &&& sizeT k z r &&& leanCrossT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Lemma cross_route n0 z r : leanCrossR n0 z r=true -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3.
Proof.
 intro H. unfold leanCrossR in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)).
 destruct (modT (level (S n0)) 2) eqn:E;[left;exact (proj1 (Nat.eqb_eq _ _) E)|right;exact (proj1 (Nat.eqb_eq _ _) H)].
Qed.
Theorem lean_cross_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> leanCrossR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H0. pose proof (cross_route n0 z r H0) as Mk. pose proof H0 as H. unfold leanCrossR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (_ & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (lean_cross_ok _ _ K St) as (VQ & Tw).
 destruct (root_ok _ _ _ K Ro) as (_ & P & _).
 refine (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lin3xu6_stop.part_both (S n0) z _)).
 destruct Tw as [T|T];[exact (lin3xu6_stop.two_all n0 z Sz' A5 P Mk T)|exact (lin3xu6_stop.four_all n0 z Sz' A5 P Mk T)].
Qed.
Definition leanCrossOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if leanCrossR n0 z r then true else old n0 z t | _ => old n0 z t end.
Theorem cross_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (leanCrossOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold leanCrossOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (leanCrossR n0 z r) eqn:E;[exact (lean_cross_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem cross_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (leanCrossOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold leanCrossOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (leanCrossR n0 z r) eqn:E;[destruct (cross_route n0 z r E) as [E2|E2];rewrite M in E2;discriminate E2|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem cross_over_keep old n0 z t : old n0 z t=true -> leanCrossOver old n0 z t=true.
Proof. intro H. unfold leanCrossOver. destruct t as [r|r|r];try exact H. destruct (leanCrossR n0 z r);[reflexivity|exact H]. Qed.
Theorem cross_over_new old n0 z r : leanCrossR n0 z r=true -> leanCrossOver old n0 z (Reg r)=true.
Proof. intro H. unfold leanCrossOver. rewrite H. reflexivity. Qed.
(* THE CHILD, whole range up to 60/13 *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation PK := lin3e35_kap.PK.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Theorem kid_two_all n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xm8_stop.twoLeanP k ->
 lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n (lin3y03_kid.hhOf Two q) (lin3y03_kid.cbOf Two (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) RC Sg.
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_two_part n z Kz K4 Pk (conj Stop (conj Lo Hi)) RC Sg).
 - exact (lin3xs4_kid.stop_plain n z Two Kz K4 Pk eq_refl (conj Stop (or_intror Lo)) ltac:(discriminate) RC Sg).
Qed.
Theorem kid_two_allO n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xm8_stop.twoLeanP k ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (lin3y03_kid.hhOf Two q) (lin3y03_kid.cbOf Two (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) Odd Ca Og.
 destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_two_partO n z Kz K4 Pk (conj Stop (conj Lo Hi)) Odd Ca Og).
 - exact (lin3xs4_kid.ostop_two n z Kz K4 Pk (conj Stop (or_intror Lo)) Odd Ca Og).
Qed.
Lemma four_low (a y:Z) : (4*a<=15*256*1021*1021*y -> 4*a<=15*1021*256*1021*y)%Z.
Proof. lia. Qed.
Theorem kid_four_all n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xu6_stop.fourLeanP k ->
 lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n (lin3y03_kid.hhOf Four q) (lin3y03_kid.cbOf Four (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) RC Sg.
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_four_part n z Kz K4 Pk (conj Stop (conj Lo Hi)) RC Sg).
 - exact (lin3xs4_kid.stop_plain n z Four Kz K4 Pk eq_refl (conj Stop (or_intror (four_low _ _ Lo))) ltac:(discriminate) RC Sg).
Qed.
Theorem kid_four_allO n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xu6_stop.fourLeanP k ->
 rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (lin3y03_kid.hhOf Four q) (lin3y03_kid.cbOf Four (PK k)).
Proof.
 intros k q Kz K4 Pk (Stop & Hi) Odd Ca Og.
 destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
 - exact (lin3xu6_kid.kid_four_partO n z Kz K4 Pk (conj Stop (conj Lo Hi)) Odd Ca Og).
 - exact (lin3xs4_kid.ostop_plain n z Four Kz K4 Pk eq_refl (conj Stop (or_intror (four_low _ _ Lo))) Odd Ca Og).
Qed.
