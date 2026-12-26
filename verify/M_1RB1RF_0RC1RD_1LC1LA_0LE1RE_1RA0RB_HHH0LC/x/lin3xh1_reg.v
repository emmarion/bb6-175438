From BusyCoq Require BB62 TM.
From L3 Require lin3xh1_contact lin3xh1_root lin3ex4_pass lin3xd8_reg lin3e259_index lin3e671_law lin3e699_guard lin3w48_c_w12_level lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e27_geo lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
(* lin3xh1_reg: CHECKER BRANCH for a pinch or fold level whose root is OCCUPIED ("High2") with contact charge A in 120..330 (15 A / X, X = 4^P) at a root date 1 mod 4 and row two Paid,
   for every stop of lin3ex4_pass.stopR.  The table carries the root kind High; only the class test differs from lin3y03_num.classT (21999 in the place of 15999, i.e. 330 for 240).
   n0 = level - 5, z = level - 7; inside, every test takes the LEVEL VALUE.  One level step; nothing here says that the machine never halts. *)
Local Notation rootDate := lin3e671_law.rootDate.
Definition classW (k:nat) (C:Z) : bool := (underP k C (topL C) 21999 &&& aboveP k C (topL C) (301*lam2*2^32) 150)%Z.
Definition rootW (k:nat) (C:Z) : bool := ((64<=?scaleT k) &&& (4<=?C) &&& limitP k C &&& aboveP k C (topL C) (lam2*2^30+1) 1 &&& classW k C)%Z.
Theorem rootW_ok k C : 7<=k -> rootW k C=true -> Z.of_nat (rootDate k)=C /\ (64<=lin3e83_law.pK k)%Z /\ lin3xh1_contact.highW k.
Proof.
 intros K H. unfold rootW in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & Y). apply both in H. destruct H as (H & X). apply both in H. destruct H as (P & C4).
 apply Z.leb_le in P,C4. rewrite <-(scale_ok k) in P. pose proof (date_ok k C K P C4 X Y) as E.
 split;[rewrite E;exact (cn_val C C4)|]. split;[exact P|].
 pose proof (top_gain C C4) as Tg. change (lin3e547_product.increase (Z.to_nat C)) with (lin3e555_order.gainAt lam2 (Z.to_nat C) (lin3e259_index.markerAt 2 (Z.to_nat C))) in Tg.
 unfold classW in T. apply both in T. destruct T as (T1 & T2). apply (lin3xh1_contact.high_root_w k K P);rewrite E,Tg.
 - exact (under_ok k C K C4 _ 21999 (top_nn C) ltac:(lia) T1).
 - exact (above_ok k C K C4 (topL C) (301*lam2*2^32)%Z 150 (top_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) T2).
Qed.
Definition isHigh (r:RegLevel) : bool := match gR r,gW r with High,Paid => true | _,_ => false end.
Definition highT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 isHigh r &&& lin3ex4_pass.stopR k (gS r) &&& (gC r mod 4=?1)%Z &&& sizeT k z r &&& stopT k (gS r) (gQ r) &&& rootW k (gC r) &&& rowsT k z r.
Theorem high_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> highT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold highT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St). apply both in H. destruct H as (H & Sz).
 apply both in H. destruct H as (H & M1). apply both in H. destruct H as (B & R).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). destruct (rootW_ok k (gC r) K Ro) as (V & P & Band).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF.
 unfold isHigh in B. destruct (gR r);try discriminate B. unfold rowsT in Rw. destruct (gW r);try discriminate B.
 cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). apply front_ok in Fr. rewrite level_eq in Rw.
 destruct (lin3ex4_pass.stop_pass n0 z (gS r) Sz A5 P R SP) as (M & fr & qe & h & LP & Sp).
 exact (lin3xh1_root.occ_w n0 z src _ _ _ _ _ _ M fr qe h Sz A5 (cap_ok z A4) P Big (scale_ok k) EF Fr LP Sp Start Nx (mod_date _ r 1 V M1) Band Rw).
Qed.
(* the widest regular checker of lin3xd8 with the new branch in front *)
Definition allH (n0 z:nat) (r:RegLevel) : bool := if highT n0 z r then true else lin3xd8_reg.allR n0 z r.
Theorem allH_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allH n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. intros Start Nx H M. unfold allH in H. destruct (highT n0 z r) eqn:E;[exact (high_level n0 z r src Start Nx E)|exact (lin3xd8_reg.all_levelR n0 z r src Start Nx H M)]. Qed.
Theorem allH_keep n0 z r : lin3xd8_reg.allR n0 z r=true -> allH n0 z r=true.
Proof. intro H. unfold allH. destruct (highT n0 z r);[reflexivity|exact H]. Qed.
