From BusyCoq Require BB62 TM.
From L3 Require lin3xf1_pass lin3xf1_root lin3xe6_wide lin3xe6_reg lin3xe9_reg lin3ex4_reg lin3y03_gap lin3w41_band lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
(* lin3xf1_reg: CHECKER of a pinch or fold level whose stop is Wide or Lift WITH MARKER 0 STILL THERE at the date after the last turn (the stop leaves the root row at visit count S (S q)).
   No test of the root date for a first root.  Row two Paid over every root class (Tight only over a first root); row two unpaid (Odd2 up to AP, Low2) over a first root through lin3xe6_reg.rowLA.
   n0 = level - 5, z = level - 7; inside, every test (liftT, stopT, rootT, rows) takes the LEVEL VALUE.  One level step each; nothing here says that the machine never halts. *)
Definition bandK (s:stopKind) : bool := match s with Wide | Lift => true | _ => false end.
Definition lowK (r:RegLevel) : bool := match gR r,gW r with (First|FirstOdd),(Odd2|Low2) => true | _,_ => false end.
Definition rootW (r:RegLevel) : bool := match gR r,gW r with (First|FirstOdd),(Paid|Tight) => true | (Void|Extra|Low|Mid|High),Paid => true | _,_ => false end.
Definition pass2T (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 lin3xe9_reg.routeZ k &&& bandK (gS r) &&& lin3y03_gap.liftT k (gQ r) &&&
 if lowK r then sizeT k z r &&& stopT k (gS r) (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xe6_reg.rowLA k z r
 else rootW r &&& commonT n0 z r &&& lin3ex4_reg.dateK k r.
Lemma band_ok k s : bandK s=true -> stopP k s -> lin3w41_band.liftFour k (lastTurn k).
Proof. intros B SP. destruct s;try discriminate B;cbn [stopP] in SP;cbv zeta in SP;[exact (lin3w41_band.lift_wide _ _ SP)|exact SP]. Qed.
Theorem pass2_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> pass2T n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold pass2T in H. cbv zeta in H. apply both in H. destruct H as (H & Rest). apply both in H. destruct H as (H & Lt). apply both in H. destruct H as (H & Bk).
 assert (Rt:level (S n0) mod 4=2 \/ level (S n0) mod 4=3).
 { unfold lin3xe9_reg.routeZ in H. destruct (Nat.eqb _ 2) eqn:M in H;[left;exact (proj1 (Nat.eqb_eq _ _) M)|right;exact (proj1 (Nat.eqb_eq _ _) H)]. }
 clear H. destruct (lowK r) eqn:Lk.
 - set (k:=level (S n0)) in *. apply both in Rest. destruct Rest as (Rest & Rw). apply both in Rest. destruct Rest as (Rest & Ro). apply both in Rest. destruct Rest as (Sz & St).
   unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
   assert (K:7<=k) by (clear - Sz;lia).
   destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
   assert (Big:2*(8*k+64)<=lin3e671_law.rootDate k) by (clear - V A3;lia).
   assert (Cq:lin3e671_law.rootDate k<lastTurn k) by (clear - V VQ A2;lia).
   pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF.
   destruct (lin3xe6_reg.rowLA_ok k z r K EF Rw) as (Fr & (f2 & Lw) & Rs).
   assert (First':lin3e695_law.rootFirst k (lin3e671_law.rootDate k)) by (unfold lowK in Lk;destruct (gR r);try discriminate Lk;exact RP).
   pose proof (lin3y03_gap.lift_ok k (gQ r) K P VQ Lt) as Pos.
   exact (lin3xe6_wide.first_low2 n0 z src _ _ _ _ _ _ _ _ _ Sz A5 (cap_ok z A4) P Big (scale_ok k) Fr
    (proj1 (lin3xf1_pass.stop_pass2 n0 z Sz A5 Rt (band_ok _ _ Bk SP) Pos Cq)) (lin3xf1_pass.size_lift n0 z Sz A5 Rt) Pos Start Nx f2 Lw Rs First').
 - apply both in Rest. destruct Rest as (Rest & D). apply both in Rest. destruct Rest as (B & T).
   destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
   pose proof (cap_ok z Zb0) as Zb. assert (Cq:lin3e671_law.rootDate (level (S n0))<lastTurn (level (S n0))) by (clear - Cq3;lia). pose proof (Nat.lt_le_incl _ _ Cq) as Cq'.
   pose proof (lin3y03_gap.lift_ok (level (S n0)) (gQ r) ltac:(clear - Kz;lia) P VQ Lt) as Pos.
   pose proof (lin3xf1_pass.stop_pass2 n0 z Kz Z1 Rt (band_ok _ _ Bk SP) Pos Cq) as LP. pose proof (lin3xf1_pass.size_lift n0 z Kz Z1 Rt) as Sz.
   unfold rootW in B. unfold lin3ex4_reg.dateK in D. unfold rowsP in Rw. destruct (gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
   + exact (lin3xf1_root.first_paid2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx RP Rw).
   + exact (lin3xf1_root.first_tight2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx RP Cq' (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw))).
   + exact (lin3xf1_root.first_paid2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx RP Rw).
   + exact (lin3xf1_root.first_tight2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx RP Cq' (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw))).
   + exact (lin3xf1_root.extra_paid2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx (proj1 RP) (proj2 RP) Rw).
   + exact (lin3xf1_root.void_paid2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb Big EX EF Fl LP Sz Pos Start Nx RP Rw).
   + destruct (gC r mod 4=?1)%Z eqn:D1.
     * exact (lin3xf1_root.occ_one2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb Big EX EF Fl LP Sz Pos Start Nx (mod_date _ r 1 V D1) RP Rw).
     * destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3xf1_root.occ_three2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx C3 (or_introl RP) Rw Ex).
   + destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3xf1_root.occ_three2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Pos Start Nx C3 (or_intror RP) Rw Ex).
   + exact (lin3xf1_root.occ_high2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb Big EX EF Fl LP Sz Pos Start Nx (mod_date _ r 1 V D) RP Rw).
Qed.
