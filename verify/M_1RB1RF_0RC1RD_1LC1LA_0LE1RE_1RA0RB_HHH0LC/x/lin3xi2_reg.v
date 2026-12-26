From BusyCoq Require BB62 TM.
From L3 Require lin3xi2_step lin3xi2_pass lin3xi2_gap lin3xi2_num lin3xi2_face lin3xi2_spent lin3xg0_reg lin3xg0_rest lin3ex4_wide lin3xd7_reg lin3e786_test lin3e786_switch lin3ex4_pass lin3ex4_root lin3ex4_reg lin3ex4_wide lin3xd7_reg lin3xd7_root lin3y04_switch lin3w58_rest lin3xg0_rest lin3xg0_pass lin3w54_wfast lin3w54_wlevel lin3e668_law lin3e671_law lin3e699_guard lin3e699_pin lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
From L3 Require Import lin3xg0_reg.
(* lin3xi2_reg (gen_reg.py): ONE checker for a regular level (pinch or fold) whose ROW TWO is UNPAID AT A DATE 0 MOD 4 over a First root.
   n0 = level - 5, z = level - 7.  The table's row kind must read Low2 (there is no constructor of its own); rowZ tests 0 mod 4.  Stops: the four-gap stop of the pinch, One / Three / ThreeLean / Four of the pinch, One / Three / Four / FourLean of the fold.
   regZ widens lin3xg0_reg.regSw. *)
Local Notation rootDate := lin3e671_law.rootDate.
Definition rowZ (k z:nat) (r:RegLevel) : bool :=
 let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 (match gW r with Low2 => true | _ => false end) &&& (U2 mod 4=?0)%Z &&& frontT U4 us z &&& lin3xi2_num.zeroRowT k U2 (F+1)%Z X &&& lin3xi2_face.threeOK k U2 X &&& restF k z X U2 U3 U4 us.
Definition rootZ (r:RegLevel) : bool := match gR r with First | FirstOdd => true | _ => false end.
Definition stopZ (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 if modT k 2 &&& gapT4 k (gQ r) &&& lin3y04_switch.leftT (S (S n0)) (gQ r) then true else lin3xi2_pass.stopRB k (gS r) &&& stopT k (gS r) (gQ r).
Definition zeroLevelT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 rootZ r &&& sizeT k z r &&& stopZ n0 z r &&& rootT k (gR r) (gC r) &&& rowZ k z r.
Theorem stop_from_zero n0 z r : let k:=level (S n0) in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> stopZ n0 z r=true ->
 Z.of_nat (lin3e699_guard.lastTurn k)=gQ r /\ exists M fr qe h,lin3xi2_step.lastPassB (S n0) M fr qe /\ lin3ex4_pass.sizeP (S n0) z M fr qe h.
Proof.
 intros k Kz Z1 P H. assert (K:7<=k) by (clear - Kz;lia). unfold stopZ in H. cbv zeta in H. fold k in H.
 destruct (modT k 2 &&& gapT4 k (gQ r) &&& lin3y04_switch.leftT (S (S n0)) (gQ r)) eqn:E.
 - clear H. apply both in E. destruct E as (E & Lf). apply both in E. destruct E as (Mk & Gp). unfold modT in Mk. apply Nat.eqb_eq in Mk.
   destruct (gap_ok _ _ K Gp) as (G & Qv). destruct (lin3xg0_rest.gap_facts (S n0) _ K G) as (Lt & St & Bd & Co).
   assert (VQ:Z.of_nat (lin3e699_guard.lastTurn k)=gQ r) by (unfold k;rewrite Lt;exact Qv). rewrite <-Lt in St,Bd,Co. split;[exact VQ|].
   exact (lin3xi2_gap.switch_passB n0 z Kz Z1 P Mk St Bd Co (lin3y04_switch.left_ok _ _ _ VQ Lf)).
 - apply both in H. destruct H as (R & St). destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). split;[exact VQ|].
   exact (lin3xi2_pass.stop_passB n0 z (gS r) Kz Z1 P R SP).
Qed.
Theorem zero_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> zeroLevelT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold zeroLevelT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St). apply both in H. destruct H as (B & Sz).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 destruct (stop_from_zero n0 z r Sz A5 P St) as (VQ & M & fr & qe & h & LP & Sp). fold k in VQ.
 assert (Cq:rootDate k<=lin3e699_guard.lastTurn k) by (clear - V VQ A2;lia).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF. pose proof (cap_ok z A4) as Zb.
 unfold rowZ in Rw. cbv zeta in Rw. do 5 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in R2. rewrite rest_eq in R.
 destruct (lin3xi2_num.zero_facts k _ _ (row 0 r) K EX EF R1) as (E2 & Zt & _ & Ch).
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 unfold rootZ in B. destruct (gR r);try discriminate B;cbn [rootP] in RP;cbv zeta in RP;
  exact (lin3xi2_step.zero_first n0 z src _ _ _ _ _ M fr qe h Sz A5 Zb P Big EX R2 LP Sp E2 Zt Tp R R0 RP Cq Start Nx).
Qed.
Definition regZ (n0 z:nat) (r:RegLevel) : bool := if zeroLevelT n0 z r then true else regSw n0 z r.
Theorem regZ_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> regZ n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H Mk. unfold regZ in H. destruct (zeroLevelT n0 z r) eqn:E;[exact (zero_level n0 z r src Start Nx E)|].
 exact (regSw_level n0 z r src Start Nx H Mk).
Qed.
Theorem regZ_keep n0 z r : regSw n0 z r=true -> regZ n0 z r=true.
Proof. intro H. unfold regZ. rewrite H. destruct (zeroLevelT n0 z r);reflexivity. Qed.
