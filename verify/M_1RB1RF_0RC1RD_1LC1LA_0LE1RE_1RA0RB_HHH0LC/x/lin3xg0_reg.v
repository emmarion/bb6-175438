From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_pass lin3ex4_root lin3ex4_reg lin3ex4_wide lin3xd7_reg lin3xd7_root lin3y04_switch lin3w58_rest lin3xg0_rest lin3xg0_pass lin3w54_wfast lin3w54_wlevel lin3e668_law lin3e671_law lin3e699_guard lin3e699_pin lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
(* lin3xg0_reg: THE FOUR-GAP (switch-child) STOP AS A BRANCH OF THE REGULAR CHECKER, pinch only.  n0 = level - 5, z = level - 7; the level is formed inside.
   swT ignores the stop label gS of the table (there is no constructor for this stop); the band is tested from the numbers.
   Roots and rows: whatever lin3ex4_reg.prodT and lin3xd7_reg.lowLevelT take. *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Definition F4 : Z := (1021*256*1021)%Z.
Definition tightT (k:nat) (Q:Z) : bool := leT k Q (24000*F4) 4631 &&& geT k Q (24000*F4) 4614.
Definition roomT (k:nat) (Q:Z) : bool := leT k Q (24000*F4) 4590 &&& geT k Q (24000*F4) 4212.
Definition gapT4 (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& (if tightT k Q then true else roomT k Q).
Theorem gap_ok k Q : 7<=k -> gapT4 k Q=true -> lin3xg0_rest.gapFour k (Z.to_nat Q) /\ Z.of_nat (Z.to_nat Q)=Q.
Proof.
 intros K H. unfold gapT4 in H. apply both in H. destruct H as (Q1 & H). apply Z.leb_le in Q1. split;[|exact (q_val Q Q1)].
 destruct (tightT k Q) eqn:T;[left;clear H;rename T into H;unfold tightT in H|right;clear T;unfold roomT in H];apply both in H;destruct H as (A & B);
  (apply (le_ok k Q K Q1) in A;[|vm_compute;discriminate|vm_compute;discriminate]);(apply (ge_ok k Q K Q1) in B;[|vm_compute;discriminate|vm_compute;discriminate]);
  [unfold lin3w58_rest.tightFour|unfold lin3xg0_rest.roomFour];unfold F4 in A,B;cbv zeta;clear - A B;split;lia.
Qed.
(* A LEVEL STEP FROM THE FACTS OF A STOP: any stop that delivers `both` and `sizeP`, any root and rows the product checker or the low-row checker takes. *)
Definition rowR (k z:nat) (r:RegLevel) : bool := match gW r with
 | Low2 => lin3xd7_reg.rootL r &&& lin3xd7_reg.rowL k z r | _ => lin3ex4_reg.rootK r &&& lin3ex4_reg.dateK k r &&& rowsT k z r end.
Theorem step_of_stop n0 z r (src:Q*tape) : let k:=level (S n0) in c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src ->
 sizeT k z r=true -> rootT k (gR r) (gC r)=true -> rowR k z r=true -> Z.of_nat (lin3e699_guard.lastTurn k)=gQ r ->
 (exists M fr qe h,lin3ex4_pass.both (S n0) M fr qe /\ lin3ex4_pass.sizeP (S n0) z M fr qe h) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros k Start Nx Sz Ro Rw VQ (M & fr & qe & h & LP & Sp).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 rename Sz into Kz. rename A5 into Z1. assert (K:7<=k) by (clear - Kz;lia).
 destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 assert (Cq:rootDate k<=lin3e699_guard.lastTurn k) by (clear - V VQ A2;lia). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF. pose proof (cap_ok z A4) as Zb.
 unfold rowR in Rw.
 destruct (gW r) eqn:W;try (apply both in Rw;destruct Rw as (Rw & Rows);apply both in Rw;destruct Rw as (B & D);unfold rowsT in Rows;cbv zeta in Rows;rewrite W in Rows;
   apply both in Rows;destruct Rows as (Fl & Rows);apply front_ok in Fl;unfold lin3ex4_reg.rootK in B;rewrite W in B;unfold lin3ex4_reg.dateK in D).
 - rewrite level_eq in Rows. destruct (gR r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
   + exact (lin3ex4_root.first_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq Rows).
   + exact (lin3ex4_root.first_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq Rows).
   + exact (lin3ex4_root.extra_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx (proj1 RP) (proj2 RP) Rows).
   + exact (lin3ex4_root.void_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Rows).
   + destruct (gC r mod 4=?1)%Z eqn:D1.
     * exact (lin3ex4_root.occ_one n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx (mod_date _ r 1 V D1) RP Rows).
     * destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3ex4_root.occ_three n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P EX EF Fl LP Sp Start Nx C3 (or_introl RP) Rows Ex).
   + destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3ex4_root.occ_three n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P EX EF Fl LP Sp Start Nx C3 (or_intror RP) Rows Ex).
   + exact (lin3ex4_root.occ_high n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx (mod_date _ r 1 V D) RP Rows).
 - apply both in Rows. destruct Rows as (R1 & R2). apply both in R1. destruct R1 as (R0 & R1). apply Z.leb_le in R0. rewrite paid_eq in R1. rewrite rest_eq in R2. destruct (gR r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
   + exact (lin3ex4_root.first_tight n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq R1 R2 R0).
   + exact (lin3ex4_root.first_tight n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq R1 R2 R0).
 - apply both in Rows. destruct Rows as (R1 & R2). rewrite odd_eq in R1. rewrite rest_eq in R2. destruct (gR r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
   + exact (lin3ex4_root.first_odd2 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq R1 R2).
   + exact (lin3ex4_root.first_odd2 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq R1 R2).
   + exact (lin3ex4_root.void_odd2 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP R1 R2).
 - apply both in Rw. destruct Rw as (B & Rw). unfold lin3xd7_reg.rowL in Rw. cbv zeta in Rw. rewrite W in Rw. apply both in Rw. destruct Rw as (Rw & Rs). apply both in Rw. destruct Rw as (Fl & Rw).
   apply front_ok in Fl. rewrite rest_eq in Rs. rewrite lin3w54_wfast.evenRow_e in Rw. pose proof (lin3xd7_root.low_even2 k _ _ _ K EX EF Rw) as Lw.
   unfold lin3xd7_reg.rootL in B. destruct (gR r);try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
   + exact (lin3xd7_root.first_low n0 z src _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX Fl LP Sp Start Nx _ Lw Rs RP Cq).
   + exact (lin3xd7_root.first_low n0 z src _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX Fl LP Sp Start Nx _ Lw Rs RP Cq).
   + exact (lin3xd7_root.void_low n0 z src _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX Fl LP Sp Start Nx _ Lw Rs RP).
 - rewrite lin3w54_wfast.levelE_eq in Rows. destruct (gR r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
   + exact (lin3ex4_root.first_even3 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq Rows).
   + exact (lin3ex4_root.first_even3 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sp Start Nx RP Cq Rows).
 - destruct (gR r);discriminate B.
Qed.
Definition swT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 modT k 2 &&& sizeT k z r &&& gapT4 k (gQ r) &&& lin3y04_switch.leftT (S (S n0)) (gQ r) &&& rootT k (gR r) (gC r) &&& rowR k z r.
(* the stop alone, from the head tests: what a level with this stop and a row kind not in rowR (226) can still use *)
Theorem stop_from n0 z o C Q : let k:=level (S n0) in k=z+7 -> 1<=z -> modT k 2=true -> gapT4 k Q=true -> lin3y04_switch.leftT (S (S n0)) Q=true -> rootT k o C=true ->
 Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ exists M fr qe h,lin3ex4_pass.both (S n0) M fr qe /\ lin3ex4_pass.sizeP (S n0) z M fr qe h.
Proof.
 intros k Kz Z1 Mk Gp Lf Ro. unfold modT in Mk. apply Nat.eqb_eq in Mk. assert (K:7<=k) by (clear - Kz;lia).
 destruct (gap_ok _ _ K Gp) as (G & Qv). destruct (lin3xg0_rest.gap_facts (S n0) _ K G) as (Lt & St & Bd & Co).
 assert (VQ:Z.of_nat (lin3e699_guard.lastTurn k)=Q) by (unfold k;rewrite Lt;exact Qv). rewrite <-Lt in St,Bd,Co.
 destruct (root_ok _ o C K Ro) as (_ & P & _). split;[exact VQ|].
 exact (lin3xg0_pass.switch_pass n0 z Kz Z1 P Mk St Bd Co (lin3y04_switch.left_ok _ _ _ VQ Lf)).
Qed.
Theorem sw_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> swT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold swT in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & Lf).
 apply both in H. destruct H as (H & Gp). apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 destruct (stop_from n0 z (gR r) (gC r) (gQ r) Sz' A5 Mk Gp Lf Ro) as (VQ & Rd).
 exact (step_of_stop n0 z r src Start Nx Sz Ro Rw VQ Rd).
Qed.
(* the regular checker widened by the branch; the base is lin3xd7_reg.lowLevelT and lin3ex4_wide.allW (which contains lin3y03_level.regT and lin3ex4_reg.prodT) *)
Definition regSw (n0 z:nat) (r:RegLevel) : bool := if swT n0 z r then true else if lin3xd7_reg.lowLevelT n0 z r then true else lin3ex4_wide.allW n0 z r.
Theorem regSw_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> regSw n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H Mk. unfold regSw in H.
 destruct (swT n0 z r) eqn:E1;[exact (sw_level n0 z r src Start Nx E1)|].
 destruct (lin3xd7_reg.lowLevelT n0 z r) eqn:E2;[exact (lin3xd7_reg.low_level n0 z r src Start Nx E2)|].
 exact (lin3ex4_wide.all_levelW n0 z r src Start Nx H Mk).
Qed.
Theorem regSw_keep n0 z r : lin3ex4_wide.allW n0 z r=true \/ lin3xd7_reg.lowLevelT n0 z r=true -> regSw n0 z r=true.
Proof. intro H. unfold regSw. destruct (swT n0 z r),(lin3xd7_reg.lowLevelT n0 z r),(lin3ex4_wide.allW n0 z r),H;auto. Qed.
