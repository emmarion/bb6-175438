From BusyCoq Require BB62 TM.
From L3 Require lin3xt4_ostop lin3xp1_stop lin3v05_front lin3e705_end lin3i05_law lin3f01_site lin3e137_cnt lin3v16_modes lin3xo1_reg lin3w02_s16gen lin3w13_rootg lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xt4_reg: THE THINNEST BRANCH that uses the stop part lin3xt4_ostop.one_odd_stop: pinch levels 2 mod 8 (odd turns), stop CrossOne with 15/4 < R <= 5.
   Test: 15 y < 4 X (R > 15/4; it implies the last-turn test 5 y < 8 X) and X <= 5 y (R <= 5), X = 2^pK, y = measured k Q.  Roots and rows as lin3xg0_reg.rowR.
   n0 = level - 5, z = level - 7.  The product form would make of it: the same stop part, selected by its stop key (CrossOne, lean, odd turns) instead of by this branch. *)
Definition oneOddT (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& ltT k Q 15 4 &&& geT k Q 5 1.
Theorem one_odd_ok k Q : 7<=k -> oneOddT k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ lin3xt4_ostop.oneOddP k.
Proof.
 intros K H. unfold oneOddT in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 pose proof (meas_pos k Q) as P. pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 apply (lt_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 set (q:=Z.to_nat Q) in *.
 assert (S0:lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne).
 { unfold lin3e787_stop.chooseStop. cbv zeta. rewrite (proj2 (Z.leb_le _ _)) by (clear - B;lia). reflexivity. }
 assert (E:lin3e699_guard.lastTurn k=q).
 { rewrite Sq in *. apply (lin3w02_s16gen.turn_band k (Z.to_nat (Q-1)) K);[clear - B P;lia|rewrite lin3w02_s16gen.lam2_num;clear - A P;lia]. }
 split;[rewrite E;exact V|]. unfold lin3xt4_ostop.oneOddP. rewrite E. split;[exact S0|]. clear - A. exact A.
Qed.
Definition mod8T (k:nat) : bool := Nat.eqb (k mod 8) 2.
Lemma mod8_ok k : mod8T k=true -> k mod 8=2 /\ k mod 4=2.
Proof.
 unfold mod8T. intro H. apply Nat.eqb_eq in H. split;[exact H|]. pose proof (Nat.div_mod_eq k 8) as D. rewrite H in D. rewrite D.
 replace (8*(k/8)+2) with (2+(2*(k/8))*4) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Theorem turns_odd n : level n mod 8=2 -> 7<=level n -> Nat.even (lin3v16_modes.uOne n)=false.
Proof.
 intros M8 K. pose proof (lin3f01_site.last_room n K) as Room.
 destruct (lin3e705_end.turns_spec (S n) (18+4*lin3e699_guard.lastTurn (level n)) ltac:(clear - Room;lia)) as (_ & Eu).
 fold (lin3v16_modes.uOne n) in Eu.
 destruct (lin3i05_law.two_left n) as (_ & Two).
 { clear - M8. pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M8 in D. rewrite D. replace (8*(level n/8)+2) with (2+(2*(level n/8))*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
 rewrite Two in Eu.
 destruct (lin3v05_front.cnt_closed (S n)) as (C1 & C2).
 pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M8 in D. set (d:=level n/8) in *.
 assert (N:S n+1=8*d) by (clear - D K;unfold level in D,K;lia).
 assert (E4:4^(S n+2)=4*16^(4*d)).
 { replace (S n+2) with (1+2*(4*d)) by (clear - N;lia). rewrite Nat.pow_add_r,Nat.pow_mul_r. reflexivity. }
 assert (E6:exists e,16^(4*d)=1+15*e).
 { clear. generalize (4*d). intro j. induction j as [|j (e & IH)];[exists 0;reflexivity|]. rewrite Nat.pow_succ_r',IH. exists (1+16*e). lia. }
 destruct E6 as (e & E6). rewrite E4,E6 in C1,C2.
 apply Bool.not_true_iff_false. intro Ev. apply Nat.even_spec in Ev. destruct Ev as (w & Ew).
 clear E4 Two Room M8 D K. revert C1 C2 Eu Ew. generalize (lin3e137_cnt.cntA (S n) false) (lin3v16_modes.uOne n) (lin3e699_guard.lastTurn (level n)). intros c u q C1 C2 Eu Ew.
 assert (Ec:c+4*d=28+460*e) by (clear - C1 C2 N;lia).
 clear - Ec Eu Ew. lia.
Qed.
Definition oneOddR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 mod8T k &&& sizeT k z r &&& oneOddT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem one_odd_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> oneOddR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold oneOddR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (one_odd_ok _ _ K St) as (VQ & Tw).
 destruct (root_ok _ _ _ K Ro) as (_ & P & _). destruct (mod8_ok _ Mk) as (M8 & M4).
 exact (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lin3xt4_ostop.one_odd_stop n0 z Sz' A5 P M4 (turns_odd (S n0) M8 K) Tw)).
Qed.
