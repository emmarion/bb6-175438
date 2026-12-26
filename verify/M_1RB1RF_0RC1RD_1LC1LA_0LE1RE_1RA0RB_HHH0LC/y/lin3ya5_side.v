From L3 Require lin3e221_loop lin3e137_cnt lin3v05_front lin3e705_end lin3e705_gate lin3f01_site lin3w60_step lin3e709_walk lin3e699_guard lin3h94_tail lin3h05_origin lin3h92_meter lin3v20_room lin3x07_short lin3xs6_z_x07_four.
From L3 Require lin3ya3_z_xs4_stop lin3ya8_z_xu1_kid lin3ya3_z_xs4_line lin3ya7_exit lin3y03_kid lin3y03_num lin3e83_law lin3e35_kap.
From L3 Require lin3ya5_num lin3ya5_reg lin3ya5_kid lin3ya5_line.
From Coq Require Import Arith Lia ZArith Bool.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3ya5_side: THE SIDE OF THE REGISTER BEFORE THE WORD, from the level alone: K1 (true) at k mod 8 = 0 child, 2 pinch, 5 line, 7 fold; KE (false) at 4 child, 6 pinch, 1 line, 3 fold.
   With it the stop part has ONE test on every route: quadDrop (sideOf k) k (last turn).  No level cap. *)
Definition sideOf (k:nat) : bool := match k mod 8 with 0|2|5|7 => true | _ => false end.
Local Notation uS := lin3w60_step.uS.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Lemma four_24 j : exists e,4^(j+2)=24*e+16.
Proof. induction j as [|j (e & IH)];[exists 0;reflexivity|]. cbn [Nat.add]. rewrite Nat.pow_succ_r',IH. exists (4*e+2). lia. Qed.
Theorem uS_even n : 7<=level n -> level n mod 4<>1 -> Nat.even (uS n)=match level n mod 8 with 0|6|7 => true | _ => false end.
Proof.
 intros K M. pose proof (lin3f01_site.last_room n K) as Room.
 assert (Eu:uS n=lin3e705_end.turnsLeft (S n) (22+4*lastTurn (level n))) by (unfold uS,lin3e705_gate.tailPairs;f_equal;clear;lia).
 destruct (lin3e705_end.turns_spec (S n) (22+4*lastTurn (level n)) ltac:(clear - Room;lia)) as (_ & E). rewrite <-Eu in E. clear Eu.
 assert (L:lin3e705_end.leftCount (S n)=1 \/ lin3e705_end.leftCount (S n)=2) by (unfold lin3e705_end.leftCount;destruct (Nat.even _);tauto).
 destruct (lin3v05_front.cnt_closed (S n)) as (C1 & C2).
 destruct (four_24 (S n)) as (e & E4). rewrite E4 in C1,C2.
 pose proof (Nat.div_mod_eq (level n) 8) as D. pose proof (Nat.mod_upper_bound (level n) 8 ltac:(discriminate)) as B.
 assert (M4:level n mod 4=(level n mod 8) mod 4) by (rewrite D at 1;replace (8*(level n/8)+level n mod 8) with (level n mod 8+(2*(level n/8))*4) by (clear;lia);apply Nat.Div0.mod_add).
 rewrite M4 in M. unfold level in D at 1. set (d:=level n/8) in *. set (r:=level n mod 8) in *. clearbody d r.
 revert C1 C2 E L. generalize (lin3e137_cnt.cntA (S n) false) (uS n) (lastTurn (level n)) (lin3e705_end.leftCount (S n)). intros c u q l C1 C2 E L.
 clear Room M4 E4 K.
 assert (G:(exists w,u=2*w) \/ (exists w,u=2*w+1)) by (destruct (Nat.Even_or_Odd u) as [(w & W)|(w & W)];[left|right];exists w;exact W).
 destruct G as [(w & W)|(w & W)].
 - replace (Nat.even u) with true by (symmetry;apply Nat.even_spec;exists w;exact W).
   do 8 (destruct r as [|r];[first [reflexivity|exfalso;first [apply M;reflexivity|clear M;lia]]|]). exfalso. clear - B. lia.
 - replace (Nat.even u) with false by (symmetry;apply not_true_iff_false;intro H;apply Nat.even_spec in H;destruct H as (v & V);clear - W V;lia).
   do 8 (destruct r as [|r];[first [reflexivity|exfalso;first [apply M;reflexivity|clear M;lia]]|]). exfalso. clear - B. lia.
Qed.
Lemma mod_4 k : k mod 4=(k mod 8) mod 4.
Proof. rewrite (Nat.div_mod_eq k 8) at 1. replace (8*(k/8)+k mod 8) with (k mod 8+(2*(k/8))*4) by (clear;lia). apply Nat.Div0.mod_add. Qed.
Ltac cases8 k := pose proof (Nat.mod_upper_bound k 8 ltac:(discriminate)) as B8;rewrite mod_4 in *;unfold sideOf in *;destruct (k mod 8) as [|[|[|[|[|[|[|[|r8]]]]]]]].
Theorem side_pinch n : 7<=level n -> level n mod 4=2 -> lin3e709_walk.lastSide true (uS n)=sideOf (level n).
Proof. intros K M. unfold lin3e709_walk.lastSide. rewrite (uS_even n K ltac:(rewrite M;discriminate)). cases8 (level n);try discriminate M;try reflexivity;exfalso;lia. Qed.
Theorem side_fold n : 7<=level n -> level n mod 4=3 -> lin3e709_walk.lastSide false (uS n)=sideOf (level n).
Proof. intros K M. unfold lin3e709_walk.lastSide. rewrite (uS_even n K ltac:(rewrite M;discriminate)). cases8 (level n);try discriminate M;try reflexivity;exfalso;lia. Qed.
Theorem side_kid n : 7<=level n -> level n mod 4=0 -> lin3e709_walk.lastSide false (uS n)=sideOf (level n).
Proof. intros K M. unfold lin3e709_walk.lastSide. rewrite (uS_even n K ltac:(rewrite M;discriminate)). cases8 (level n);try discriminate M;try reflexivity;exfalso;lia. Qed.
Theorem side_line n : 9<=level n -> level n mod 4=1 -> lin3ya5_line.lineSide n=sideOf (level n).
Proof.
 intros K M. unfold lin3ya5_line.lineSide,lin3e709_walk.lastSide.
 destruct (lin3v20_room.stop_room n M K) as (_ & Lc & _ & Room2 & _). cbv zeta in Room2.
 pose proof (lin3xs6_z_x07_four.turns_four n M K) as U4.
 set (kk:=lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n))) in *.
 destruct (lin3h94_tail.turns_specO true (S n) (S (S (S (S kk)))) ltac:(clear - Room2;lia)) as (_ & L4).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & L2). rewrite Lc in L2,L4.
 pose proof (Nat.div_mod_eq (level n) 4) as D. rewrite M in D.
 pose proof (lin3x07_short.turns_two_even n (level n/4-1) ltac:(clear - D K;lia) K) as T. fold kk in T.
 replace (lin3h94_tail.turnsLeftO true (S n) (S (S kk))) with (S (S (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))))) in T by (clear - L2 L4 U4;lia).
 change (Nat.even (S (S ?x))) with (Nat.even x) in T. cbn [Nat.even] in T. rewrite T.
 pose proof (Nat.div_mod_eq (level n) 8) as D8. pose proof (Nat.mod_upper_bound (level n) 8 ltac:(discriminate)) as B.
 rewrite mod_4 in M. unfold sideOf. destruct (Nat.Even_or_Odd (level n/4-1)) as [(w & W)|(w & W)].
 - assert (R:level n mod 8=5) by (clear - D D8 B W K;lia). rewrite R. replace (Nat.even _) with true by (symmetry;apply Nat.even_spec;exists w;exact W). reflexivity.
 - assert (R:level n mod 8=1) by (clear - D D8 B W K;lia). rewrite R. replace (Nat.even _) with false by (symmetry;apply not_true_iff_false;intro H;apply Nat.even_spec in H;destruct H as (v & V);clear - W V;lia). reflexivity.
Qed.
(* THE STOP PART, one hypothesis on every route *)
Theorem quad_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3ya5_num.quadDrop (sideOf k) k (lastTurn k) -> lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt B. assert (K:7<=k) by (clear - Kz;lia). destruct Rt as [M|M].
 - unfold k in B. rewrite <-(side_pinch n K M) in B. exact (lin3ya5_reg.quad_drop_pinch n0 z Kz Z1 P64 M B).
 - unfold k in B. rewrite <-(side_fold n K M) in B. exact (lin3ya5_reg.quad_drop_fold n0 z Kz Z1 P64 M B).
Qed.
Theorem quad_stop_kid n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=lin3e83_law.pK k)%Z ->
 lin3ya5_num.quadDrop (sideOf k) k q -> lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four q) (lin3y03_kid.cbOf lin3y03_num.Four (lin3e35_kap.PK k)).
Proof. intros k q Kz M P64 B. unfold k in B. rewrite <-(side_kid n ltac:(fold k;clear - Kz;lia) M) in B. exact (lin3ya5_kid.quad_kid n z Kz M P64 B). Qed.
