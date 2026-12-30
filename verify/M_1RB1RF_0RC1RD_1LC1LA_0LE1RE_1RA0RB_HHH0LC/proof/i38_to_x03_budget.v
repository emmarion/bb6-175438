(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e137_to_e293_walk e20_to_xh4_ser e21_to_e196_balance e227_to_e373_lift e270_to_e615_leaf e311_to_e525_entry e407_to_e490_ten e415_to_e415_join e445_to_i49_final
 e488_to_e607_rise e494_to_h10_route e83_to_e105_model e89_to_e493_accept e89_to_e701_range h90_to_h90_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3i38_budget.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e653_find lin3e699_guard lin3e699_bound lin3h92_meter.
Local Opaque P0K lastTurn lastTurnL.
Lemma measured_eq k q : lin3e699_pin.measured k q=16336*measuredL k q.
Proof.
 unfold lin3e699_pin.measured,measuredL,Yq. rewrite !p2_pow.
 change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50. change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
 change (Z.of_nat (5-2)) with 3. change (Z.of_nat (4-2)) with 2.
 change (2^50) with (16*2^46). change (1021^3) with (1021*1021^2). ring.
Qed.
Lemma charge_eq k q : charge k q=16336*chargeL k q.
Proof.
 unfold charge,chargeL. fold (lin3e699_pin.measured k q).
 rewrite measured_eq. ring.
Qed.
Lemma charge_riseL k i j :
 (i<j)%nat -> lam2*chargeL k i<=chargeL k j.
Proof.
 intro H. pose proof (lin3e699_pin.charge_rise k i j H) as E.
 rewrite !charge_eq in E. unfold lam2 in *. lia.
Qed.
(* The line pays 1/16336 of the regular charge. One turn multiplies
   it by much more than 16336, so the line is at most one turn later. *)
Local Transparent lastTurnL.
Lemma turn_cutL k : turnsOKL k (lastTurnL k)=false /\
 forall i,(i<lastTurnL k)%nat -> turnsOKL k i=true.
Proof.
 destruct (turn_cut k) as [Stop Before]. set (q:=lastTurn k) in *.
 pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)).
 assert (Previous:forall i,(i<q)%nat -> turnsOKL k i=true).
 { intros i I. specialize (Before i I). unfold turnsOK in Before.
   apply Z.ltb_lt in Before. rewrite charge_eq in Before. unfold turnsOKL. apply Z.ltb_lt. lia. }
 assert (Next:turnsOKL k (S q)<>true).
 { intro L. unfold turnsOKL in L. apply Z.ltb_lt in L. unfold turnsOK in Stop.
   apply Z.ltb_ge in Stop. rewrite charge_eq in Stop.
   pose proof (charge_riseL k q (S q) (le_n _)) as E. unfold lam2 in E. lia. }
 destruct (next_stop (fun i=>turnsOKL k i=true) q (turnsOKL k q)
   Previous Next (iff_refl _)) as [B N].
 split;[apply not_true_is_false;exact N|exact B].
Qed.
Lemma line_third k q :
 lin3e787_stop.pick (2^pK k) (measuredL k q)=lin3e787_stop.CrossThree -> lastTurnL k=q.
Proof.
 intro H. apply (lin3e699_pin.priced_turn (chargeL k) (2^pK k) _ _ (charge_riseL k) (turn_cutL k)).
 unfold lin3e787_stop.pick in H.
 repeat match type of H with context [(?a <=? ?x)%Z] => destruct (Z.leb_spec a x);try discriminate end.
 unfold chargeL,lam2. lia.
Qed.
Theorem turn_window k : (lastTurn k<=lastTurnL k<=S (lastTurn k))%nat.
Proof. apply next_span. Qed.
End lin3i38_budget.

Module lin3v20_room.
Import lin3e221_loop lin3e27_geo lin3e137_cnt lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3h94_tail lin3h94_fold
 lin3h05_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma left_irr n : (level n mod 4=1)%nat -> Nat.even (S n)=true /\ lin3h94_tail.leftCountO true (S n)=1%nat.
Proof.
 intro H. pose proof (Nat.div_mod_eq (level n) 4) as D. rewrite H in D. unfold level in D.
 pose proof (Nat.div_mod_eq (S n) 4). pose proof (Nat.mod_upper_bound (S n) 4 ltac:(lia)).
 assert (M:(S n mod 4=2)%nat) by lia.
 split.
 - apply Nat.even_spec. exists (2*(S n/4)+1)%nat. lia.
 - pose proof (cnt_par (S n)) as C. rewrite irr_less,Nat.even_succ,M in C.
   unfold leftCountO. unfold Nat.odd in C. destruct (Nat.even (cntA (S n) true));[discriminate|reflexivity].
Qed.
Theorem line_room n q :
 let k:=level n in (q<=lin3h92_meter.lastTurnL k)%nat ->
 (2*pairsO true q+24<=cntA (S n) true)%nat /\ fitsK k (pairBase k true (pairsO true q)+10).
Proof.
 intros k H. apply lin3e700_space.turn_limits.
 pose proof (lin3e700_space.last_limit k ltac:(unfold k,level;lia)).
 pose proof (proj2 (lin3i38_budget.turn_window k)). fold k. lia.
Qed.
End lin3v20_room.

Module lin3x03_budget.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e137_cnt lin3e221_loop lin3e368_origin lin3h05_origin lin3h92_meter.
Local Open Scope nat_scope.
Theorem budget_beforeU n q :
 let k:=level n in 5<=k -> first_dateO true k<=q+2 -> q<lastTurnL k -> lin3h07_shift.budgetO true n q.
Proof.
 intros k K FD L. destruct (lin3v20_room.line_room n q (Nat.lt_le_incl _ _ L)) as [C D].
 split;[unfold pairsO in *;lia|]. split;[exact D|].
 replace (indexO true q+8*2) with (17+8*(q+2)) by (unfold indexO;cbn [origin];lia).
 replace (countO true q+2*2) with (2+2*(q+2)) by (unfold countO;cbn [origin];lia).
 apply (gates_exactL k q ltac:(lia) FD).
 exact (proj2 (lin3i38_budget.turn_cutL k) q L).
Qed.
End lin3x03_budget.
