(* The first and the last price of a row bound all prices between them, so a prefix of its visits is paid. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require mass_growth price_register root_last_turn row_order row_turns price_charge_at size_costs row_merge.
From L3 Require Import row_table visit_step register_size.
Import price_register mass_growth row_table visit_step row_turns row_order root_last_turn size_costs.
Local Open Scope nat_scope.
(* A row that is paid through the date U: every number after the first
   has the last digit 3, the first is odd, and the price at U is in range. *)
Definition rowPrefix d r U := plainRow d r /\ (r mod 2=1 /\ rowPrice d r U<=dM d)%Z.
(* The first number is odd if the amount is even. *)
Lemma odd_opening d r : (forall x,(dlam d*x+dkap d) mod 4=3)%Z -> (2 | capital d r)%Z -> (r mod 2=1)%Z.
Proof. intros F [w W]. specialize (F r). unfold capital,vL in W. lia. Qed.
Lemma shorter d r U u : rowPrefix d r U -> u<=U -> rowPrefix d r u.
Proof. intros (Pl & Odd & Top) H. exact (conj Pl (conj Odd (Z.le_trans _ _ _ (row_order d r u U (proj1 Pl) H) Top))). Qed.
Lemma price_cap d r h : rowPrefix d r h -> (0<=rowPrice d r h /\ 4*rowPrice d r h<=p4 (dP d))%Z.
Proof. intros (Pl & _ & Top). pose proof (visit_slot.max_width d). split;[exact (price_nonneg d r h (proj1 Pl))|lia]. Qed.
(* The markers before h can be walked if their prices are at most AP: prices only grow, so those of the last visit are so too. *)
Lemma walked_at d r u h : plainRow d r -> h<=u -> (forall i,i<h -> (valueAt d r u i<=AP (dP d))%Z) ->
 row_merge.walked (dP d) (valueAt d r (pred u)) (valueAt d r u) 0 h.
Proof.
 intros Pl U Now i I. split;[|split;[exact (plain_lands d r u i Pl ltac:(lia) (Now i ltac:(lia)))|apply adjacent;lia]].
 exact (Z.le_trans _ _ _ (mark_order d r (pred u) i u i (proj1 Pl) ltac:(lia) ltac:(lia) ltac:(lia)) (Now i ltac:(lia))).
Qed.
(* The last price of a visit bounds all others, so the register can walk over the row if that price is at most AP. *)
Theorem row_scan d r h : plainRow d r -> (r mod 2=1)%Z -> (rowPrice d r h<=AP (dP d))%Z -> shortScan (dP d) (valueAt d r (pred h)) (valueAt d r h) (h/2).
Proof.
 intros Pl Odd Top. pose proof (Nat.Div0.mul_div_le h 2) as H2. split;[exact (proj1 (plain_size _ _ Pl))|]. split.
 - apply (walked_at d r h (h/2) Pl ltac:(lia)). intros i I.
   exact (Z.le_trans _ _ _ (mark_order d r h i h (h/2) (proj1 Pl) ltac:(lia) (le_n _) ltac:(lia)) Top).
 - destruct (Nat.eq_dec h 0) as [->|N];[|exact (plain_lands d r h (h/2) Pl (Nat.div_lt h 2 ltac:(lia) ltac:(lia)) Top)].
   pose proof (proj2 (proj1 Pl)) as Low. unfold dlo in Low. change (rowPrice d r 0) with r in Top. change (valueAt d r 0 (0/2)) with r. repeat split;lia.
Qed.
(* A visit that the row can make by itself: the last price is at most AP, and at an even date, where a fee waits in the slot, a merge can take it. *)
Definition ordinary d r h := plainRow d r /\ (r mod 2=1 /\ rowPrice d r h<=AP (dP d))%Z /\ (h mod 2=0 -> price_charge_at.callable (dP d) (rowPrice d r h)).
Lemma ordinary_call d r h : plainRow d r -> (r mod 2=1)%Z -> price_charge_at.callable (dP d) (rowPrice d r h) -> ordinary d r h.
Proof.
 intros Pl Odd Ch. split;[exact Pl|]. split;[split;[exact Odd|]|exact (fun _=>Ch)]. pose proof (proj1 (plain_size _ _ Pl)) as R.
 rewrite (AP_R _ R). pose proof (L_A (dP d)). pose proof (A_big _ R). unfold price_charge_at.callable,price_charge_at.chargeAt in Ch. lia.
Qed.
Lemma ordinary_paid d r U h : rowPrefix d r U -> h<=U -> ordinary d r h.
Proof. intros R H. destruct (shorter d r U h R H) as (Pl & Odd & Top). exact (ordinary_call d r h Pl Odd (visit_slot.paid_calls d _ Top)). Qed.
