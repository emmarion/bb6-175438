(* A register wakes a frozen word with a one behind it, and reads the train of a slot. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require level_death rear_forms.
From L3 Require Import frozen_word row_visit size_row wake_level_end.
Import ListNotations.
Import register_state level_death row_visit register_jump size_level size_row frozen_word wake_level_end margin_small register_residue reading_step
 raw_register.
Local Open Scope nat_scope.
Definition far_scale z p :=
 10<=p /\ z<=3*p /\ p+7<=z.
Definition counted m s W G n obj :=
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj).
Definition trainRoom P p := 128<=p /\ p+2<=P.
Lemma cell_shift p :
 1<=p -> kapG 1 (S p)=N.of_nat (S p) -> kapG 2 p=N.of_nat p.
Proof.
 intros L H. pose proof (LpN_lin p).
 change (kapG 1 (1+p)=N.of_nat (S p)) in H.
 rewrite kapG_split in H by lia.
 change (1+kapG 2 p=N.of_nat (S p))%N in H. lia.
Qed.
Theorem child_length P : ChSz P -> fzOK (2*P+3).
Proof.
 intro H. set (p:=2*P+3).
 assert (A:1<=p) by (unfold p;lia).
 assert (E:kapG 1 (S p)=N.of_nat (S p)).
 { pose proof (H (S p) 1%N). unfold p in *. lia. }
 pose proof (cell_shift p A E) as B. pose proof (LpN_lin p) as D. rewrite LpN_eq in D.
 pose proof (fz_cells p) as V. unfold fzOK. rewrite fzcl_eq. lia.
Qed.
Definition frozenCost P := usualNeed (2*P+2) (2*P+3).
Definition priceB P g :=
 (900*(p4 P*p4 P)<=Z.of_N g-Z.of_N (frozenCost P)<=64*p4 (Pnx P))%Z.
Definition residueB P g := rN (g-frozenCost P)%N.
Definition span s W G a := a+clS s W+N.to_nat G.

(* The meter of the metered routes: the cells passed so far, with the potential of the length law (reading_step.Law).  A step keeps it because it obeys that law. *)
Definition meter M s W G a : Prop := (Z.of_nat (span s W G a)+16*ivS s<=M+Phi s)%Z.
Lemma meter_start M s W G a : Rep s W G -> (Z.of_nat (span s W G a)<=M)%Z -> meter M s W G a.
Proof.
 intros V U. unfold meter. pose proof (phi_ge s) as P. destruct s as [[[k hd] q] I].
 destruct (rep_up _ _ _ _ _ _ V) as [_ B]. pose proof (register_size.four_pos q). cbn [ivS szS] in *. lia.
Qed.
Lemma meter_move M s W G a t Y F v n :
 meter M s W G a -> Law s n t -> v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+n -> meter M t Y F v.
Proof. unfold meter,Law,span. intros H B E. rewrite E,Nat2Z.inj_add. lia. Qed.
