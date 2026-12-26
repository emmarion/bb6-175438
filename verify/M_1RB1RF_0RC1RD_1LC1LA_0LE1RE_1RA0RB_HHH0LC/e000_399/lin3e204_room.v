From L3 Require lin3c1_entry.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e197_turn lin3e197_bounds lin3e197_dash lin3e93_sweep lin3e204_body.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition debit q := 4*(cap q+1)+32*q+8.
Lemma exp_room p : 10<=p -> (Z.of_nat (debit (S p))+10 <= p4 (S p))%Z.
Proof.
 intro E. induction p as [|p I] ; [lia|].
 destruct (Nat.eq_dec (S p) 10) as [H|H].
 - rewrite H. vm_compute. discriminate.
 - specialize (I ltac:(lia)). rewrite base_scale.
   unfold debit,cap in *. nia.
Qed.
Lemma drop_range p G x : permit p G -> drop_spec p G x -> G <= x /\ (Z.of_nat x <= Z.of_nat G + Z.of_nat (gap1 p)+4)%Z.
Proof.
 intros (P & B & L & U) H.
 pose proof (lift_cost p ltac:(lia)) as T.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 pose proof (small_bk p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink in H.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia) (Lp p-2) ltac:(lia)) as F. fold (upcost p) in F. lia.
Qed.
Definition backI q V x := (p4 (S q)-2-2*V-Z.of_nat x)%Z.
Theorem room ka i c x : 3<=ka -> S i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z.
Proof.
 intros H I C D q V.
 pose proof (enabled _ i c H ltac:(lia) C) as M.
 destruct (drop_range _ _ _ M D) as [X Y].
 destruct M as (A & B & J & _).
 pose proof (gap_range _ _ H I) as T. pose proof (first_room _ _ H I) as U.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_scale (P0K ka) ltac:(lia)).
 unfold q,V,backI,atV,PbK in *. unfold surplus in J.
 rewrite base_scale. pose proof (p4_Lp (P0K ka)).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)). repeat split;lia.
Qed.
