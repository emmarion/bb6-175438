From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d31_child lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e197_turn lin3c9_glue lin3e197_span lin3e204_digits lin3e204_marker lin3e204_room lin3e204_normal lin3e38_lvk lin3e204_end lin3e208_count lin3e213_train lin3e136_gap lin3e208_bill lin3e354_saved lin3e356_saved lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem parent_sum ka i X n h b K c x Z j y :
 3<=ka -> S i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 far_enough ka y ->
 forall l r, exists u, (Z.of_nat u <= 60*p4 (S (P0K ka)))%Z /\ (p4 (S (S (PbK ka))) <= Z.of_nat u)%Z /\
 ((Z.of_nat u mod 4)=(Z.of_nat (atB ka i)+Z.of_nat x+3) mod 4)%Z /\
 resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
 dead ka i x y l u r.
Proof.
 intros A J O H l r.
 destruct (normalize _ _ _ _ _ _ _ _ _ _ _ A J O) as (W & G & k & M & _ & _ & R).
 destruct O as ((Stop & _ & C & Stack & _) & D & _).
 destruct (room ka i c x A J C D) as (Q & L & E & F).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as B. rewrite <-p4_eq in B.
 pose proof (p4_Lp (PbK ka)) as P.
 unfold far_enough in H.
 assert (U:(0<=gdead (S (PbK ka)) (endI ka i x y))%Z).
 { unfold gdead,endI,postI,backI. replace (S (PbK ka)-1) with (PbK ka) by lia.
   rewrite base_scale. lia. }
 unfold back in M.
 destruct (parent_bill _ _ _ _ y Q M ltac:(unfold PbK in *;lia)
   ltac:(unfold headroom;lia) U l (3*k+(3+n)) r) as (u & Exact & Bound & Y).
 exists u. split;[|split;[exact Bound|];split;[|eapply evstep_trans;[apply R|exact Y]]].
 2: {
   destruct (saved_cells _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & Cells & T0).
   rewrite T0 in R. unfold back in R.
   pose proof (normal_sum W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
   pose proof (saved_width _ _ _ _ _ _ S0w Stop LS Cells) as Width.
   rewrite fourS in Exact. unfold debit in L. clear - L Exact Cost Width. lia.
 }
 pose proof (budget _ _ _ _ _ A J Stop) as N.
 destruct (saved _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & T0).
 rewrite T0 in R. unfold back in R.
 pose proof (normal_bill W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
 unfold backI in *. unfold PbK in *.
 rewrite !base_scale in Exact. rewrite base_scale in F.
 pose proof (p4_Lp (P0K ka)). pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as LL. rewrite <-p4_eq in LL.
 lia.
Qed.
